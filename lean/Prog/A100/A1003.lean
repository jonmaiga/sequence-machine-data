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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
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
# A100300: Number of dissections of a convex n-gon by nonintersecting diagonals into an odd number of regions.

The programs for A100300, the canonical program `A100300.P11647304078459393174` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100300 has offset 3).

The definition of A100300 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A100299, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A100300.P11647304078459393174

`A100299(n+3)-(-1)^(n+3)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A100300

/-- `A100299(n+3)-(-1)^(n+3)` -/
def P11647304078459393174.Spec : Prop :=
  ∀ n, P11647304078459393174.a n = A100300 (n + 3)

theorem P11647304078459393174.correct : P11647304078459393174.Spec := by
  intro n
  simp only [A100300, Nat.add_sub_cancel]

end A100300

/-! ## A100300.P6699333219190927452

`(A001003(n+1)-(-1)^(n+3))/2`
-/

namespace A100300.P6699333219190927452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001003 (n + 1) - (-1) ^ (n + 3) : ℚ) / 2

end

end A100300.P6699333219190927452

namespace A100300

/-- `(A001003(n+1)-(-1)^(n+3))/2` -/
def P6699333219190927452.Spec : Prop :=
  ∀ n, P6699333219190927452.a n = (A100300 (n + 3) : ℚ)

end A100300

/-! ## A100300.P16008185314277046218

`Δ[floor(A104858(n)/2)]`
-/

namespace A100300.P16008185314277046218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A104858 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100300.P16008185314277046218

namespace A100300

/-- `Δ[floor(A104858(n)/2)]` -/
def P16008185314277046218.Spec : Prop :=
  ∀ n, P16008185314277046218.a n = A100300 (n + 3)

end A100300

/-! ## A100300.P8516863378938914231

`abs(∑[Δ[A080243(n)]/2])`
-/

namespace A100300.P8516863378938914231
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080243 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A100300.P8516863378938914231

namespace A100300

/-- `abs(∑[Δ[A080243(n)]/2])` -/
def P8516863378938914231.Spec : Prop :=
  ∀ n, P8516863378938914231.a n = (A100300 (n + 3) : ℚ)

end A100300

/-! ## A100300.P15371988367247824418

`A010683(n)-a(n-1)` with `a(0)=1`
-/

namespace A100300.P15371988367247824418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010683 n - a (n - 1)

end

end A100300.P15371988367247824418

namespace A100300

/-- `A010683(n)-a(n-1)` -/
def P15371988367247824418.Spec : Prop :=
  ∀ n, P15371988367247824418.a n = A100300 (n + 3)

end A100300

/-! ## A100300.P13917620414398069739

`abs(floor(A080243(n+1)/2))`
-/

namespace A100300.P13917620414398069739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(A080243 (n + 1) : ℚ) / 2⌋|

end

end A100300.P13917620414398069739

namespace A100300

/-- `abs(floor(A080243(n+1)/2))` -/
def P13917620414398069739.Spec : Prop :=
  ∀ n, P13917620414398069739.a n = A100300 (n + 3)

end A100300

/-! ## A100300.P1656328172572166118

`abs(∑[A010683(n)*A033999(n)])`
-/

namespace A100300.P1656328172572166118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010683 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A100300.P1656328172572166118

namespace A100300

/-- `abs(∑[A010683(n)*A033999(n)])` -/
def P1656328172572166118.Spec : Prop :=
  ∀ n, P1656328172572166118.a n = A100300 (n + 3)

end A100300

/-! ## A100300.P17125903554860240890

`A001003(n+1)-A100299(n+3)`
-/

namespace A100300.P17125903554860240890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001003 (n + 1) - A100299 (n + 3)

end

end A100300.P17125903554860240890

namespace A100300

/-- `A001003(n+1)-A100299(n+3)` -/
def P17125903554860240890.Spec : Prop :=
  ∀ n, P17125903554860240890.a n = A100300 (n + 3)

end A100300

/-! ## A100300.P16520555724845860504

`(A062157(n+1)+A001003(n+1))/2`
-/

namespace A100300.P16520555724845860504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062157 (n + 1) + A001003 (n + 1) : ℚ) / 2

end

end A100300.P16520555724845860504

namespace A100300

/-- `(A062157(n+1)+A001003(n+1))/2` -/
def P16520555724845860504.Spec : Prop :=
  ∀ n, P16520555724845860504.a n = (A100300 (n + 3) : ℚ)

end A100300

/-! ## A100300.P6148767625517662892

`(A080243(n+1)-1)/A280560(n+1)`
-/

namespace A100300.P6148767625517662892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080243 (n + 1) - 1 : ℚ) / (A280560 (n + 1) : ℚ)

end

end A100300.P6148767625517662892

namespace A100300

/-- `(A080243(n+1)-1)/A280560(n+1)` -/
def P6148767625517662892.Spec : Prop :=
  ∀ n, P6148767625517662892.a n = (A100300 (n + 3) : ℚ)

end A100300

/-! ## A100300.P14187727515321903861

`(A056594(2*n)+A001003(n+1))/2`
-/

namespace A100300.P14187727515321903861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056594 (2 * n) + A001003 (n + 1) : ℚ) / 2

end

end A100300.P14187727515321903861

namespace A100300

/-- `(A056594(2*n)+A001003(n+1))/2` -/
def P14187727515321903861.Spec : Prop :=
  ∀ n, P14187727515321903861.a n = (A100300 (n + 3) : ℚ)

end A100300

/-! ## A100300.P7218786556151959316

`(A009531(2*n+1)+A001003(n+1))/2`
-/

namespace A100300.P7218786556151959316
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009531 (2 * n + 1) + A001003 (n + 1) : ℚ) / 2

end

end A100300.P7218786556151959316

namespace A100300

/-- `(A009531(2*n+1)+A001003(n+1))/2` -/
def P7218786556151959316.Spec : Prop :=
  ∀ n, P7218786556151959316.a n = (A100300 (n + 3) : ℚ)

end A100300

/-!
# A100301: Primes resulting from A085013.

The programs for A100301, there is no canonical definition to state claims against.
-/

/-! ## A100301.P12783924218443971940

`∏[A085013(n+2)]+2`
-/

namespace A100301.P12783924218443971940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085013 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 2

end

end A100301.P12783924218443971940

/-!
# A100302: Expansion of (1 - x - 6*x^2)/((1 - x)*(1 - x - 8*x^2)).

The programs for A100302, the canonical program `A100302.P11702262025916096967` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100302 has offset 0).

The definition of A100302 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-6x^2)/(1-2x-7x^2+8x^3))` (program `A100302.P11702262025916096967`, by `A100302.P11702262025916096967.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100302.P11702262025916096967

`ogf((1-x-6x^2)/(1-2x-7x^2+8x^3))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100302

/-- `ogf((1-x-6x^2)/(1-2x-7x^2+8x^3))` -/
def P11702262025916096967.Spec : Prop :=
  ∀ n, P11702262025916096967.a n = A100302 n

theorem P11702262025916096967.correct : P11702262025916096967.Spec := by
  intro n
  simp only [A100302]

end A100302

/-! ## A100302.P3554034869559220147

`2*a(n-1)+7*a(n-2)-8*a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A100302.P3554034869559220147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 * a (n - 1) + 7 * a (n - 2) - 8 * a (n - 3)

end

end A100302.P3554034869559220147

namespace A100302

/-- `2*a(n-1)+7*a(n-2)-8*a(n-3)` -/
def P3554034869559220147.Spec : Prop :=
  ∀ n, P3554034869559220147.a n = A100302 n

/-- Found by the tactic `generating_function`. -/
theorem P3554034869559220147.correct : P3554034869559220147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100302, Nat.add_sub_cancel, A100302.P3554034869559220147.a, A100302.P11702262025916096967.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100302

/-! ## A100302.P6484731995815409031

`1/4*(3+A015443(n))`
-/

namespace A100302.P6484731995815409031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * (3 + A015443 n : ℚ)

end

end A100302.P6484731995815409031

namespace A100302

/-- `1/4*(3+A015443(n))` -/
def P6484731995815409031.Spec : Prop :=
  ∀ n, P6484731995815409031.a n = (A100302 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6484731995815409031.correct : P6484731995815409031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100302] [A100302.P6484731995815409031.a, A100302.P11702262025916096967.a] [A015443, A015443.P8716889888338850913.a]

end A100302

/-! ## A100302.P10307140928923659709

`3/4+1/(4*sqrt(33))*(((1+sqrt(33))/2)^(n+1)-((1-sqrt(33))/2)^(n+1))`
-/

namespace A100302.P10307140928923659709
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 : ℚ) / 4 : ℝ) + 1 / (4 * Real.sqrt (33 : ℝ)) * (((1 + Real.sqrt (33 : ℝ)) / 2) ^ (n + 1) - ((1 - Real.sqrt (33 : ℝ)) / 2) ^ (n + 1))

end

end A100302.P10307140928923659709

namespace A100302

/-- `3/4+1/(4*sqrt(33))*(((1+sqrt(33))/2)^(n+1)-((1-sqrt(33))/2)^(n+1))` -/
def P10307140928923659709.Spec : Prop :=
  ∀ n, P10307140928923659709.a n = (A100302 n : ℝ)

end A100302

/-! ## A100302.P14043992595282699891

`∑[ogf((-1+x+6x^2)/(-1+x+8x^2))]`
-/

namespace A100302.P14043992595282699891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -6] [1, -1, -8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100302.P14043992595282699891

namespace A100302

/-- `∑[ogf((-1+x+6x^2)/(-1+x+8x^2))]` -/
def P14043992595282699891.Spec : Prop :=
  ∀ n, P14043992595282699891.a n = A100302 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14043992595282699891.correct : P14043992595282699891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100302, Nat.add_sub_cancel, A100302.P14043992595282699891.f1, A100302.P14043992595282699891.a, A100302.P11702262025916096967.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -6] [1, -2, -7, 8] [1] [1, -2, -7, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -6] [1, -1, -8] [1] [1, -1, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100302

/-! ## A100302.P13754491252833558260

`a(n-1)+8*a(n-2)-6` with `a(0)=1, a(1)=1`
-/

namespace A100302.P13754491252833558260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + 8 * a (n - 2) - 6

end

end A100302.P13754491252833558260

namespace A100302

/-- `a(n-1)+8*a(n-2)-6` -/
def P13754491252833558260.Spec : Prop :=
  ∀ n, P13754491252833558260.a n = A100302 n

/-- Found by the tactic `generating_function`. -/
theorem P13754491252833558260.correct : P13754491252833558260.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100302, Nat.add_sub_cancel, A100302.P13754491252833558260.a, A100302.P11702262025916096967.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100302

/-! ## A100302.P9880925350475962004

`a(n-1)-2*(3-4*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A100302.P9880925350475962004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 2 * (3 - 4 * a (n - 2))

end

end A100302.P9880925350475962004

namespace A100302

/-- `a(n-1)-2*(3-4*a(n-2))` -/
def P9880925350475962004.Spec : Prop :=
  ∀ n, P9880925350475962004.a n = A100302 n

/-- Found by the tactic `generating_function`. -/
theorem P9880925350475962004.correct : P9880925350475962004.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100302, Nat.add_sub_cancel, A100302.P9880925350475962004.a, A100302.P11702262025916096967.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100302

/-! ## A100302.P11519048348978862692

`∑[A100304(n)]`
-/

namespace A100302.P11519048348978862692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100302.P11519048348978862692

namespace A100302

/-- `∑[A100304(n)]` -/
def P11519048348978862692.Spec : Prop :=
  ∀ n, P11519048348978862692.a n = A100302 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11519048348978862692.correct : P11519048348978862692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100302, Nat.add_sub_cancel, A100302.P11519048348978862692.f1, A100302.P11519048348978862692.a, A100302.P11702262025916096967.a, A100304, A100304.P4616277992626189445.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -6] [1, -2, -7, 8] [1] [1, -2, -7, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -6] [1, -1, -8] [1] [1, -1, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100302

/-! ## A100302.P6683208121423518546

`ceil(A100305(n)/2)`
-/

namespace A100302.P6683208121423518546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A100305 n : ℚ) / 2⌉

end

end A100302.P6683208121423518546

namespace A100302

/-- `ceil(A100305(n)/2)` -/
def P6683208121423518546.Spec : Prop :=
  ∀ n, P6683208121423518546.a n = A100302 n

end A100302

/-! ## A100302.P6917208985232057534

`(∑[A100303(n)]+1)/2`
-/

namespace A100302.P6917208985232057534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100303 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A100302.P6917208985232057534

namespace A100302

/-- `(∑[A100303(n)]+1)/2` -/
def P6917208985232057534.Spec : Prop :=
  ∀ n, P6917208985232057534.a n = (A100302 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6917208985232057534.correct : P6917208985232057534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100302] [A100302.P6917208985232057534.f1, A100302.P6917208985232057534.a, A100302.P11702262025916096967.a] [A100303, A100303.P1884561300210039514.a]

end A100302

/-! ## A100302.P7321890885794202919

`ceil(A015443(n)/4)`
-/

namespace A100302.P7321890885794202919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A015443 n : ℚ) / 4⌉

end

end A100302.P7321890885794202919

namespace A100302

/-- `ceil(A015443(n)/4)` -/
def P7321890885794202919.Spec : Prop :=
  ∀ n, P7321890885794202919.a n = A100302 n

end A100302

/-!
# A100303: Expansion of (1 - x - 4*x^2)/(1 - x - 8*x^2).

The programs for A100303, the canonical program `A100303.P1884561300210039514` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100303 has offset 0).

The definition of A100303 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-4x^2)/(1-x-8x^2))` (program `A100303.P1884561300210039514`, by `A100303.P1884561300210039514.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100303.P1884561300210039514

`ogf((1-x-4x^2)/(1-x-8x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100303

/-- `ogf((1-x-4x^2)/(1-x-8x^2))` -/
def P1884561300210039514.Spec : Prop :=
  ∀ n, P1884561300210039514.a n = A100303 n

theorem P1884561300210039514.correct : P1884561300210039514.Spec := by
  intro n
  simp only [A100303]

end A100303

/-! ## A100303.P14199867063348342416

`a(n-1)+8*a(n-2)` with `a(0)=1, a(1)=0, a(2)=4`
-/

namespace A100303.P14199867063348342416
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 4] fun n a =>
  a (n - 1) + 8 * a (n - 2)

end

end A100303.P14199867063348342416

namespace A100303

/-- `a(n-1)+8*a(n-2)` -/
def P14199867063348342416.Spec : Prop :=
  ∀ n, (P14199867063348342416.a n : ℤ) = A100303 n

/-- Found by the tactic `generating_function`. -/
theorem P14199867063348342416.correct : P14199867063348342416.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100303, Nat.add_sub_cancel, A100303.P14199867063348342416.a, A100303.P1884561300210039514.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100303

/-! ## A100303.P7950044148650863868

`a(n-1)-8*ceil(-a(n-2))` with `a(0)=1, a(1)=0, a(2)=4`

`ceil` is left out, it is the identity on integers.
-/

namespace A100303.P7950044148650863868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 4] fun n a =>
  a (n - 1) - 8 * (-a (n - 2))

end

end A100303.P7950044148650863868

namespace A100303

/-- `a(n-1)-8*ceil(-a(n-2))` -/
def P7950044148650863868.Spec : Prop :=
  ∀ n, P7950044148650863868.a n = A100303 n

/-- Found by the tactic `generating_function`. -/
theorem P7950044148650863868.correct : P7950044148650863868.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100303, Nat.add_sub_cancel, A100303.P7950044148650863868.a, A100303.P1884561300210039514.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100303

/-! ## A100303.P4551806147177350894

`9*a(n-2)-(a(n-2)-a(n-1))` with `a(0)=1, a(1)=0, a(2)=4`
-/

namespace A100303.P4551806147177350894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 4] fun n a =>
  9 * a (n - 2) - (a (n - 2) - a (n - 1))

end

end A100303.P4551806147177350894

namespace A100303

/-- `9*a(n-2)-(a(n-2)-a(n-1))` -/
def P4551806147177350894.Spec : Prop :=
  ∀ n, P4551806147177350894.a n = A100303 n

/-- Found by the tactic `generating_function`. -/
theorem P4551806147177350894.correct : P4551806147177350894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100303, Nat.add_sub_cancel, A100303.P4551806147177350894.a, A100303.P1884561300210039514.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100303

/-! ## A100303.P1870404850066663490

`A040000(n)*A100304(n)`
-/

namespace A100303.P1870404850066663490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A100304 n

end

end A100303.P1870404850066663490

namespace A100303

/-- `A040000(n)*A100304(n)` -/
def P1870404850066663490.Spec : Prop :=
  ∀ n, P1870404850066663490.a n = A100303 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1870404850066663490.correct : P1870404850066663490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100303] [A100303.P1870404850066663490.a, A100303.P1884561300210039514.a] [A040000, A040000.P13981935369101830614.a, A100304, A100304.P4616277992626189445.a]

end A100303

/-! ## A100303.P18326956858288927082

`lcm(A100304(n), A113311(n))`
-/

namespace A100303.P18326956858288927082
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A100304 n) (A113311 n)

end

end A100303.P18326956858288927082

namespace A100303

/-- `lcm(A100304(n), A113311(n))` -/
def P18326956858288927082.Spec : Prop :=
  ∀ n, (P18326956858288927082.a n : ℤ) = A100303 n

end A100303

/-! ## A100303.P7900417626735593382

`A036453(n+1)*A100304(n)`
-/

namespace A100303.P7900417626735593382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A100304 n

end

end A100303.P7900417626735593382

namespace A100303

/-- `A036453(n+1)*A100304(n)` -/
def P7900417626735593382.Spec : Prop :=
  ∀ n, P7900417626735593382.a n = A100303 n

end A100303

/-! ## A100303.P4171409678450436609

`A100304(n)*A104435(n+1)`
-/

namespace A100303.P4171409678450436609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100304 n * A104435 (n + 1)

end

end A100303.P4171409678450436609

namespace A100303

/-- `A100304(n)*A104435(n+1)` -/
def P4171409678450436609.Spec : Prop :=
  ∀ n, P4171409678450436609.a n = A100303 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4171409678450436609.correct : P4171409678450436609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100303] [A100303.P4171409678450436609.a, A100303.P1884561300210039514.a] [A100304, A100304.P4616277992626189445.a, A104435, A104435.P924208720899666777.a]

end A100303

/-! ## A100303.P11480146759284085576

`(2-A000007(n))*A100304(n)`
-/

namespace A100303.P11480146759284085576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A100304 n

end

end A100303.P11480146759284085576

namespace A100303

/-- `(2-A000007(n))*A100304(n)` -/
def P11480146759284085576.Spec : Prop :=
  ∀ n, P11480146759284085576.a n = A100303 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11480146759284085576.correct : P11480146759284085576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100303] [A100303.P11480146759284085576.a, A100303.P1884561300210039514.a] [A000007, A000007.P6599383543502402472.a, A100304, A100304.P4616277992626189445.a]

end A100303

/-! ## A100303.P8667796227948459128

`gcd(2, A008864(n+1))*A100304(n)`
-/

namespace A100303.P8667796227948459128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A008864 (n + 1)) : ℤ) * A100304 n

end

end A100303.P8667796227948459128

namespace A100303

/-- `gcd(2, A008864(n+1))*A100304(n)` -/
def P8667796227948459128.Spec : Prop :=
  ∀ n, P8667796227948459128.a n = A100303 n

end A100303

/-! ## A100303.P6882415399883247791

`A020639(A000118(n))*A100304(n)`
-/

namespace A100303.P6882415399883247791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000118 n).toNat * A100304 n

end

end A100303.P6882415399883247791

namespace A100303

/-- `A020639(A000118(n))*A100304(n)` -/
def P6882415399883247791.Spec : Prop :=
  ∀ n, P6882415399883247791.a n = A100303 n

end A100303

/-! ## A100303.P6431702014211363224

`A020639(A004011(n))*A100304(n)`
-/

namespace A100303.P6431702014211363224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A004011 n).toNat * A100304 n

end

end A100303.P6431702014211363224

namespace A100303

/-- `A020639(A004011(n))*A100304(n)` -/
def P6431702014211363224.Spec : Prop :=
  ∀ n, P6431702014211363224.a n = A100303 n

end A100303

/-! ## A100303.P14681300351443739850

`A020639(A004277(n))*A100304(n)`
-/

namespace A100303.P14681300351443739850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A004277 n).toNat * A100304 n

end

end A100303.P14681300351443739850

namespace A100303

/-- `A020639(A004277(n))*A100304(n)` -/
def P14681300351443739850.Spec : Prop :=
  ∀ n, P14681300351443739850.a n = A100303 n

end A100303

/-! ## A100303.P8068851196795019322

`A020639(A001615(n+1))*A100304(n)`
-/

namespace A100303.P8068851196795019322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001615 (n + 1)).toNat * A100304 n

end

end A100303.P8068851196795019322

namespace A100303

/-- `A020639(A001615(n+1))*A100304(n)` -/
def P8068851196795019322.Spec : Prop :=
  ∀ n, P8068851196795019322.a n = A100303 n

end A100303

/-! ## A100303.P13628016408170402908

`A020639(A002322(n+1))*A100304(n)`
-/

namespace A100303.P13628016408170402908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A002322 (n + 1)).toNat * A100304 n

end

end A100303.P13628016408170402908

namespace A100303

/-- `A020639(A002322(n+1))*A100304(n)` -/
def P13628016408170402908.Spec : Prop :=
  ∀ n, P13628016408170402908.a n = A100303 n

end A100303

/-! ## A100303.P13312095173575424297

`A020639(A025586(n+1))*A100304(n)`
-/

namespace A100303.P13312095173575424297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A025586 (n + 1)).toNat * A100304 n

end

end A100303.P13312095173575424297

namespace A100303

/-- `A020639(A025586(n+1))*A100304(n)` -/
def P13312095173575424297.Spec : Prop :=
  ∀ n, P13312095173575424297.a n = A100303 n

end A100303

/-! ## A100303.P5456038084723127062

`A100304(A000007(n)+n)+A100304(n)`
-/

namespace A100303.P5456038084723127062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100304 (A000007 n + (n : ℤ)).toNat + A100304 n

end

end A100303.P5456038084723127062

namespace A100303

/-- `A100304(A000007(n)+n)+A100304(n)` -/
def P5456038084723127062.Spec : Prop :=
  ∀ n, P5456038084723127062.a n = A100303 n

end A100303

/-! ## A100303.P11000358889309514884

`A100304(A004277(n)-n)+A100304(n)`
-/

namespace A100303.P11000358889309514884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100304 (A004277 n - (n : ℤ)).toNat + A100304 n

end

end A100303.P11000358889309514884

namespace A100303

/-- `A100304(A004277(n)-n)+A100304(n)` -/
def P11000358889309514884.Spec : Prop :=
  ∀ n, P11000358889309514884.a n = A100303 n

end A100303

/-! ## A100303.P14837773676133415107

`A000122(n²)*A100304(n)`
-/

namespace A100303.P14837773676133415107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n ^ 2) * A100304 n

end

end A100303.P14837773676133415107

namespace A100303

/-- `A000122(n²)*A100304(n)` -/
def P14837773676133415107.Spec : Prop :=
  ∀ n, P14837773676133415107.a n = A100303 n

end A100303

/-!
# A100304: Expansion of (1 - x - 6*x^2)/(1 - x - 8*x^2).

The programs for A100304, the canonical program `A100304.P4616277992626189445` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100304 has offset 0).

The definition of A100304 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-6x^2)/(1-x-8x^2))` (program `A100304.P4616277992626189445`, by `A100304.P4616277992626189445.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100304.P4616277992626189445

`ogf((1-x-6x^2)/(1-x-8x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100304

/-- `ogf((1-x-6x^2)/(1-x-8x^2))` -/
def P4616277992626189445.Spec : Prop :=
  ∀ n, P4616277992626189445.a n = A100304 n

theorem P4616277992626189445.correct : P4616277992626189445.Spec := by
  intro n
  simp only [A100304]

end A100304

/-! ## A100304.P7821548389489416296

`a(n-1)+8*a(n-2)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A100304.P7821548389489416296
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (n - 1) + 8 * a (n - 2)

end

end A100304.P7821548389489416296

namespace A100304

/-- `a(n-1)+8*a(n-2)` -/
def P7821548389489416296.Spec : Prop :=
  ∀ n, (P7821548389489416296.a n : ℤ) = A100304 n

/-- Found by the tactic `generating_function`. -/
theorem P7821548389489416296.correct : P7821548389489416296.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100304, Nat.add_sub_cancel, A100304.P7821548389489416296.a, A100304.P4616277992626189445.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100304

/-! ## A100304.P12040244174771136342

`a(n-1)+a(n-2)/(1/2)^3` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A100304.P12040244174771136342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (n - 1) + a (n - 2) / ((1 : ℚ) / 2) ^ 3

end

end A100304.P12040244174771136342

namespace A100304

/-- `a(n-1)+a(n-2)/(1/2)^3` -/
def P12040244174771136342.Spec : Prop :=
  ∀ n, P12040244174771136342.a n = (A100304 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12040244174771136342.correct : P12040244174771136342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100304, Nat.add_sub_cancel, A100304.P12040244174771136342.a, A100304.P4616277992626189445.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100304

/-! ## A100304.P4224637504173316605

`9*a(n-2)-(a(n-2)-a(n-1))` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A100304.P4224637504173316605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  9 * a (n - 2) - (a (n - 2) - a (n - 1))

end

end A100304.P4224637504173316605

namespace A100304

/-- `9*a(n-2)-(a(n-2)-a(n-1))` -/
def P4224637504173316605.Spec : Prop :=
  ∀ n, P4224637504173316605.a n = A100304 n

/-- Found by the tactic `generating_function`. -/
theorem P4224637504173316605.correct : P4224637504173316605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100304, Nat.add_sub_cancel, A100304.P4224637504173316605.a, A100304.P4616277992626189445.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100304

/-! ## A100304.P9055280007840051121

`ceil(A100303(n)/2)`
-/

namespace A100304.P9055280007840051121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A100303 n : ℚ) / 2⌉

end

end A100304.P9055280007840051121

namespace A100304

/-- `ceil(A100303(n)/2)` -/
def P9055280007840051121.Spec : Prop :=
  ∀ n, P9055280007840051121.a n = A100304 n

end A100304

/-! ## A100304.P17968460427137628802

`A100303(n)/A040000(n)`
-/

namespace A100304.P17968460427137628802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A040000 n : ℚ)

end

end A100304.P17968460427137628802

namespace A100304

/-- `A100303(n)/A040000(n)` -/
def P17968460427137628802.Spec : Prop :=
  ∀ n, P17968460427137628802.a n = (A100304 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P17968460427137628802.correct : P17968460427137628802.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A100304] [A100304.P17968460427137628802.a, A100304.P4616277992626189445.a] [A040000, A040000.P13981935369101830614.a, A100303, A100303.P1884561300210039514.a]

end A100304

/-! ## A100304.P584695447458849992

`A100303(n)/A036453(n+1)`
-/

namespace A100304.P584695447458849992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A100304.P584695447458849992

namespace A100304

/-- `A100303(n)/A036453(n+1)` -/
def P584695447458849992.Spec : Prop :=
  ∀ n, P584695447458849992.a n = (A100304 n : ℚ)

end A100304

/-! ## A100304.P5334927742256474816

`A100303(n)/A104435(n+1)`
-/

namespace A100304.P5334927742256474816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A104435 (n + 1) : ℚ)

end

end A100304.P5334927742256474816

namespace A100304

/-- `A100303(n)/A104435(n+1)` -/
def P5334927742256474816.Spec : Prop :=
  ∀ n, P5334927742256474816.a n = (A100304 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5334927742256474816.correct : P5334927742256474816.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A100304] [A100304.P5334927742256474816.a, A100304.P4616277992626189445.a] [A100303, A100303.P1884561300210039514.a, A104435, A104435.P924208720899666777.a]

end A100304

/-! ## A100304.P742320452483767046

`A100303(n)/A280560(2*n)`
-/

namespace A100304.P742320452483767046
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A280560 (2 * n) : ℚ)

end

end A100304.P742320452483767046

namespace A100304

/-- `A100303(n)/A280560(2*n)` -/
def P742320452483767046.Spec : Prop :=
  ∀ n, P742320452483767046.a n = (A100304 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P742320452483767046.correct : P742320452483767046.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A100304] [A100304.P742320452483767046.a, A100304.P4616277992626189445.a] [A100303, A100303.P1884561300210039514.a, A280560, A280560.P9369232891189533004.a]

end A100304

/-! ## A100304.P6245605819211996798

`A100303(n)/A014963(A001316(n))`
-/

namespace A100304.P6245605819211996798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A014963 (A001316 n).toNat : ℚ)

end

end A100304.P6245605819211996798

namespace A100304

/-- `A100303(n)/A014963(A001316(n))` -/
def P6245605819211996798.Spec : Prop :=
  ∀ n, P6245605819211996798.a n = (A100304 n : ℚ)

end A100304

/-! ## A100304.P14523743759806723128

`A100303(n)/A020639(A004011(n))`
-/

namespace A100304.P14523743759806723128
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A020639 (A004011 n).toNat : ℚ)

end

end A100304.P14523743759806723128

namespace A100304

/-- `A100303(n)/A020639(A004011(n))` -/
def P14523743759806723128.Spec : Prop :=
  ∀ n, P14523743759806723128.a n = (A100304 n : ℚ)

end A100304

/-! ## A100304.P8623956875010248769

`A100303(n)/A020639(A004277(n))`
-/

namespace A100304.P8623956875010248769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A020639 (A004277 n).toNat : ℚ)

end

end A100304.P8623956875010248769

namespace A100304

/-- `A100303(n)/A020639(A004277(n))` -/
def P8623956875010248769.Spec : Prop :=
  ∀ n, P8623956875010248769.a n = (A100304 n : ℚ)

end A100304

/-! ## A100304.P6135474335006816986

`A100303(n)/A020639(A008458(n))`
-/

namespace A100304.P6135474335006816986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A020639 (A008458 n).toNat : ℚ)

end

end A100304.P6135474335006816986

namespace A100304

/-- `A100303(n)/A020639(A008458(n))` -/
def P6135474335006816986.Spec : Prop :=
  ∀ n, P6135474335006816986.a n = (A100304 n : ℚ)

end A100304

/-! ## A100304.P12572120223490703161

`A100303(n)/A020639(A004275(n+1))`
-/

namespace A100304.P12572120223490703161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A020639 (A004275 (n + 1)).toNat : ℚ)

end

end A100304.P12572120223490703161

namespace A100304

/-- `A100303(n)/A020639(A004275(n+1))` -/
def P12572120223490703161.Spec : Prop :=
  ∀ n, P12572120223490703161.a n = (A100304 n : ℚ)

end A100304

/-! ## A100304.P12855496912026724190

`A100303(n)/A014963(A053644(n+1))`
-/

namespace A100304.P12855496912026724190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A014963 (A053644 (n + 1)).toNat : ℚ)

end

end A100304.P12855496912026724190

namespace A100304

/-- `A100303(n)/A014963(A053644(n+1))` -/
def P12855496912026724190.Spec : Prop :=
  ∀ n, P12855496912026724190.a n = (A100304 n : ℚ)

end A100304

/-! ## A100304.P6045586252009255307

`A100303(n)/A000122(n²)`
-/

namespace A100304.P6045586252009255307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100303 n : ℚ) / (A000122 (n ^ 2) : ℚ)

end

end A100304.P6045586252009255307

namespace A100304

/-- `A100303(n)/A000122(n²)` -/
def P6045586252009255307.Spec : Prop :=
  ∀ n, P6045586252009255307.a n = (A100304 n : ℚ)

end A100304

/-!
# A100305: Expansion of (1 - x - 4*x^2)/(1 - 2*x - 7*x^2 + 8*x^3).

The programs for A100305, the canonical program `A100305.P8472596468989199076` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100305 has offset 0).

The definition of A100305 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-4x^2)/(1-2x-7x^2+8x^3))` (program `A100305.P8472596468989199076`, by `A100305.P8472596468989199076.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100305.P8472596468989199076

`ogf((1-x-4x^2)/(1-2x-7x^2+8x^3))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100305

/-- `ogf((1-x-4x^2)/(1-2x-7x^2+8x^3))` -/
def P8472596468989199076.Spec : Prop :=
  ∀ n, P8472596468989199076.a n = A100305 n

theorem P8472596468989199076.correct : P8472596468989199076.Spec := by
  intro n
  simp only [A100305]

end A100305

/-! ## A100305.P16339960023139528001

`2*a(n-1)+7*a(n-2)-8*a(n-3)` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A100305.P16339960023139528001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5] fun n a =>
  2 * a (n - 1) + 7 * a (n - 2) - 8 * a (n - 3)

end

end A100305.P16339960023139528001

namespace A100305

/-- `2*a(n-1)+7*a(n-2)-8*a(n-3)` -/
def P16339960023139528001.Spec : Prop :=
  ∀ n, P16339960023139528001.a n = A100305 n

/-- Found by the tactic `generating_function`. -/
theorem P16339960023139528001.correct : P16339960023139528001.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100305, Nat.add_sub_cancel, A100305.P16339960023139528001.a, A100305.P8472596468989199076.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100305

/-! ## A100305.P4439213788441052368

`1/2+2^-n*sqrt(33)/132*((1+sqrt(33))^(n+1)-(1-sqrt(33))^(n+1))`
-/

namespace A100305.P4439213788441052368
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) + ((2 : ℚ) ^ (-(n : ℤ) : ℤ) : ℝ) * (Real.sqrt (33 : ℝ) / 132) * ((1 + Real.sqrt (33 : ℝ)) ^ (n + 1) - (1 - Real.sqrt (33 : ℝ)) ^ (n + 1))

end

end A100305.P4439213788441052368

namespace A100305

/-- `1/2+2^-n*sqrt(33)/132*((1+sqrt(33))^(n+1)-(1-sqrt(33))^(n+1))` -/
def P4439213788441052368.Spec : Prop :=
  ∀ n, P4439213788441052368.a n = (A100305 n : ℝ)

end A100305

/-! ## A100305.P12794725749490421573

`∑[ogf((-1+x+4x^2)/(-1+x+8x^2))]`
-/

namespace A100305.P12794725749490421573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -4] [1, -1, -8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100305.P12794725749490421573

namespace A100305

/-- `∑[ogf((-1+x+4x^2)/(-1+x+8x^2))]` -/
def P12794725749490421573.Spec : Prop :=
  ∀ n, P12794725749490421573.a n = A100305 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12794725749490421573.correct : P12794725749490421573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100305, Nat.add_sub_cancel, A100305.P12794725749490421573.f1, A100305.P12794725749490421573.a, A100305.P8472596468989199076.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -4] [1, -2, -7, 8] [1] [1, -2, -7, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -4] [1, -1, -8] [1] [1, -1, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100305

/-! ## A100305.P12937491126476569110

`a(n-1)+8*a(n-2)-4` with `a(0)=1, a(1)=1`
-/

namespace A100305.P12937491126476569110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + 8 * a (n - 2) - 4

end

end A100305.P12937491126476569110

namespace A100305

/-- `a(n-1)+8*a(n-2)-4` -/
def P12937491126476569110.Spec : Prop :=
  ∀ n, P12937491126476569110.a n = A100305 n

/-- Found by the tactic `generating_function`. -/
theorem P12937491126476569110.correct : P12937491126476569110.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100305, Nat.add_sub_cancel, A100305.P12937491126476569110.a, A100305.P8472596468989199076.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100305

/-! ## A100305.P8895963447819221490

`a(n-1)-4*(1-2*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A100305.P8895963447819221490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 4 * (1 - 2 * a (n - 2))

end

end A100305.P8895963447819221490

namespace A100305

/-- `a(n-1)-4*(1-2*a(n-2))` -/
def P8895963447819221490.Spec : Prop :=
  ∀ n, P8895963447819221490.a n = A100305 n

/-- Found by the tactic `generating_function`. -/
theorem P8895963447819221490.correct : P8895963447819221490.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100305, Nat.add_sub_cancel, A100305.P8895963447819221490.a, A100305.P8472596468989199076.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100305

/-! ## A100305.P9471996631962436493

`∑[A100303(n)]`
-/

namespace A100305.P9471996631962436493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100305.P9471996631962436493

namespace A100305

/-- `∑[A100303(n)]` -/
def P9471996631962436493.Spec : Prop :=
  ∀ n, P9471996631962436493.a n = A100305 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9471996631962436493.correct : P9471996631962436493.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100305, Nat.add_sub_cancel, A100305.P9471996631962436493.f1, A100305.P9471996631962436493.a, A100305.P8472596468989199076.a, A100303, A100303.P1884561300210039514.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -4] [1, -2, -7, 8] [1] [1, -2, -7, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, -4] [1, -1, -8] [1] [1, -1, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100305

/-! ## A100305.P6703209107923891448

`ceil(A015443(n)/2)`
-/

namespace A100305.P6703209107923891448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A015443 n : ℚ) / 2⌉

end

end A100305.P6703209107923891448

namespace A100305

/-- `ceil(A015443(n)/2)` -/
def P6703209107923891448.Spec : Prop :=
  ∀ n, P6703209107923891448.a n = A100305 n

end A100305

/-!
# A100306: Numbers for which the values of the Moebius function (A008683) and the Mertens function (A002321) agree.

The programs for A100306, there is no canonical definition to state claims against.
-/

/-! ## A100306.P15556440714368074655

`A062982(1+n)+A057427(n)`
-/

namespace A100306.P15556440714368074655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062982 (1 + n) + A057427 n

end

end A100306.P15556440714368074655

/-! ## A100306.P14220706947045762158

`A062982(n+1)-A057428(n)`
-/

namespace A100306.P14220706947045762158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062982 (n + 1) - A057428 n

end

end A100306.P14220706947045762158

/-! ## A100306.P6162210679354619742

`A062982(n+1)+char[A160855(n+1)]`
-/

namespace A100306.P6162210679354619742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160855 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062982 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A100306.P6162210679354619742

/-! ## A100306.P10949427583620300603

`A062982(n+1)%A043298(n+1)²+1`
-/

namespace A100306.P10949427583620300603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062982 (n + 1)) (A043298 (n + 1) ^ 2) + 1

end

end A100306.P10949427583620300603

/-! ## A100306.P11411294450903438007

`A062982(n+1)+A023713(n²%(n+1)+1)`
-/

namespace A100306.P11411294450903438007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062982 (n + 1) + A023713 (n ^ 2 % (n + 1) + 1)

end

end A100306.P11411294450903438007

/-! ## A100306.P7979368993190136942

`A062982(n+1)+char[A253046(n+1)]`
-/

namespace A100306.P7979368993190136942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253046 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062982 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A100306.P7979368993190136942

/-! ## A100306.P17644901534692921140

`A062982(n+1)+char[A008344(n+1)+1]`
-/

namespace A100306.P17644901534692921140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008344 (n + 1) + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062982 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A100306.P17644901534692921140

/-! ## A100306.P659555459822025134

`eq[0, A008683(n)+a(n-1)]+1` with `a(0)=0`
-/

namespace A100306.P659555459822025134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A008683 n + f2 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A100306.P659555459822025134

/-! ## A100306.P16354026324166037247

`eq[0, a(n-1)-A008683(n-1)]` with `a(0)=1, a(1)=0`
-/

namespace A100306.P16354026324166037247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (n - 1) - A008683 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A100306.P16354026324166037247

/-! ## A100306.P13197949057730523371

`a(n-1)+A081222(a(n-1))+1` with `a(0)=1`
-/

namespace A100306.P13197949057730523371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A081222 (a (n - 1)).toNat + 1)

end

end A100306.P13197949057730523371

/-! ## A100306.P6782362882921505093

`A065475(A062982(n+1))`
-/

namespace A100306.P6782362882921505093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A062982 (n + 1)).toNat

end

end A100306.P6782362882921505093

/-! ## A100306.P10873599437166387021

`eq[A002321(n+1), A008683(n+1)]+1`
-/

namespace A100306.P10873599437166387021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002321 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A100306.P10873599437166387021

/-! ## A100306.P9389233616309278543

`A062982(n+1)+A014963(A062982(n+2))%2`
-/

namespace A100306.P9389233616309278543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062982 (n + 1) + Int.tmod (A014963 (A062982 (n + 2)).toNat) 2

end

end A100306.P9389233616309278543

/-!
# A100307: Modulo 2 binomial transform of 3^n.

The programs for A100307, the canonical program `A100307.P6765515839092195374` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100307 has offset 0).

The definition of A100307 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100307.P6765515839092195374

`∑{#}[n, C(n, #)%2*3^#]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100307

/-- `∑{#}[n, C(n, #)%2*3^#]` -/
def P6765515839092195374.Spec : Prop :=
  ∀ n, (P6765515839092195374.a n : ℤ) = A100307 n

theorem P6765515839092195374.correct : P6765515839092195374.Spec := by
  intro n
  simp only [A100307]

end A100307

/-! ## A100307.P6315419929701372693

`2*(a(n-1)+a(and(n, n-1)))` with `a(0)=1`
-/

namespace A100307.P6315419929701372693
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat)

end

end A100307.P6315419929701372693

namespace A100307

/-- `2*(a(n-1)+a(and(n, n-1)))` -/
def P6315419929701372693.Spec : Prop :=
  ∀ n, (P6315419929701372693.a n : ℤ) = A100307 n

end A100307

/-! ## A100307.P1658410839617841274

`2*a(and(n, n-1))-ceil(-(2*a(n-1)))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A100307.P1658410839617841274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat - (-(2 * a (n - 1)))

end

end A100307.P1658410839617841274

namespace A100307

/-- `2*a(and(n, n-1))-ceil(-(2*a(n-1)))` -/
def P1658410839617841274.Spec : Prop :=
  ∀ n, P1658410839617841274.a n = A100307 n

end A100307

/-! ## A100307.P13430230922373148425

`2*a(and(n, n-1))-round(-(2*a(n-1)))` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A100307.P13430230922373148425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat - (-(2 * a (n - 1)))

end

end A100307.P13430230922373148425

namespace A100307

/-- `2*a(and(n, n-1))-round(-(2*a(n-1)))` -/
def P13430230922373148425.Spec : Prop :=
  ∀ n, P13430230922373148425.a n = A100307 n

end A100307

/-! ## A100307.P18326583511744885665

`∏{p}[A019565(n), A000244(A048675(#))+1]`
-/

namespace A100307.P18326583511744885665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (A000244 (A048675 p).toNat + 1)

end

end A100307.P18326583511744885665

namespace A100307

/-- `∏{p}[A019565(n), A000244(A048675(#))+1]` -/
def P18326583511744885665.Spec : Prop :=
  ∀ n, P18326583511744885665.a n = A100307 n

end A100307

/-! ## A100307.P7772785221083954773

`A100736(2*n)/A100736(n)`
-/

namespace A100307.P7772785221083954773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100736 (2 * n) : ℚ) / (A100736 n : ℚ)

end

end A100307.P7772785221083954773

namespace A100307

/-- `A100736(2*n)/A100736(n)` -/
def P7772785221083954773.Spec : Prop :=
  ∀ n, P7772785221083954773.a n = (A100307 n : ℚ)

end A100307

/-!
# A100308: Modulo 2 binomial transform of 5^n.

The programs for A100308, the canonical program `A100308.P17994117232983146947` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100308 has offset 0).

The definition of A100308 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100308.P17994117232983146947

`∑{#}[n, C(n, #)%2*5^#]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100308

/-- `∑{#}[n, C(n, #)%2*5^#]` -/
def P17994117232983146947.Spec : Prop :=
  ∀ n, (P17994117232983146947.a n : ℤ) = A100308 n

theorem P17994117232983146947.correct : P17994117232983146947.Spec := by
  intro n
  simp only [A100308]

end A100308

/-! ## A100308.P953500606552841385

`2*(a(and(n, n-1))+2*a(n-1))` with `a(0)=1`
-/

namespace A100308.P953500606552841385
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 2 * a (n - 1))

end

end A100308.P953500606552841385

namespace A100308

/-- `2*(a(and(n, n-1))+2*a(n-1))` -/
def P953500606552841385.Spec : Prop :=
  ∀ n, (P953500606552841385.a n : ℤ) = A100308 n

end A100308

/-! ## A100308.P5371062503822258374

`∑{d}[A019565(n), A000351(A048675(#))]`
-/

namespace A100308.P5371062503822258374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000351 (A048675 d).toNat

end

end A100308.P5371062503822258374

namespace A100308

/-- `∑{d}[A019565(n), A000351(A048675(#))]` -/
def P5371062503822258374.Spec : Prop :=
  ∀ n, P5371062503822258374.a n = A100308 n

end A100308

/-! ## A100308.P7731378349890421346

`∏{p}[A001317(n), A033042(#)]`
-/

namespace A100308.P7731378349890421346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001317 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A033042 p

end

end A100308.P7731378349890421346

namespace A100308

/-- `∏{p}[A001317(n), A033042(#)]` -/
def P7731378349890421346.Spec : Prop :=
  ∀ n, P7731378349890421346.a n = A100308 n

end A100308

/-! ## A100308.P866749051680949535

`∏{p}[A053576(n), A033042(#)]`
-/

namespace A100308.P866749051680949535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053576 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A033042 p

end

end A100308.P866749051680949535

namespace A100308

/-- `∏{p}[A053576(n), A033042(#)]` -/
def P866749051680949535.Spec : Prop :=
  ∀ n, P866749051680949535.a n = A100308 n

end A100308

/-!
# A100309: Modulo 2 binomial transform of 6^n.

The programs for A100309, the canonical program `A100309.P8724875875949693654` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100309 has offset 0).

The definition of A100309 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100309.P8724875875949693654

`∑{#}[n, C(n, #)%2*6^#]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100309

/-- `∑{#}[n, C(n, #)%2*6^#]` -/
def P8724875875949693654.Spec : Prop :=
  ∀ n, (P8724875875949693654.a n : ℤ) = A100309 n

theorem P8724875875949693654.correct : P8724875875949693654.Spec := by
  intro n
  simp only [A100309]

end A100309

/-! ## A100309.P11826223244437257782

`2*a(and(n, n-1))+5*a(n-1)` with `a(0)=1`
-/

namespace A100309.P11826223244437257782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 5 * a (n - 1)

end

end A100309.P11826223244437257782

namespace A100309

/-- `2*a(and(n, n-1))+5*a(n-1)` -/
def P11826223244437257782.Spec : Prop :=
  ∀ n, (P11826223244437257782.a n : ℤ) = A100309 n

end A100309

/-! ## A100309.P9819170390986319243

`A100739(2*n)/A100739(n)`
-/

namespace A100309.P9819170390986319243
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100739 (2 * n) : ℚ) / (A100739 n : ℚ)

end

end A100309.P9819170390986319243

namespace A100309

/-- `A100739(2*n)/A100739(n)` -/
def P9819170390986319243.Spec : Prop :=
  ∀ n, P9819170390986319243.a n = (A100309 n : ℚ)

end A100309

/-! ## A100309.P15159378066638431594

`∏{p}[A001317(n), A033043(#)]`
-/

namespace A100309.P15159378066638431594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001317 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A033043 p

end

end A100309.P15159378066638431594

namespace A100309

/-- `∏{p}[A001317(n), A033043(#)]` -/
def P15159378066638431594.Spec : Prop :=
  ∀ n, P15159378066638431594.a n = A100309 n

end A100309

/-! ## A100309.P14973547529374600238

`∏{p}[A053576(n), A033043(#)]`
-/

namespace A100309.P14973547529374600238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053576 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A033043 p

end

end A100309.P14973547529374600238

namespace A100309

/-- `∏{p}[A053576(n), A033043(#)]` -/
def P14973547529374600238.Spec : Prop :=
  ∀ n, P14973547529374600238.a n = A100309 n

end A100309

/-!
# A100310: Modulo 2 binomial transform of 7^n.

The programs for A100310, the canonical program `A100310.P6690460276388831562` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100310 has offset 0).

The definition of A100310 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100310.P6690460276388831562

`∑{#}[n, C(n, #)%2*7^#]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100310

/-- `∑{#}[n, C(n, #)%2*7^#]` -/
def P6690460276388831562.Spec : Prop :=
  ∀ n, (P6690460276388831562.a n : ℤ) = A100310 n

theorem P6690460276388831562.correct : P6690460276388831562.Spec := by
  intro n
  simp only [A100310]

end A100310

/-! ## A100310.P15977019918682993160

`2*a(and(n, n-1))+6*a(n-1)` with `a(0)=1`
-/

namespace A100310.P15977019918682993160
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 6 * a (n - 1)

end

end A100310.P15977019918682993160

namespace A100310

/-- `2*a(and(n, n-1))+6*a(n-1)` -/
def P15977019918682993160.Spec : Prop :=
  ∀ n, (P15977019918682993160.a n : ℤ) = A100310 n

end A100310

/-! ## A100310.P16969994919707353321

`A100740(2*n)/A100740(n)`
-/

namespace A100310.P16969994919707353321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100740 (2 * n) : ℚ) / (A100740 n : ℚ)

end

end A100310.P16969994919707353321

namespace A100310

/-- `A100740(2*n)/A100740(n)` -/
def P16969994919707353321.Spec : Prop :=
  ∀ n, P16969994919707353321.a n = (A100310 n : ℚ)

end A100310

/-! ## A100310.P6724119632595215624

`A033044(A001317(n)+1)`
-/

namespace A100310.P6724119632595215624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033044 (A001317 n + 1).toNat

end

end A100310.P6724119632595215624

namespace A100310

/-- `A033044(A001317(n)+1)` -/
def P6724119632595215624.Spec : Prop :=
  ∀ n, P6724119632595215624.a n = A100310 n

end A100310

/-! ## A100310.P10748380453539603221

`A037455(A100307(n))`
-/

namespace A100310.P10748380453539603221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037455 (A100307 n).toNat

end

end A100310.P10748380453539603221

namespace A100310

/-- `A037455(A100307(n))` -/
def P10748380453539603221.Spec : Prop :=
  ∀ n, P10748380453539603221.a n = A100310 n

end A100310

/-!
# A100311: Modulo 2 binomial transform of 8^n.

The programs for A100311, the canonical program `A100311.P13125349089798149114` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100311 has offset 0).

The definition of A100311 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100311.P13125349089798149114

`∑{#}[n, C(n, #)%2*8^#]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100311

/-- `∑{#}[n, C(n, #)%2*8^#]` -/
def P13125349089798149114.Spec : Prop :=
  ∀ n, (P13125349089798149114.a n : ℤ) = A100311 n

theorem P13125349089798149114.correct : P13125349089798149114.Spec := by
  intro n
  simp only [A100311]

end A100311

/-! ## A100311.P5669623371176133148

`xor(8*a(n-1), a(n-1))` with `a(0)=1`
-/

namespace A100311.P5669623371176133148
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (8 * a (n - 1)) (a (n - 1))

end

end A100311.P5669623371176133148

namespace A100311

/-- `xor(8*a(n-1), a(n-1))` -/
def P5669623371176133148.Spec : Prop :=
  ∀ n, (P5669623371176133148.a n : ℤ) = A100311 n

end A100311

/-! ## A100311.P108345097325596415

`xor(lcm(8, a(n-1)), a(n-1))` with `a(0)=1`
-/

namespace A100311.P108345097325596415
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (Nat.lcm 8 (a (n - 1))) (a (n - 1))

end

end A100311.P108345097325596415

namespace A100311

/-- `xor(lcm(8, a(n-1)), a(n-1))` -/
def P108345097325596415.Spec : Prop :=
  ∀ n, (P108345097325596415.a n : ℤ) = A100311 n

end A100311

/-! ## A100311.P2360487288974380513

`and(9*a(n-1), 25*a(n-1))` with `a(0)=1`
-/

namespace A100311.P2360487288974380513
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land (9 * a (n - 1)) (25 * a (n - 1))

end

end A100311.P2360487288974380513

namespace A100311

/-- `and(9*a(n-1), 25*a(n-1))` -/
def P2360487288974380513.Spec : Prop :=
  ∀ n, (P2360487288974380513.a n : ℤ) = A100311 n

end A100311

/-! ## A100311.P3596402216707382578

`and(11*a(n-1), ∑[A001018(n)])` with `a(0)=1`
-/

namespace A100311.P3596402216707382578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001018 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (11 * a (n - 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100311.P3596402216707382578

namespace A100311

/-- `and(11*a(n-1), ∑[A001018(n)])` -/
def P3596402216707382578.Spec : Prop :=
  ∀ n, P3596402216707382578.a n = A100311 n

end A100311

/-! ## A100311.P5006529384409773426

`A048723(A000217(n+10)-(n+1))`
-/

namespace A100311.P5006529384409773426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048723 (A000217 (n + 10) - (n + 1 : ℤ)).toNat

end

end A100311.P5006529384409773426

namespace A100311

/-- `A048723(A000217(n+10)-(n+1))` -/
def P5006529384409773426.Spec : Prop :=
  ∀ n, P5006529384409773426.a n = A100311 n

end A100311

/-!
# A100312: Number of 3 X n binary matrices avoiding simultaneously the right angled numbered polyomino patterns (ranpp) (10;0) and (01;1).

The programs for A100312, the canonical program `A100312.P4930628716042739121` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100312 has offset 0).

The definition of A100312 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100312.P2688047435445954742

`2^(n-1)*(n²+5*n+2)`
-/

namespace A100312.P2688047435445954742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n ^ 2 + 5 * n + 2 : ℚ)

end

end A100312.P2688047435445954742

namespace A100312

/-- `2^(n-1)*(n²+5*n+2)` -/
def P2688047435445954742.Spec : Prop :=
  ∀ n, P2688047435445954742.a n = (A100312 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2688047435445954742.correct : P2688047435445954742.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100312, Nat.add_sub_cancel, A100312.P2688047435445954742.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100312, Nat.add_sub_cancel, A100312.P2688047435445954742.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A100312

/-! ## A100312.P62954471337046897

`ogf((1+2x-4x^2)/(1-6x+12x^2-8x^3))`
-/

namespace A100312.P62954471337046897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -4] [1, -6, 12, -8] n

end

end A100312.P62954471337046897

namespace A100312

/-- `ogf((1+2x-4x^2)/(1-6x+12x^2-8x^3))` -/
def P62954471337046897.Spec : Prop :=
  ∀ n, P62954471337046897.a n = A100312 n

/-- Found by the tactic `generating_function`. -/
theorem P62954471337046897.correct : P62954471337046897.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100312, Nat.add_sub_cancel, A100312.P62954471337046897.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100312

/-! ## A100312.P3414491830685717325

`(C(n+3, 2)-2)*2^n`
-/

namespace A100312.P3414491830685717325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 3) 2 : ℤ) - 2) * (2 ^ n : ℤ)

end

end A100312.P3414491830685717325

namespace A100312

/-- `(C(n+3, 2)-2)*2^n` -/
def P3414491830685717325.Spec : Prop :=
  ∀ n, P3414491830685717325.a n = A100312 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3414491830685717325.correct : P3414491830685717325.Spec := by
  sequence_tactic Tactics.keepers_merged [A100312] [A100312.P3414491830685717325.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a] []

end A100312

/-! ## A100312.P4912471567429476319

`(∑[n+2]-1)/tan(acot(2^n))`
-/

namespace A100312.P4912471567429476319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 : ℝ) / Real.tan (SequenceMachineLib.acot (2 ^ n : ℝ))

end

end A100312.P4912471567429476319

namespace A100312

/-- `(∑[n+2]-1)/tan(acot(2^n))` -/
def P4912471567429476319.Spec : Prop :=
  ∀ n, P4912471567429476319.a n = (A100312 n : ℝ)

end A100312

/-! ## A100312.P17664184755485187547

`(∑[-xor(n, -1)]+n)*2^n`
-/

namespace A100312.P17664184755485187547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)) * (2 ^ n : ℤ)

end

end A100312.P17664184755485187547

namespace A100312

/-- `(∑[-xor(n, -1)]+n)*2^n` -/
def P17664184755485187547.Spec : Prop :=
  ∀ n, P17664184755485187547.a n = A100312 n

end A100312

/-! ## A100312.P13550426991355347632

`(∑[n+1]+n)/tan(acot(2))^n`
-/

namespace A100312.P13550426991355347632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + n : ℕ) : ℝ) / Real.tan (SequenceMachineLib.acot (2 : ℝ)) ^ n

end

end A100312.P13550426991355347632

namespace A100312

/-- `(∑[n+1]+n)/tan(acot(2))^n` -/
def P13550426991355347632.Spec : Prop :=
  ∀ n, P13550426991355347632.a n = (A100312 n : ℝ)

end A100312

/-! ## A100312.P4930628716042739121

`Δ[n*2^n]+2*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100312

/-- `Δ[n*2^n]+2*a(n-1)` -/
def P4930628716042739121.Spec : Prop :=
  ∀ n, P4930628716042739121.a n = A100312 n

theorem P4930628716042739121.correct : P4930628716042739121.Spec := by
  intro n
  simp only [A100312]

end A100312

/-! ## A100312.P3313496059660965031

`A080929(n+1)-2^(n+1)`
-/

namespace A100312.P3313496059660965031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080929 (n + 1) - (2 ^ (n + 1) : ℤ)

end

end A100312.P3313496059660965031

namespace A100312

/-- `A080929(n+1)-2^(n+1)` -/
def P3313496059660965031.Spec : Prop :=
  ∀ n, P3313496059660965031.a n = A100312 n

end A100312

/-! ## A100312.P519378038112617327

`A052482(n+2)-2^(n+1)`
-/

namespace A100312.P519378038112617327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052482 (n + 2) - (2 ^ (n + 1) : ℤ)

end

end A100312.P519378038112617327

namespace A100312

/-- `A052482(n+2)-2^(n+1)` -/
def P519378038112617327.Spec : Prop :=
  ∀ n, P519378038112617327.a n = A100312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P519378038112617327.correct : P519378038112617327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100312] [A100312.P519378038112617327.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a] [A052482, A052482.P18303138726562643083.a]

end A100312

/-! ## A100312.P4377740203798491088

`∑[∑[n+3]*A131577(n)]+1`
-/

namespace A100312.P4377740203798491088
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A100312.P4377740203798491088

namespace A100312

/-- `∑[∑[n+3]*A131577(n)]+1` -/
def P4377740203798491088.Spec : Prop :=
  ∀ n, P4377740203798491088.a n = A100312 n

end A100312

/-! ## A100312.P1757317791491954200

`A130129(n)+A100381(n)`
-/

namespace A100312.P1757317791491954200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130129 n + A100381 n

end

end A100312.P1757317791491954200

namespace A100312

/-- `A130129(n)+A100381(n)` -/
def P1757317791491954200.Spec : Prop :=
  ∀ n, P1757317791491954200.a n = A100312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1757317791491954200.correct : P1757317791491954200.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100312] [A100312.P1757317791491954200.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a] [A100381, A100381.P11000662029855507408.a, A130129, A130129.P11653450629785786375.a]

end A100312

/-! ## A100312.P15312940397373025785

`A036289(n)+A001788(n+1)`
-/

namespace A100312.P15312940397373025785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n + A001788 (n + 1)

end

end A100312.P15312940397373025785

namespace A100312

/-- `A036289(n)+A001788(n+1)` -/
def P15312940397373025785.Spec : Prop :=
  ∀ n, P15312940397373025785.a n = A100312 n

end A100312

/-! ## A100312.P9723290440417727516

`A176027(n)+A001793(n+1)`
-/

namespace A100312.P9723290440417727516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176027 n + A001793 (n + 1)

end

end A100312.P9723290440417727516

namespace A100312

/-- `A176027(n)+A001793(n+1)` -/
def P9723290440417727516.Spec : Prop :=
  ∀ n, P9723290440417727516.a n = A100312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9723290440417727516.correct : P9723290440417727516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100312] [A100312.P9723290440417727516.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a] [A001793, A001793.P3369788768665076817.a, A176027, A176027.P5107042245820206540.a]

end A100312

/-! ## A100312.P603649450622743719

`A340257(n)+A058922(n+1)`
-/

namespace A100312.P603649450622743719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340257 n + A058922 (n + 1)

end

end A100312.P603649450622743719

namespace A100312

/-- `A340257(n)+A058922(n+1)` -/
def P603649450622743719.Spec : Prop :=
  ∀ n, P603649450622743719.a n = A100312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P603649450622743719.correct : P603649450622743719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100312] [A100312.P603649450622743719.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a] [A058922, A058922.P3560394704057486784.a, A340257, A340257.P4923736256052234749.a]

end A100312

/-! ## A100312.P3207556807820437040

`A014480(n)+2*A001788(n)`
-/

namespace A100312.P3207556807820437040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014480 n + 2 * A001788 n

end

end A100312.P3207556807820437040

namespace A100312

/-- `A014480(n)+2*A001788(n)` -/
def P3207556807820437040.Spec : Prop :=
  ∀ n, P3207556807820437040.a n = A100312 n

end A100312

/-! ## A100312.P5198776480745010578

`A340257(n)+2*A036289(n)`
-/

namespace A100312.P5198776480745010578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340257 n + 2 * A036289 n

end

end A100312.P5198776480745010578

namespace A100312

/-- `A340257(n)+2*A036289(n)` -/
def P5198776480745010578.Spec : Prop :=
  ∀ n, P5198776480745010578.a n = A100312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5198776480745010578.correct : P5198776480745010578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100312] [A100312.P5198776480745010578.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a] [A036289, A036289.P13525419631139213940.a, A340257, A340257.P4923736256052234749.a]

end A100312

/-! ## A100312.P1865649394857010891

`∑[2*A084851(n)]-A000079(n)`
-/

namespace A100312.P1865649394857010891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A084851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000079 n

end

end A100312.P1865649394857010891

namespace A100312

/-- `∑[2*A084851(n)]-A000079(n)` -/
def P1865649394857010891.Spec : Prop :=
  ∀ n, P1865649394857010891.a n = A100312 n

end A100312

/-! ## A100312.P1446420243489142711

`A176027(n+1)-A057711(n+2)`
-/

namespace A100312.P1446420243489142711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176027 (n + 1) - A057711 (n + 2)

end

end A100312.P1446420243489142711

namespace A100312

/-- `A176027(n+1)-A057711(n+2)` -/
def P1446420243489142711.Spec : Prop :=
  ∀ n, P1446420243489142711.a n = A100312 n

end A100312

/-! ## A100312.P2393808719634101442

`A176027(n+1)-A129952(n+2)`
-/

namespace A100312.P2393808719634101442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176027 (n + 1) - A129952 (n + 2)

end

end A100312.P2393808719634101442

namespace A100312

/-- `A176027(n+1)-A129952(n+2)` -/
def P2393808719634101442.Spec : Prop :=
  ∀ n, P2393808719634101442.a n = A100312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2393808719634101442.correct : P2393808719634101442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100312] [A100312.P2393808719634101442.a, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a] [A129952, A129952.P17553488655830504930.a, A176027, A176027.P5107042245820206540.a, A001793, A001793.P3369788768665076817.a]

end A100312

/-! ## A100312.P5962121657420807244

`A001788(n+1)+2*A001787(n)`
-/

namespace A100312.P5962121657420807244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001788 (n + 1) + 2 * A001787 n

end

end A100312.P5962121657420807244

namespace A100312

/-- `A001788(n+1)+2*A001787(n)` -/
def P5962121657420807244.Spec : Prop :=
  ∀ n, P5962121657420807244.a n = A100312 n

end A100312

/-!
# A100313: Number of 4 X n binary matrices avoiding simultaneously the right angled numbered polyomino patterns (ranpp) (10;0) and (01;1).

The programs for A100313, the canonical program `A100313.P13177501956981689051` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100313 has offset 0).

The definition of A100313 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100313.P13177501956981689051

`ogf((1+8x-8x^2-16x^3+16x^4)/(1-8x+24x^2-32x^3+16x^4))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100313

/-- `ogf((1+8x-8x^2-16x^3+16x^4)/(1-8x+24x^2-32x^3+16x^4))` -/
def P13177501956981689051.Spec : Prop :=
  ∀ n, P13177501956981689051.a n = A100313 n

theorem P13177501956981689051.correct : P13177501956981689051.Spec := by
  intro n
  simp only [A100313]

end A100313

/-! ## A100313.P12289164920810252229

`record[A081913(n)-A129953(n)]`
-/

namespace A100313.P12289164920810252229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081913 n - A129953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100313.P12289164920810252229

namespace A100313

/-- `record[A081913(n)-A129953(n)]` -/
def P12289164920810252229.Spec : Prop :=
  ∀ n, P12289164920810252229.a n = A100313 n

end A100313

/-! ## A100313.P4203572698206904596

`Δ[Δ[A290031(n)+A004277(n)]]`
-/

namespace A100313.P4203572698206904596
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290031 n + A004277 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100313.P4203572698206904596

namespace A100313

/-- `Δ[Δ[A290031(n)+A004277(n)]]` -/
def P4203572698206904596.Spec : Prop :=
  ∀ n, P4203572698206904596.a n = A100313 n

end A100313

/-! ## A100313.P13189063684916298236

`Δ[Δ[A290031(n)+A008458(n)]]`
-/

namespace A100313.P13189063684916298236
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290031 n + A008458 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100313.P13189063684916298236

namespace A100313

/-- `Δ[Δ[A290031(n)+A008458(n)]]` -/
def P13189063684916298236.Spec : Prop :=
  ∀ n, P13189063684916298236.a n = A100313 n

end A100313

/-! ## A100313.P6864074837591017356

`Δ[Δ[A290031(n)+A008486(n)]]`
-/

namespace A100313.P6864074837591017356
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290031 n + A008486 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100313.P6864074837591017356

namespace A100313

/-- `Δ[Δ[A290031(n)+A008486(n)]]` -/
def P6864074837591017356.Spec : Prop :=
  ∀ n, P6864074837591017356.a n = A100313 n

end A100313

/-! ## A100313.P832055578860650530

`Δ[Δ[A290031(n)+A008574(n)]]`
-/

namespace A100313.P832055578860650530
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290031 n + A008574 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100313.P832055578860650530

namespace A100313

/-- `Δ[Δ[A290031(n)+A008574(n)]]` -/
def P832055578860650530.Spec : Prop :=
  ∀ n, P832055578860650530.a n = A100313 n

end A100313

/-!
# A100314: Number of 2 X n 0-1 matrices avoiding simultaneously the right angled numbered polyomino patterns (ranpp) (00;1), (01;0), (10;0) and (01;1).

The programs for A100314, the canonical program `A100314.P9525572227045906692` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100314 has offset 0).

The definition of A100314 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100314.P9525572227045906692

`2^n+2*n`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100314

/-- `2^n+2*n` -/
def P9525572227045906692.Spec : Prop :=
  ∀ n, (P9525572227045906692.a n : ℤ) = A100314 n

theorem P9525572227045906692.correct : P9525572227045906692.Spec := by
  intro n
  simp only [A100314]

end A100314

/-! ## A100314.P2750879070865309116

`ogf((1-3x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A100314.P2750879070865309116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3] [1, -4, 5, -2] n

end

end A100314.P2750879070865309116

namespace A100314

/-- `ogf((1-3x^2)/(1-4x+5x^2-2x^3))` -/
def P2750879070865309116.Spec : Prop :=
  ∀ n, P2750879070865309116.a n = A100314 n

/-- Found by the tactic `generating_function`. -/
theorem P2750879070865309116.correct : P2750879070865309116.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100314, Nat.add_sub_cancel, A100314.P2750879070865309116.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100314

/-! ## A100314.P2554480711178366344

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A100314.P2554480711178366344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 8] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A100314.P2554480711178366344

namespace A100314

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P2554480711178366344.Spec : Prop :=
  ∀ n, P2554480711178366344.a n = A100314 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2554480711178366344.correct : P2554480711178366344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A100314, Nat.add_sub_cancel, A100314.P2554480711178366344.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A100314, Nat.add_sub_cancel, A100314.P2554480711178366344.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A100314

/-! ## A100314.P17091438837819327314

`record[(-sqrt(2))^n+n]`
-/

namespace A100314.P17091438837819327314
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (-Real.sqrt (2 : ℝ)) ^ n + (n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100314.P17091438837819327314

namespace A100314

/-- `record[(-sqrt(2))^n+n]` -/
def P17091438837819327314.Spec : Prop :=
  ∀ n, P17091438837819327314.a n = (A100314 n : ℝ)

end A100314

/-! ## A100314.P1438133890133869657

`abs(xor(-(2*n), 2^n))`
-/

namespace A100314.P1438133890133869657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (-(2 * n : ℤ)) (2 ^ n : ℤ)|

end

end A100314.P1438133890133869657

namespace A100314

/-- `abs(xor(-(2*n), 2^n))` -/
def P1438133890133869657.Spec : Prop :=
  ∀ n, P1438133890133869657.a n = A100314 n

end A100314

/-! ## A100314.P11543093146214170905

`∑{#}[n, 2^n^C(#, n)]`
-/

namespace A100314.P11543093146214170905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ n ^ Nat.choose k n

end

end A100314.P11543093146214170905

namespace A100314

/-- `∑{#}[n, 2^n^C(#, n)]` -/
def P11543093146214170905.Spec : Prop :=
  ∀ n, (P11543093146214170905.a n : ℤ) = A100314 n

end A100314

/-! ## A100314.P1618984809931299517

`∑[ogf((1-3x^2)/(1-3x+2x^2))]`
-/

namespace A100314.P1618984809931299517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100314.P1618984809931299517

namespace A100314

/-- `∑[ogf((1-3x^2)/(1-3x+2x^2))]` -/
def P1618984809931299517.Spec : Prop :=
  ∀ n, P1618984809931299517.a n = A100314 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1618984809931299517.correct : P1618984809931299517.Spec := by
  sequence_tactic Tactics.keepers_merged [A100314] [A100314.P1618984809931299517.f1, A100314.P1618984809931299517.a, A100314.P9525572227045906692.a] []

end A100314

/-! ## A100314.P15396248712216412719

`∑[2*(a(n-1)-1)]` with `a(0)=1, a(1)=3`
-/

namespace A100314.P15396248712216412719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  2 * (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100314.P15396248712216412719

namespace A100314

/-- `∑[2*(a(n-1)-1)]` -/
def P15396248712216412719.Spec : Prop :=
  ∀ n, P15396248712216412719.a n = A100314 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15396248712216412719.correct : P15396248712216412719.Spec := by
  sequence_tactic Tactics.keepers_merged [A100314] [A100314.P15396248712216412719.f1, A100314.P15396248712216412719.a, A100314.P9525572227045906692.a] []

end A100314

/-! ## A100314.P8086220838355491470

`2*(a(n-1)+2-n)` with `a(0)=1`
-/

namespace A100314.P8086220838355491470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + (2 - (n : ℤ)))

end

end A100314.P8086220838355491470

namespace A100314

/-- `2*(a(n-1)+2-n)` -/
def P8086220838355491470.Spec : Prop :=
  ∀ n, P8086220838355491470.a n = A100314 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8086220838355491470.correct : P8086220838355491470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100314, Nat.add_sub_cancel, A100314.P8086220838355491470.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100314, Nat.add_sub_cancel, A100314.P8086220838355491470.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A100314

/-! ## A100314.P2475220929555698399

`2*(2-(n-a(n-1)))` with `a(0)=1`
-/

namespace A100314.P2475220929555698399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (2 - ((n : ℤ) - a (n - 1)))

end

end A100314.P2475220929555698399

namespace A100314

/-- `2*(2-(n-a(n-1)))` -/
def P2475220929555698399.Spec : Prop :=
  ∀ n, P2475220929555698399.a n = A100314 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2475220929555698399.correct : P2475220929555698399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100314, Nat.add_sub_cancel, A100314.P2475220929555698399.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100314, Nat.add_sub_cancel, A100314.P2475220929555698399.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A100314

/-! ## A100314.P5645765561786423606

`∑[∑[2^(n-2%(n+1))]]`
-/

namespace A100314.P5645765561786423606
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - ((2 % (n + 1) : ℕ) : ℤ) : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100314.P5645765561786423606

namespace A100314

/-- `∑[∑[2^(n-2%(n+1))]]` -/
def P5645765561786423606.Spec : Prop :=
  ∀ n, P5645765561786423606.a n = (A100314 n : ℚ)

end A100314

/-! ## A100314.P12524769282799291327

`abs(xor(n-1, 2^n)+n+1)`
-/

namespace A100314.P12524769282799291327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor ((n : ℤ) - 1) (2 ^ n : ℤ) + (n + 1 : ℤ)|

end

end A100314.P12524769282799291327

namespace A100314

/-- `abs(xor(n-1, 2^n)+n+1)` -/
def P12524769282799291327.Spec : Prop :=
  ∀ n, P12524769282799291327.a n = A100314 n

end A100314

/-! ## A100314.P3745280426789394716

`a(n-1)+2^(n-1)+2` with `a(0)=1`
-/

namespace A100314.P3745280426789394716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 2

end

end A100314.P3745280426789394716

namespace A100314

/-- `a(n-1)+2^(n-1)+2` -/
def P3745280426789394716.Spec : Prop :=
  ∀ n, P3745280426789394716.a n = (A100314 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P3745280426789394716.correct : P3745280426789394716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100314, Nat.add_sub_cancel, A100314.P3745280426789394716.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100314, Nat.add_sub_cancel, A100314.P3745280426789394716.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A100314

/-! ## A100314.P607499630747286462

`(a(n-1)+2-n)/(1-1/2)` with `a(0)=1`
-/

namespace A100314.P607499630747286462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + (2 - (n : ℤ) : ℚ)) / (1 - (1 : ℚ) / 2)

end

end A100314.P607499630747286462

namespace A100314

/-- `(a(n-1)+2-n)/(1-1/2)` -/
def P607499630747286462.Spec : Prop :=
  ∀ n, P607499630747286462.a n = (A100314 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P607499630747286462.correct : P607499630747286462.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100314, Nat.add_sub_cancel, A100314.P607499630747286462.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100314, Nat.add_sub_cancel, A100314.P607499630747286462.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A100314

/-! ## A100314.P1917965925462941315

`(2-(n-a(n-1)))/(1-1/2)` with `a(0)=1`
-/

namespace A100314.P1917965925462941315
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 - ((n : ℚ) - a (n - 1))) / (1 - (1 : ℚ) / 2)

end

end A100314.P1917965925462941315

namespace A100314

/-- `(2-(n-a(n-1)))/(1-1/2)` -/
def P1917965925462941315.Spec : Prop :=
  ∀ n, P1917965925462941315.a n = (A100314 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1917965925462941315.correct : P1917965925462941315.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100314, Nat.add_sub_cancel, A100314.P1917965925462941315.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100314, Nat.add_sub_cancel, A100314.P1917965925462941315.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A100314

/-! ## A100314.P10348916984810179723

`∑[floor(a(n-1)+a(n-1)-2)]` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A100314.P10348916984810179723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100314.P10348916984810179723

namespace A100314

/-- `∑[floor(a(n-1)+a(n-1)-2)]` -/
def P10348916984810179723.Spec : Prop :=
  ∀ n, P10348916984810179723.a n = A100314 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10348916984810179723.correct : P10348916984810179723.Spec := by
  sequence_tactic Tactics.keepers_merged [A100314] [A100314.P10348916984810179723.f1, A100314.P10348916984810179723.a, A100314.P9525572227045906692.a] []

end A100314

/-! ## A100314.P13463061350411144965

`∑[floor(a(n-1)-(2-a(n-1)))]` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A100314.P13463061350411144965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100314.P13463061350411144965

namespace A100314

/-- `∑[floor(a(n-1)-(2-a(n-1)))]` -/
def P13463061350411144965.Spec : Prop :=
  ∀ n, P13463061350411144965.a n = A100314 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13463061350411144965.correct : P13463061350411144965.Spec := by
  sequence_tactic Tactics.keepers_merged [A100314] [A100314.P13463061350411144965.f1, A100314.P13463061350411144965.a, A100314.P9525572227045906692.a] []

end A100314

/-! ## A100314.P1688577747373490230

`floor(4-n+a(n-1)+a(n-1)-n)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A100314.P1688577747373490230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 - (n : ℤ) + (a (n - 1) + (a (n - 1) - (n : ℤ)))

end

end A100314.P1688577747373490230

namespace A100314

/-- `floor(4-n+a(n-1)+a(n-1)-n)` -/
def P1688577747373490230.Spec : Prop :=
  ∀ n, P1688577747373490230.a n = A100314 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1688577747373490230.correct : P1688577747373490230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100314, Nat.add_sub_cancel, A100314.P1688577747373490230.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100314, Nat.add_sub_cancel, A100314.P1688577747373490230.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A100314

/-! ## A100314.P7727133531035484875

`floor(4-(n-a(n-1)-a(n-1))-n)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A100314.P7727133531035484875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 - ((n : ℤ) - a (n - 1) - a (n - 1)) - (n : ℤ)

end

end A100314.P7727133531035484875

namespace A100314

/-- `floor(4-(n-a(n-1)-a(n-1))-n)` -/
def P7727133531035484875.Spec : Prop :=
  ∀ n, P7727133531035484875.a n = A100314 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7727133531035484875.correct : P7727133531035484875.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100314, Nat.add_sub_cancel, A100314.P7727133531035484875.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100314, Nat.add_sub_cancel, A100314.P7727133531035484875.a, A100314.P9525572227045906692.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A100314

/-! ## A100314.P11241999694365632555

`abs(1-A176691(n))`
-/

namespace A100314.P11241999694365632555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A176691 n|

end

end A100314.P11241999694365632555

namespace A100314

/-- `abs(1-A176691(n))` -/
def P11241999694365632555.Spec : Prop :=
  ∀ n, P11241999694365632555.a n = A100314 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11241999694365632555.correct : P11241999694365632555.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100314] [A100314.P11241999694365632555.a, A100314.P9525572227045906692.a] [A176691, A176691.P17064043536026468314.a]

end A100314

/-!
# A100315: Number of 3 X n 0-1 matrices avoiding simultaneously the right angled numbered polyomino patterns (ranpp) (00;1), (01;0), (10;0) and (01;1).

The programs for A100315, the canonical program `A100315.P7336412497841908468` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100315 has offset 0).

The definition of A100315 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100315.P12107553793598710985

`ogf((1+4x-13x^2+4x^3)/(1-4x+5x^2-2x^3))`
-/

namespace A100315.P12107553793598710985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -13, 4] [1, -4, 5, -2] n

end

end A100315.P12107553793598710985

namespace A100315

/-- `ogf((1+4x-13x^2+4x^3)/(1-4x+5x^2-2x^3))` -/
def P12107553793598710985.Spec : Prop :=
  ∀ n, P12107553793598710985.a n = A100315 n

/-- Found by the tactic `generating_function`. -/
theorem P12107553793598710985.correct : P12107553793598710985.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100315, Nat.add_sub_cancel, A100315.P12107553793598710985.a, A100315.P7336412497841908468.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100315

/-! ## A100315.P7336412497841908468

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=8, a(2)=14, a(3)=22`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100315

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P7336412497841908468.Spec : Prop :=
  ∀ n, P7336412497841908468.a n = A100315 n

theorem P7336412497841908468.correct : P7336412497841908468.Spec := by
  intro n
  simp only [A100315]

end A100315

/-! ## A100315.P5738003843970876782

`4*n-xor(-2, 2^n)`
-/

namespace A100315.P5738003843970876782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - Int.xor (-2) (2 ^ n : ℤ)

end

end A100315.P5738003843970876782

namespace A100315

/-- `4*n-xor(-2, 2^n)` -/
def P5738003843970876782.Spec : Prop :=
  ∀ n, P5738003843970876782.a n = A100315 n

end A100315

/-! ## A100315.P1345579931249290566

`xor(1, 2^n)+4*n+1`
-/

namespace A100315.P1345579931249290566
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 ^ n) + (4 * n + 1)

end

end A100315.P1345579931249290566

namespace A100315

/-- `xor(1, 2^n)+4*n+1` -/
def P1345579931249290566.Spec : Prop :=
  ∀ n, (P1345579931249290566.a n : ℤ) = A100315 n

end A100315

/-! ## A100315.P12327602472911193618

`∑[2*(a(n-1)-2)]` with `a(0)=1, a(1)=7, a(2)=6`
-/

namespace A100315.P12327602472911193618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 6] fun n f1 =>
  2 * (f1 (n - 1) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100315.P12327602472911193618

namespace A100315

/-- `∑[2*(a(n-1)-2)]` -/
def P12327602472911193618.Spec : Prop :=
  ∀ n, P12327602472911193618.a n = A100315 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12327602472911193618.correct : P12327602472911193618.Spec := by
  sequence_tactic Tactics.keepers_merged [A100315] [A100315.P12327602472911193618.f1, A100315.P12327602472911193618.a, A100315.P7336412497841908468.a] []

end A100315

/-! ## A100315.P11112875236789388629

`record[xor(3, n+2)]+2^n-1`
-/

namespace A100315.P11112875236789388629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) + ((2 ^ n : ℤ) - 1)

end

end A100315.P11112875236789388629

namespace A100315

/-- `record[xor(3, n+2)]+2^n-1` -/
def P11112875236789388629.Spec : Prop :=
  ∀ n, P11112875236789388629.a n = A100315 n

end A100315

/-! ## A100315.P14486905520746650722

`2*abs(a(n-1)-n-n)+6` with `a(0)=1`
-/

namespace A100315.P14486905520746650722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * |a (n - 1) - (n : ℤ) - (n : ℤ)| + 6

end

end A100315.P14486905520746650722

namespace A100315

/-- `2*abs(a(n-1)-n-n)+6` -/
def P14486905520746650722.Spec : Prop :=
  ∀ n, P14486905520746650722.a n = A100315 n

end A100315

/-! ## A100315.P5611217246958880934

`∑[a(n-1)+a(n-1)-4]` with `a(0)=1, a(1)=7, a(2)=6`
-/

namespace A100315.P5611217246958880934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 6] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100315.P5611217246958880934

namespace A100315

/-- `∑[a(n-1)+a(n-1)-4]` -/
def P5611217246958880934.Spec : Prop :=
  ∀ n, P5611217246958880934.a n = A100315 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5611217246958880934.correct : P5611217246958880934.Spec := by
  sequence_tactic Tactics.keepers_merged [A100315] [A100315.P5611217246958880934.f1, A100315.P5611217246958880934.a, A100315.P7336412497841908468.a] []

end A100315

/-! ## A100315.P16174245264731250695

`∑[a(n-1)-(4-a(n-1))]` with `a(0)=1, a(1)=7, a(2)=6`
-/

namespace A100315.P16174245264731250695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 6] fun n f1 =>
  f1 (n - 1) - (4 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100315.P16174245264731250695

namespace A100315

/-- `∑[a(n-1)-(4-a(n-1))]` -/
def P16174245264731250695.Spec : Prop :=
  ∀ n, P16174245264731250695.a n = A100315 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16174245264731250695.correct : P16174245264731250695.Spec := by
  sequence_tactic Tactics.keepers_merged [A100315] [A100315.P16174245264731250695.f1, A100315.P16174245264731250695.a, A100315.P7336412497841908468.a] []

end A100315

/-! ## A100315.P12631073683101762325

`2-2*(xor(1, 2*n-a(n-1))-3)` with `a(0)=1`
-/

namespace A100315.P12631073683101762325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - 2 * (Int.xor 1 ((2 * n : ℤ) - a (n - 1)) - 3)

end

end A100315.P12631073683101762325

namespace A100315

/-- `2-2*(xor(1, 2*n-a(n-1))-3)` -/
def P12631073683101762325.Spec : Prop :=
  ∀ n, P12631073683101762325.a n = A100315 n

end A100315

/-! ## A100315.P16653216521305801092

`A132824(n)+A008588(n)`
-/

namespace A100315.P16653216521305801092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132824 n + A008588 n

end

end A100315.P16653216521305801092

namespace A100315

/-- `A132824(n)+A008588(n)` -/
def P16653216521305801092.Spec : Prop :=
  ∀ n, P16653216521305801092.a n = A100315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16653216521305801092.correct : P16653216521305801092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100315] [A100315.P16653216521305801092.a, A100315.P7336412497841908468.a] [A008588, A008588.P12386450284809463491.a, A132824, A132824.P1174480420676348349.a]

end A100315

/-! ## A100315.P3972714120836588315

`A171449(n)+A016825(n)`
-/

namespace A100315.P3972714120836588315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171449 n + A016825 n

end

end A100315.P3972714120836588315

namespace A100315

/-- `A171449(n)+A016825(n)` -/
def P3972714120836588315.Spec : Prop :=
  ∀ n, P3972714120836588315.a n = A100315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3972714120836588315.correct : P3972714120836588315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100315] [A100315.P3972714120836588315.a, A100315.P7336412497841908468.a] [A016825, A016825.P4712696052905976233.a, A171449, A171449.P7216295599149660589.a]

end A100315

/-! ## A100315.P15598139953343515152

`A081494(n+1)+A062545(n)`
-/

namespace A100315.P15598139953343515152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081494 (n + 1) + A062545 n

end

end A100315.P15598139953343515152

namespace A100315

/-- `A081494(n+1)+A062545(n)` -/
def P15598139953343515152.Spec : Prop :=
  ∀ n, P15598139953343515152.a n = A100315 n

end A100315

/-! ## A100315.P12646570255768919191

`A166977(n)+A047522(n+1)`
-/

namespace A100315.P12646570255768919191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166977 n + A047522 (n + 1)

end

end A100315.P12646570255768919191

namespace A100315

/-- `A166977(n)+A047522(n+1)` -/
def P12646570255768919191.Spec : Prop :=
  ∀ n, P12646570255768919191.a n = A100315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12646570255768919191.correct : P12646570255768919191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100315] [A100315.P12646570255768919191.a, A100315.P7336412497841908468.a] [A047522, A047522.P11200324688418318861.a, A166977, A166977.P9076702569533789481.a]

end A100315

/-! ## A100315.P17734287154783941134

`A163300(n+1)+A100314(n)`
-/

namespace A100315.P17734287154783941134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (n + 1) + A100314 n

end

end A100315.P17734287154783941134

namespace A100315

/-- `A163300(n+1)+A100314(n)` -/
def P17734287154783941134.Spec : Prop :=
  ∀ n, P17734287154783941134.a n = A100315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17734287154783941134.correct : P17734287154783941134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100315] [A100315.P17734287154783941134.a, A100315.P7336412497841908468.a] [A100314, A100314.P9525572227045906692.a, A163300, A163300.P1361614670703855082.a]

end A100315

/-! ## A100315.P13618543701672753781

`A155559(n)+A133653(n+1)`
-/

namespace A100315.P13618543701672753781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n + A133653 (n + 1)

end

end A100315.P13618543701672753781

namespace A100315

/-- `A155559(n)+A133653(n+1)` -/
def P13618543701672753781.Spec : Prop :=
  ∀ n, P13618543701672753781.a n = A100315 n

end A100315

/-! ## A100315.P12169145939981994595

`A155559(n)+A103517(2*n)`
-/

namespace A100315.P12169145939981994595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n + A103517 (2 * n)

end

end A100315.P12169145939981994595

namespace A100315

/-- `A155559(n)+A103517(2*n)` -/
def P12169145939981994595.Spec : Prop :=
  ∀ n, P12169145939981994595.a n = A100315 n

end A100315

/-! ## A100315.P3545134653551140437

`A255047(n)+A062545(2*n)`
-/

namespace A100315.P3545134653551140437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + A062545 (2 * n)

end

end A100315.P3545134653551140437

namespace A100315

/-- `A255047(n)+A062545(2*n)` -/
def P3545134653551140437.Spec : Prop :=
  ∀ n, P3545134653551140437.a n = A100315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3545134653551140437.correct : P3545134653551140437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100315] [A100315.P3545134653551140437.a, A100315.P7336412497841908468.a] [A062545, A062545.P6705614786321892376.a, A255047, A255047.P15151361186674472798.a]

end A100315

/-! ## A100315.P11942766288723638682

`A000079(n)+2*comp[A004277(n)]`
-/

namespace A100315.P11942766288723638682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A100315.P11942766288723638682

namespace A100315

/-- `A000079(n)+2*comp[A004277(n)]` -/
def P11942766288723638682.Spec : Prop :=
  ∀ n, P11942766288723638682.a n = A100315 n

end A100315

/-! ## A100315.P9792354270919174835

`A163300(n+1)+∑[A094373(n)]+n`
-/

namespace A100315.P9792354270919174835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ))

end

end A100315.P9792354270919174835

namespace A100315

/-- `A163300(n+1)+∑[A094373(n)]+n` -/
def P9792354270919174835.Spec : Prop :=
  ∀ n, P9792354270919174835.a n = A100315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9792354270919174835.correct : P9792354270919174835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100315] [A100315.P9792354270919174835.f1, A100315.P9792354270919174835.a, A100315.P7336412497841908468.a] [A094373, A094373.P16878444854315470639.a, A163300, A163300.P1361614670703855082.a]

end A100315

/-!
# A100316: Number of 4 X n 0-1 matrices avoiding simultaneously the right angled numbered polyomino patterns (ranpp) (00;1), (01;0), (10;0) and (01;1).

The programs for A100316, the canonical program `A100316.P12297928385327092499` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100316 has offset 0).

The definition of A100316 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100316.P12297928385327092499

`ogf((1+12x-35x^2+16x^3)/(1-4x+5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100316

/-- `ogf((1+12x-35x^2+16x^3)/(1-4x+5x^2-2x^3))` -/
def P12297928385327092499.Spec : Prop :=
  ∀ n, P12297928385327092499.a n = A100316 n

theorem P12297928385327092499.correct : P12297928385327092499.Spec := by
  intro n
  simp only [A100316]

end A100316

/-! ## A100316.P15200056059547876873

`A255047(n)+3*A062545(n)`
-/

namespace A100316.P15200056059547876873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + 3 * A062545 n

end

end A100316.P15200056059547876873

namespace A100316

/-- `A255047(n)+3*A062545(n)` -/
def P15200056059547876873.Spec : Prop :=
  ∀ n, P15200056059547876873.a n = A100316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15200056059547876873.correct : P15200056059547876873.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100316, Nat.add_sub_cancel, A100316.P15200056059547876873.a, A100316.P12297928385327092499.a, A062545, A062545.P6705614786321892376.a, A255047, A255047.P15151361186674472798.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 12, -35, 16] [1, -4, 5, -2] [1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2, 2] [1, -3, 2] [1, -1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 5, -3] [1, -2, 1] [1, -2] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100316

/-! ## A100316.P14902676668082116420

`A008486(A062545(n))+A000225(n)`
-/

namespace A100316.P14902676668082116420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A062545 n).toNat + A000225 n

end

end A100316.P14902676668082116420

namespace A100316

/-- `A008486(A062545(n))+A000225(n)` -/
def P14902676668082116420.Spec : Prop :=
  ∀ n, P14902676668082116420.a n = A100316 n

end A100316

/-! ## A100316.P4325307927337916662

`A083318(n)+A019426(A062545(n))`
-/

namespace A100316.P4325307927337916662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 n + A019426 (A062545 n).toNat

end

end A100316.P4325307927337916662

namespace A100316

/-- `A083318(n)+A019426(A062545(n))` -/
def P4325307927337916662.Spec : Prop :=
  ∀ n, P4325307927337916662.a n = A100316 n

end A100316

/-! ## A100316.P2985708790324987717

`A255047(n)+A008585(A062545(n))`
-/

namespace A100316.P2985708790324987717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + A008585 (A062545 n).toNat

end

end A100316.P2985708790324987717

namespace A100316

/-- `A255047(n)+A008585(A062545(n))` -/
def P2985708790324987717.Spec : Prop :=
  ∀ n, P2985708790324987717.a n = A100316 n

end A100316

/-! ## A100316.P17432817536145100070

`A062709(n)-A084060(A103517(n))`
-/

namespace A100316.P17432817536145100070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062709 n - A084060 (A103517 n).toNat

end

end A100316.P17432817536145100070

namespace A100316

/-- `A062709(n)-A084060(A103517(n))` -/
def P17432817536145100070.Spec : Prop :=
  ∀ n, P17432817536145100070.a n = A100316 n

end A100316

/-! ## A100316.P11203947671425403239

`A081494(n+1)+A062545(A062545(n))`
-/

namespace A100316.P11203947671425403239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081494 (n + 1) + A062545 (A062545 n).toNat

end

end A100316.P11203947671425403239

namespace A100316

/-- `A081494(n+1)+A062545(A062545(n))` -/
def P11203947671425403239.Spec : Prop :=
  ∀ n, P11203947671425403239.a n = A100316 n

end A100316

/-! ## A100316.P18204285630325020662

`A255047(n)+A062545(A062545(n)+n)`
-/

namespace A100316.P18204285630325020662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + A062545 (A062545 n + (n : ℤ)).toNat

end

end A100316.P18204285630325020662

namespace A100316

/-- `A255047(n)+A062545(A062545(n)+n)` -/
def P18204285630325020662.Spec : Prop :=
  ∀ n, P18204285630325020662.a n = A100316 n

end A100316

/-!
# A100317: Numbers k such that exactly one of k - 1 and k + 1 is prime.

The programs for A100317, the canonical program `A100317.P11661269307119985409` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100317 has offset 1).

The definition of A100317 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100317.P11661269307119985409

`∪[A025584(n+1), A107986(n+1)]-1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A100317

/-- `∪[A025584(n+1), A107986(n+1)]-1` -/
def P11661269307119985409.Spec : Prop :=
  ∀ n, P11661269307119985409.a n = A100317 (n + 1)

theorem P11661269307119985409.correct : P11661269307119985409.Spec := by
  intro n
  simp only [A100317, Nat.add_sub_cancel]

end A100317

/-! ## A100317.P6681018853288202127

`eq[A014017(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P6681018853288202127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014017 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P6681018853288202127

namespace A100317

/-- `eq[A014017(n+1)+2, A002126(n+1)]` -/
def P6681018853288202127.Spec : Prop :=
  ∀ n, (P6681018853288202127.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P13826819861646601960

`eq[A014289(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P13826819861646601960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014289 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P13826819861646601960

namespace A100317

/-- `eq[A014289(n+1)+2, A002126(n+1)]` -/
def P13826819861646601960.Spec : Prop :=
  ∀ n, (P13826819861646601960.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P14433437932543061544

`eq[A014625(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P14433437932543061544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014625 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P14433437932543061544

namespace A100317

/-- `eq[A014625(n+1)+2, A002126(n+1)]` -/
def P14433437932543061544.Spec : Prop :=
  ∀ n, (P14433437932543061544.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P14890748551058806504

`eq[A014737(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P14890748551058806504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014737 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P14890748551058806504

namespace A100317

/-- `eq[A014737(n+1)+2, A002126(n+1)]` -/
def P14890748551058806504.Spec : Prop :=
  ∀ n, (P14890748551058806504.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P17523745590401510847

`eq[A014961(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P17523745590401510847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014961 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P17523745590401510847

namespace A100317

/-- `eq[A014961(n+1)+2, A002126(n+1)]` -/
def P17523745590401510847.Spec : Prop :=
  ∀ n, (P17523745590401510847.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P4151128760505433648

`eq[1, A343730(2*(n+1))]+1`
-/

namespace A100317.P4151128760505433648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343730 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A100317.P4151128760505433648

namespace A100317

/-- `eq[1, A343730(2*(n+1))]+1` -/
def P4151128760505433648.Spec : Prop :=
  ∀ n, (P4151128760505433648.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P14907233551002595860

`lt[A343730(2*n+2), 2]+1`
-/

namespace A100317.P14907233551002595860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343730 (2 * n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A100317.P14907233551002595860

namespace A100317

/-- `lt[A343730(2*n+2), 2]+1` -/
def P14907233551002595860.Spec : Prop :=
  ∀ n, (P14907233551002595860.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P11421761450358829852

`lt[A343730(A004273(n)+1), 2]`
-/

namespace A100317.P11421761450358829852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343730 (A004273 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A100317.P11421761450358829852

namespace A100317

/-- `lt[A343730(A004273(n)+1), 2]` -/
def P11421761450358829852.Spec : Prop :=
  ∀ n, (P11421761450358829852.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P1774622170053639237

`lt[A343730(A028310(2*n)), 2]`
-/

namespace A100317.P1774622170053639237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343730 (A028310 (2 * n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A100317.P1774622170053639237

namespace A100317

/-- `lt[A343730(A028310(2*n)), 2]` -/
def P1774622170053639237.Spec : Prop :=
  ∀ n, (P1774622170053639237.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P7054649583627748005

`lt[A343730(A028310(n)+n), 2]`
-/

namespace A100317.P7054649583627748005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343730 (A028310 n + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A100317.P7054649583627748005

namespace A100317

/-- `lt[A343730(A028310(n)+n), 2]` -/
def P7054649583627748005.Spec : Prop :=
  ∀ n, (P7054649583627748005.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P648007880210772721

`eq[A015073(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P648007880210772721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015073 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P648007880210772721

namespace A100317

/-- `eq[A015073(n+1)+2, A002126(n+1)]` -/
def P648007880210772721.Spec : Prop :=
  ∀ n, (P648007880210772721.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P10120270229114034069

`eq[A015153(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P10120270229114034069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015153 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P10120270229114034069

namespace A100317

/-- `eq[A015153(n+1)+2, A002126(n+1)]` -/
def P10120270229114034069.Spec : Prop :=
  ∀ n, (P10120270229114034069.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P7547511361752203952

`eq[A015297(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P7547511361752203952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015297 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P7547511361752203952

namespace A100317

/-- `eq[A015297(n+1)+2, A002126(n+1)]` -/
def P7547511361752203952.Spec : Prop :=
  ∀ n, (P7547511361752203952.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P10659919184790113585

`eq[A015505(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P10659919184790113585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015505 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P10659919184790113585

namespace A100317

/-- `eq[A015505(n+1)+2, A002126(n+1)]` -/
def P10659919184790113585.Spec : Prop :=
  ∀ n, (P10659919184790113585.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P4076608646933344223

`eq[A015681(n+1)+2, A002126(n+1)]`
-/

namespace A100317.P4076608646933344223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015681 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P4076608646933344223

namespace A100317

/-- `eq[A015681(n+1)+2, A002126(n+1)]` -/
def P4076608646933344223.Spec : Prop :=
  ∀ n, (P4076608646933344223.a n : ℤ) = A100317 (n + 1)

end A100317

/-! ## A100317.P3415101540542763738

`eq[A002126(n), A002126(A187038(n))]-1`
-/

namespace A100317.P3415101540542763738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (A187038 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A100317.P3415101540542763738

namespace A100317

/-- `eq[A002126(n), A002126(A187038(n))]-1` -/
def P3415101540542763738.Spec : Prop :=
  ∀ n, P3415101540542763738.a n = A100317 (n + 1)

end A100317

/-! ## A100317.P6259654539716316515

`eq[A002126(n+1), A002126(A187038(n+1))]`
-/

namespace A100317.P6259654539716316515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002126 (A187038 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100317.P6259654539716316515

namespace A100317

/-- `eq[A002126(n+1), A002126(A187038(n+1))]` -/
def P6259654539716316515.Spec : Prop :=
  ∀ n, (P6259654539716316515.a n : ℤ) = A100317 (n + 1)

end A100317

/-!
# A100318: Numbers n such that at least one of n-1 and n+1 is composite.

The programs for A100318, the canonical program `A100318.P17095725171134732642` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100318 has offset 1).

The definition of A100318 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100318.P3471498312690279327

`lt[A326041(1+n), n]`
-/

namespace A100318.P3471498312690279327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326041 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A100318.P3471498312690279327

namespace A100318

/-- `lt[A326041(1+n), n]` -/
def P3471498312690279327.Spec : Prop :=
  ∀ n, (P3471498312690279327.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P2684466989121918110

`lt[A079068(1+n)+1, n]`
-/

namespace A100318.P2684466989121918110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (1 + n) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A100318.P2684466989121918110

namespace A100318

/-- `lt[A079068(1+n)+1, n]` -/
def P2684466989121918110.Spec : Prop :=
  ∀ n, (P2684466989121918110.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P9911894019076068294

`lt[A268674(n+1)+1, n]`
-/

namespace A100318.P9911894019076068294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268674 (n + 1) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A100318.P9911894019076068294

namespace A100318

/-- `lt[A268674(n+1)+1, n]` -/
def P9911894019076068294.Spec : Prop :=
  ∀ n, (P9911894019076068294.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P18064140251470162055

`lt[1, A349348(n+1)+n]`
-/

namespace A100318.P18064140251470162055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349348 (n + 1) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A100318.P18064140251470162055

namespace A100318

/-- `lt[1, A349348(n+1)+n]` -/
def P18064140251470162055.Spec : Prop :=
  ∀ n, (P18064140251470162055.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P6387331443381164392

`lt[A353412(n+1)+1, n]`
-/

namespace A100318.P6387331443381164392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353412 (n + 1) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A100318.P6387331443381164392

namespace A100318

/-- `lt[A353412(n+1)+1, n]` -/
def P6387331443381164392.Spec : Prop :=
  ∀ n, (P6387331443381164392.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P18389195820187585977

`comp[A144834(n+1)-1]+3`
-/

namespace A100318.P18389195820187585977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144834 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3

end

end A100318.P18389195820187585977

namespace A100318

/-- `comp[A144834(n+1)-1]+3` -/
def P18389195820187585977.Spec : Prop :=
  ∀ n, (P18389195820187585977.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P18392354942900418064

`comp[A001359(n+1)-2]+3`
-/

namespace A100318.P18392354942900418064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3

end

end A100318.P18392354942900418064

namespace A100318

/-- `comp[A001359(n+1)-2]+3` -/
def P18392354942900418064.Spec : Prop :=
  ∀ n, (P18392354942900418064.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P17238294668597120141

`lt[A353749(n+1), (1-n)²]`
-/

namespace A100318.P17238294668597120141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A100318.P17238294668597120141

namespace A100318

/-- `lt[A353749(n+1), (1-n)²]` -/
def P17238294668597120141.Spec : Prop :=
  ∀ n, (P17238294668597120141.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P17095725171134732642

`A071538(a(n-1))+n+3` with `a(0)=3`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A100318

/-- `A071538(a(n-1))+n+3` -/
def P17095725171134732642.Spec : Prop :=
  ∀ n, P17095725171134732642.a n = A100318 (n + 1)

theorem P17095725171134732642.correct : P17095725171134732642.Spec := by
  intro n
  simp only [A100318, Nat.add_sub_cancel]

end A100318

/-! ## A100318.P13885813368483953097

`∪[A005381(n+1), A072668(n+1)]`
-/

namespace A100318.P13885813368483953097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P13885813368483953097

namespace A100318

/-- `∪[A005381(n+1), A072668(n+1)]` -/
def P13885813368483953097.Spec : Prop :=
  ∀ n, (P13885813368483953097.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P7355248515489100705

`∪[A007617(n+1), A100319(n+1)]`
-/

namespace A100318.P7355248515489100705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007617 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P7355248515489100705

namespace A100318

/-- `∪[A007617(n+1), A100319(n+1)]` -/
def P7355248515489100705.Spec : Prop :=
  ∀ n, (P7355248515489100705.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P17577884239349761503

`∪[A072668(n+1), A079696(n+1)]`
-/

namespace A100318.P17577884239349761503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P17577884239349761503

namespace A100318

/-- `∪[A072668(n+1), A079696(n+1)]` -/
def P17577884239349761503.Spec : Prop :=
  ∀ n, (P17577884239349761503.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P10593863955655670059

`∪[A072668(n+1), A100319(n+1)]`
-/

namespace A100318.P10593863955655670059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P10593863955655670059

namespace A100318

/-- `∪[A072668(n+1), A100319(n+1)]` -/
def P10593863955655670059.Spec : Prop :=
  ∀ n, (P10593863955655670059.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P14224066214126800831

`∪[A072668(n+1), A136799(n+1)]`
-/

namespace A100318.P14224066214126800831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136799 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P14224066214126800831

namespace A100318

/-- `∪[A072668(n+1), A136799(n+1)]` -/
def P14224066214126800831.Spec : Prop :=
  ∀ n, (P14224066214126800831.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P5024083380351027948

`∪[A100319(n+1), A144396(n+1)]`
-/

namespace A100318.P5024083380351027948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P5024083380351027948

namespace A100318

/-- `∪[A100319(n+1), A144396(n+1)]` -/
def P5024083380351027948.Spec : Prop :=
  ∀ n, (P5024083380351027948.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P7689648192426580728

`∪[A072668(n+1), A264719(n+1)]`
-/

namespace A100318.P7689648192426580728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264719 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P7689648192426580728

namespace A100318

/-- `∪[A072668(n+1), A264719(n+1)]` -/
def P7689648192426580728.Spec : Prop :=
  ∀ n, (P7689648192426580728.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P10719725007432443368

`∪[A072668(n+1), A264721(n+1)]`
-/

namespace A100318.P10719725007432443368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264721 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P10719725007432443368

namespace A100318

/-- `∪[A072668(n+1), A264721(n+1)]` -/
def P10719725007432443368.Spec : Prop :=
  ∀ n, (P10719725007432443368.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P546154850020283388

`∪[A079696(n+1), A264720(n+1)]`
-/

namespace A100318.P546154850020283388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264720 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100318.P546154850020283388

namespace A100318

/-- `∪[A079696(n+1), A264720(n+1)]` -/
def P546154850020283388.Spec : Prop :=
  ∀ n, (P546154850020283388.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P7726658917144690573

`lt[A000010(n+3), A000203(n+1)]+2`
-/

namespace A100318.P7726658917144690573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A100318.P7726658917144690573

namespace A100318

/-- `lt[A000010(n+3), A000203(n+1)]+2` -/
def P7726658917144690573.Spec : Prop :=
  ∀ n, (P7726658917144690573.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P12769958352372297448

`lt[A020639(n+3), A000203(n+1)]+2`
-/

namespace A100318.P12769958352372297448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A100318.P12769958352372297448

namespace A100318

/-- `lt[A020639(n+3), A000203(n+1)]+2` -/
def P12769958352372297448.Spec : Prop :=
  ∀ n, (P12769958352372297448.a n : ℤ) = A100318 (n + 1)

end A100318

/-! ## A100318.P4984044540544225939

`lt[2, ∑{e}[n²-1, #]]`
-/

namespace A100318.P4984044540544225939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A100318.P4984044540544225939

namespace A100318

/-- `lt[2, ∑{e}[n²-1, #]]` -/
def P4984044540544225939.Spec : Prop :=
  ∀ n, (P4984044540544225939.a n : ℤ) = A100318 (n + 1)

end A100318

/-!
# A100319: Even numbers m such that at least one of m-1 and m+1 is composite.

The programs for A100319, the canonical program `A100319.P5803763208182587955` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100319 has offset 1).

The definition of A100319 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A167692, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A100319.P5803763208182587955

`A167692(n+2)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A100319

/-- `A167692(n+2)` -/
def P5803763208182587955.Spec : Prop :=
  ∀ n, P5803763208182587955.a n = A100319 (n + 1)

theorem P5803763208182587955.correct : P5803763208182587955.Spec := by
  intro n
  simp only [A100319, Nat.add_sub_cancel]

end A100319

/-! ## A100319.P17611180295450528654

`A256387(1+n)+3`
-/

namespace A100319.P17611180295450528654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256387 (1 + n) + 3

end

end A100319.P17611180295450528654

namespace A100319

/-- `A256387(1+n)+3` -/
def P17611180295450528654.Spec : Prop :=
  ∀ n, P17611180295450528654.a n = A100319 (n + 1)

end A100319

/-! ## A100319.P5508365151590771588

`2*lt[2, A166597(2*n)]`
-/

namespace A100319.P5508365151590771588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166597 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A100319.P5508365151590771588

namespace A100319

/-- `2*lt[2, A166597(2*n)]` -/
def P5508365151590771588.Spec : Prop :=
  ∀ n, (P5508365151590771588.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P15164450121722150944

`filter[2*(1+n), A292438(#)]`
-/

namespace A100319.P15164450121722150944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j) = 1) n)

end

end A100319.P15164450121722150944

namespace A100319

/-- `filter[2*(1+n), A292438(#)]` -/
def P15164450121722150944.Spec : Prop :=
  ∀ n, (P15164450121722150944.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P14062697484509687670

`lt[A305897(3*(n+1)), n]`
-/

namespace A100319.P14062697484509687670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305897 (3 * (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A100319.P14062697484509687670

namespace A100319

/-- `lt[A305897(3*(n+1)), n]` -/
def P14062697484509687670.Spec : Prop :=
  ∀ n, (P14062697484509687670.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P8672239138170446813

`2*comp[A049563(n+1)-1]`
-/

namespace A100319.P8672239138170446813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049563 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A100319.P8672239138170446813

namespace A100319

/-- `2*comp[A049563(n+1)-1]` -/
def P8672239138170446813.Spec : Prop :=
  ∀ n, (P8672239138170446813.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P1711391566128488193

`2*(comp[A243811(n+1)]+2)`
-/

namespace A100319.P1711391566128488193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243811 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2)

end

end A100319.P1711391566128488193

namespace A100319

/-- `2*(comp[A243811(n+1)]+2)` -/
def P1711391566128488193.Spec : Prop :=
  ∀ n, (P1711391566128488193.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P7465174092570220089

`Δ[2*∑[comp[A168497(n+1)]]]`
-/

namespace A100319.P7465174092570220089
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168497 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A100319.P7465174092570220089

namespace A100319

/-- `Δ[2*∑[comp[A168497(n+1)]]]` -/
def P7465174092570220089.Spec : Prop :=
  ∀ n, P7465174092570220089.a n = A100319 (n + 1)

end A100319

/-! ## A100319.P11842166600266416862

`2*lt[2, A356165(2*n+1)]`
-/

namespace A100319.P11842166600266416862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356165 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A100319.P11842166600266416862

namespace A100319

/-- `2*lt[2, A356165(2*n+1)]` -/
def P11842166600266416862.Spec : Prop :=
  ∀ n, (P11842166600266416862.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P1640988753594542450

`lt[3, and(n*A292438(n), -n)+2]`
-/

namespace A100319.P1640988753594542450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) * A292438 n) (-(n : ℤ)) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A100319.P1640988753594542450

namespace A100319

/-- `lt[3, and(n*A292438(n), -n)+2]` -/
def P1640988753594542450.Spec : Prop :=
  ∀ n, (P1640988753594542450.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P4636539772787604086

`ceil(sqrt(A123754(n+2)))`
-/

namespace A100319.P4636539772787604086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A123754 (n + 2) : ℝ)⌉

end

end A100319.P4636539772787604086

namespace A100319

/-- `ceil(sqrt(A123754(n+2)))` -/
def P4636539772787604086.Spec : Prop :=
  ∀ n, P4636539772787604086.a n = A100319 (n + 1)

end A100319

/-! ## A100319.P12603091586457549030

`eq[A019426(n), A292438(n)]`
-/

namespace A100319.P12603091586457549030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019426 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P12603091586457549030

namespace A100319

/-- `eq[A019426(n), A292438(n)]` -/
def P12603091586457549030.Spec : Prop :=
  ∀ n, (P12603091586457549030.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P8798552139548623268

`eq[A019427(n), A292438(n)]`
-/

namespace A100319.P8798552139548623268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P8798552139548623268

namespace A100319

/-- `eq[A019427(n), A292438(n)]` -/
def P8798552139548623268.Spec : Prop :=
  ∀ n, (P8798552139548623268.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P10259379206425966225

`eq[A019428(n), A292438(n)]`
-/

namespace A100319.P10259379206425966225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P10259379206425966225

namespace A100319

/-- `eq[A019428(n), A292438(n)]` -/
def P10259379206425966225.Spec : Prop :=
  ∀ n, (P10259379206425966225.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P16006780901601704272

`eq[A019429(n), A292438(n)]`
-/

namespace A100319.P16006780901601704272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019429 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P16006780901601704272

namespace A100319

/-- `eq[A019429(n), A292438(n)]` -/
def P16006780901601704272.Spec : Prop :=
  ∀ n, (P16006780901601704272.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P6577300953822304057

`eq[A019430(n), A292438(n)]`
-/

namespace A100319.P6577300953822304057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019430 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P6577300953822304057

namespace A100319

/-- `eq[A019430(n), A292438(n)]` -/
def P6577300953822304057.Spec : Prop :=
  ∀ n, (P6577300953822304057.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P13535039525384844107

`eq[A019431(n), A292438(n)]`
-/

namespace A100319.P13535039525384844107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019431 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P13535039525384844107

namespace A100319

/-- `eq[A019431(n), A292438(n)]` -/
def P13535039525384844107.Spec : Prop :=
  ∀ n, (P13535039525384844107.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P15446511466080086046

`eq[A019432(n), A292438(n)]`
-/

namespace A100319.P15446511466080086046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019432 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P15446511466080086046

namespace A100319

/-- `eq[A019432(n), A292438(n)]` -/
def P15446511466080086046.Spec : Prop :=
  ∀ n, (P15446511466080086046.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P7661438777428996316

`eq[A019433(n), A292438(n)]`
-/

namespace A100319.P7661438777428996316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019433 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P7661438777428996316

namespace A100319

/-- `eq[A019433(n), A292438(n)]` -/
def P7661438777428996316.Spec : Prop :=
  ∀ n, (P7661438777428996316.a n : ℤ) = A100319 (n + 1)

end A100319

/-! ## A100319.P13478501455713751663

`eq[A162203(n+1), A292438(n)]`
-/

namespace A100319.P13478501455713751663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100319.P13478501455713751663

namespace A100319

/-- `eq[A162203(n+1), A292438(n)]` -/
def P13478501455713751663.Spec : Prop :=
  ∀ n, (P13478501455713751663.a n : ℤ) = A100319 (n + 1)

end A100319

/-!
# A100320: A Catalan transform of (1 + 2*x)/(1 - 2*x).

The programs for A100320, the canonical program `A100320.P3203221508681432936` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100320 has offset 0).

The definition of A100320 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100320.P3203221508681432936

`2*(2*n-1)*a(n-1)/n` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100320

/-- `2*(2*n-1)*a(n-1)/n` -/
def P3203221508681432936.Spec : Prop :=
  ∀ n, P3203221508681432936.a n = (A100320 n : ℚ)

end A100320

/-! ## A100320.P17182894802494845446

`∑{#}[n, A039599(C(n+1, 2)+#)*A010684(#)]`
-/

namespace A100320.P17182894802494845446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A039599 (Nat.choose (n + 1) 2 + k) * A010684 k

end

end A100320.P17182894802494845446

namespace A100320

/-- `∑{#}[n, A039599(C(n+1, 2)+#)*A010684(#)]` -/
def P17182894802494845446.Spec : Prop :=
  ∀ n, P17182894802494845446.a n = A100320 n

end A100320

/-! ## A100320.P17523010203599190766

`(4-2/n)*a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A100320.P17523010203599190766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  (4 - 2 / (n : ℚ)) * a (n - 1)

end

end A100320.P17523010203599190766

namespace A100320

/-- `(4-2/n)*a(n-1)` -/
def P17523010203599190766.Spec : Prop :=
  ∀ n, P17523010203599190766.a n = (A100320 n : ℚ)

end A100320

/-! ## A100320.P11432162424558210713

`2*(2-n^(-1))*a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A100320.P11432162424558210713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * ((2 - (n : ℚ) ^ (-1 : ℤ)) * a (n - 1))

end

end A100320.P11432162424558210713

namespace A100320

/-- `2*(2-n^(-1))*a(n-1)` -/
def P11432162424558210713.Spec : Prop :=
  ∀ n, P11432162424558210713.a n = (A100320 n : ℚ)

end A100320

/-! ## A100320.P6955665675344615913

`record[a(n-1)/(floor(n/2)/n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A100320.P6955665675344615913
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100320.P6955665675344615913

namespace A100320

/-- `record[a(n-1)/(floor(n/2)/n-1)]` -/
def P6955665675344615913.Spec : Prop :=
  ∀ n, P6955665675344615913.a n = (A100320 n : ℚ)

end A100320

/-! ## A100320.P8609732108692591910

`lcm(2, A146534(n))/2`
-/

namespace A100320.P8609732108692591910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A146534 n) : ℚ) / 2

end

end A100320.P8609732108692591910

namespace A100320

/-- `lcm(2, A146534(n))/2` -/
def P8609732108692591910.Spec : Prop :=
  ∀ n, P8609732108692591910.a n = (A100320 n : ℚ)

end A100320

/-! ## A100320.P17189675203583329215

`(n+1)*A068875(n)`
-/

namespace A100320.P17189675203583329215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A068875 n

end

end A100320.P17189675203583329215

namespace A100320

/-- `(n+1)*A068875(n)` -/
def P17189675203583329215.Spec : Prop :=
  ∀ n, P17189675203583329215.a n = A100320 n

end A100320

/-! ## A100320.P10708005342313852550

`ceil(cosh(sin(n)))*A000984(n)`
-/

namespace A100320.P10708005342313852550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.sin (n : ℝ))⌉ * A000984 n

end

end A100320.P10708005342313852550

namespace A100320

/-- `ceil(cosh(sin(n)))*A000984(n)` -/
def P10708005342313852550.Spec : Prop :=
  ∀ n, P10708005342313852550.a n = A100320 n

end A100320

/-! ## A100320.P5580011366321902536

`(n+1)*A329688(3*n)`
-/

namespace A100320.P5580011366321902536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A329688 (3 * n)

end

end A100320.P5580011366321902536

namespace A100320

/-- `(n+1)*A329688(3*n)` -/
def P5580011366321902536.Spec : Prop :=
  ∀ n, P5580011366321902536.a n = A100320 n

end A100320

/-! ## A100320.P3467124822779869325

`A063886(2*n+1)-C(2, n+2)`
-/

namespace A100320.P3467124822779869325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 (2 * n + 1) - (Nat.choose 2 (n + 2) : ℤ)

end

end A100320.P3467124822779869325

namespace A100320

/-- `A063886(2*n+1)-C(2, n+2)` -/
def P3467124822779869325.Spec : Prop :=
  ∀ n, P3467124822779869325.a n = A100320 n

end A100320

/-! ## A100320.P11963979366682489748

`2*(n+1)*A000108(n)-floor(acot(n))`
-/

namespace A100320.P11963979366682489748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) * A000108 n - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A100320.P11963979366682489748

namespace A100320

/-- `2*(n+1)*A000108(n)-floor(acot(n))` -/
def P11963979366682489748.Spec : Prop :=
  ∀ n, P11963979366682489748.a n = A100320 n

end A100320

/-! ## A100320.P12055152748990404388

`4*(a(n-1)-A000108(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A100320.P12055152748990404388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * (a (n - 1) - A000108 (n - 1))

end

end A100320.P12055152748990404388

namespace A100320

/-- `4*(a(n-1)-A000108(n-1))` -/
def P12055152748990404388.Spec : Prop :=
  ∀ n, P12055152748990404388.a n = A100320 n

end A100320

/-! ## A100320.P16491229116370321982

`A047073(A130773(n))`
-/

namespace A100320.P16491229116370321982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047073 (A130773 n).toNat

end

end A100320.P16491229116370321982

namespace A100320

/-- `A047073(A130773(n))` -/
def P16491229116370321982.Spec : Prop :=
  ∀ n, P16491229116370321982.a n = A100320 n

end A100320

/-! ## A100320.P6309055884452983465

`A182027(A163300(n+1))`
-/

namespace A100320.P6309055884452983465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182027 (A163300 (n + 1)).toNat

end

end A100320.P6309055884452983465

namespace A100320

/-- `A182027(A163300(n+1))` -/
def P6309055884452983465.Spec : Prop :=
  ∀ n, P6309055884452983465.a n = A100320 n

end A100320

/-! ## A100320.P17717845533287430526

`A063886(A103517(n)-1)`
-/

namespace A100320.P17717845533287430526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 (A103517 n - 1).toNat

end

end A100320.P17717845533287430526

namespace A100320

/-- `A063886(A103517(n)-1)` -/
def P17717845533287430526.Spec : Prop :=
  ∀ n, P17717845533287430526.a n = A100320 n

end A100320

/-! ## A100320.P11297117345677289788

`A141351(n)+A010763(n)`
-/

namespace A100320.P11297117345677289788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141351 n + A010763 n

end

end A100320.P11297117345677289788

namespace A100320

/-- `A141351(n)+A010763(n)` -/
def P11297117345677289788.Spec : Prop :=
  ∀ n, P11297117345677289788.a n = A100320 n

end A100320

/-! ## A100320.P2075242013766789925

`A134760(n)+A057427(n)`
-/

namespace A100320.P2075242013766789925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134760 n + A057427 n

end

end A100320.P2075242013766789925

namespace A100320

/-- `A134760(n)+A057427(n)` -/
def P2075242013766789925.Spec : Prop :=
  ∀ n, P2075242013766789925.a n = A100320 n

end A100320

/-! ## A100320.P17417055764490953162

`A162551(n)+A068875(n)`
-/

namespace A100320.P17417055764490953162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162551 n + A068875 n

end

end A100320.P17417055764490953162

namespace A100320

/-- `A162551(n)+A068875(n)` -/
def P17417055764490953162.Spec : Prop :=
  ∀ n, P17417055764490953162.a n = A100320 n

end A100320

/-! ## A100320.P14056524798448433928

`A028329(n)-A000007(n)`
-/

namespace A100320.P14056524798448433928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028329 n - A000007 n

end

end A100320.P14056524798448433928

namespace A100320

/-- `A028329(n)-A000007(n)` -/
def P14056524798448433928.Spec : Prop :=
  ∀ n, P14056524798448433928.a n = A100320 n

end A100320

/-! ## A100320.P5525465845063347368

`A000984(n)*A040000(n)`
-/

namespace A100320.P5525465845063347368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n * A040000 n

end

end A100320.P5525465845063347368

namespace A100320

/-- `A000984(n)*A040000(n)` -/
def P5525465845063347368.Spec : Prop :=
  ∀ n, P5525465845063347368.a n = A100320 n

end A100320

/-!
# A100321: The trinomial transform (A027907) gives powers of 2, while the trinomial transform of this sequence shift one place left gives powers of 3.

The programs for A100321, the canonical program `A100321.P424676433141210105` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100321 has offset 0).

The definition of A100321 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100321.P424676433141210105

`ogf((1+3x-3x^3)/(1+2x-2x^2-3x^3+2x^4))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100321

/-- `ogf((1+3x-3x^3)/(1+2x-2x^2-3x^3+2x^4))` -/
def P424676433141210105.Spec : Prop :=
  ∀ n, P424676433141210105.a n = A100321 n

theorem P424676433141210105.correct : P424676433141210105.Spec := by
  intro n
  simp only [A100321]

end A100321

/-! ## A100321.P14654763514196518351

`A119282(n)+A084247(n)`
-/

namespace A100321.P14654763514196518351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119282 n + A084247 n

end

end A100321.P14654763514196518351

namespace A100321

/-- `A119282(n)+A084247(n)` -/
def P14654763514196518351.Spec : Prop :=
  ∀ n, P14654763514196518351.a n = A100321 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14654763514196518351.correct : P14654763514196518351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100321] [A100321.P14654763514196518351.a, A100321.P424676433141210105.a] [A084247, A084247.P3128533902584007237.a, A119282, A119282.P657726413145377931.a]

end A100321

/-! ## A100321.P9935906418803360277

`A119282(n)+∑[A123344(n)]`
-/

namespace A100321.P9935906418803360277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123344 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119282 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100321.P9935906418803360277

namespace A100321

/-- `A119282(n)+∑[A123344(n)]` -/
def P9935906418803360277.Spec : Prop :=
  ∀ n, P9935906418803360277.a n = A100321 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9935906418803360277.correct : P9935906418803360277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100321] [A100321.P9935906418803360277.f1, A100321.P9935906418803360277.a, A100321.P424676433141210105.a] [A119282, A119282.P657726413145377931.a, A123344, A123344.P4808185925048640944.a]

end A100321

/-! ## A100321.P6553511329339551339

`(A212804(n)-A001045(n))*A033999(n)`
-/

namespace A100321.P6553511329339551339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A212804 n - A001045 n) * A033999 n

end

end A100321.P6553511329339551339

namespace A100321

/-- `(A212804(n)-A001045(n))*A033999(n)` -/
def P6553511329339551339.Spec : Prop :=
  ∀ n, P6553511329339551339.a n = A100321 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6553511329339551339.correct : P6553511329339551339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100321] [A100321.P6553511329339551339.a, A100321.P424676433141210105.a] [A001045, A001045.P7867134490160464591.a, A033999, A033999.P17703899380244199787.a, A212804, A212804.P11720252403142705008.a]

end A100321

/-! ## A100321.P17202302993750873811

`A136531(A000217(n))+1-A151575(n)`
-/

namespace A100321.P17202302993750873811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136531 (A000217 n).toNat + (1 - A151575 n)

end

end A100321.P17202302993750873811

namespace A100321

/-- `A136531(A000217(n))+1-A151575(n)` -/
def P17202302993750873811.Spec : Prop :=
  ∀ n, P17202302993750873811.a n = A100321 n

end A100321

/-!
# A100324: Square array, read by antidiagonals, where rows are successive self-convolutions of the top row, which equals A003169 shifted one place right.

The programs for A100324, there is no canonical definition to state claims against.
-/

/-! ## A100324.P8156703455305892670

`A123731(A244490(n))`
-/

namespace A100324.P8156703455305892670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123731 (A244490 n).toNat

end

end A100324.P8156703455305892670

/-! ## A100324.P8223726081204383087

`A263484(n+1)+A059123(A283666(n+4))`
-/

namespace A100324.P8223726081204383087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263484 (n + 1) + A059123 (A283666 (n + 4)).toNat

end

end A100324.P8223726081204383087

/-!
# A100325: Antidiagonal sums of square array A100324, which lists the self-convolutions of SHIFT(A003169).

The programs for A100325, there is no canonical definition to state claims against.
-/

/-! ## A100325.P18351771342318273770

`∑[A264749(record[A322504(n)])]`
-/

namespace A100325.P18351771342318273770
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264749 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100325.P18351771342318273770

/-! ## A100325.P17313638792605881581

`∑[A264749(A322504(2*n))]`
-/

namespace A100325.P17313638792605881581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264749 (A322504 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100325.P17313638792605881581

/-!
# A100327: Row sums of triangle A100326, in which row n equals the inverse binomial of column n of square array A100324.

The programs for A100327, there is no canonical definition to state claims against.
-/

/-! ## A100327.P831044294801839704

`A007165(Δ[n²])`
-/

namespace A100327.P831044294801839704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007165 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100327.P831044294801839704

/-! ## A100327.P16383689061281803524

`A003168(n)*A040000(n)`
-/

namespace A100327.P16383689061281803524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003168 n * A040000 n

end

end A100327.P16383689061281803524

/-! ## A100327.P14207339814203978913

`record[A007165(A000265(n+1))]`
-/

namespace A100327.P14207339814203978913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007165 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100327.P14207339814203978913

/-! ## A100327.P17009823557365828547

`(2-A000007(n))*A003168(n)`
-/

namespace A100327.P17009823557365828547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A003168 n

end

end A100327.P17009823557365828547

/-! ## A100327.P9102981960515115540

`gcd(2, A000079(n))*A003168(n)`
-/

namespace A100327.P9102981960515115540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000079 n) : ℤ) * A003168 n

end

end A100327.P9102981960515115540

/-! ## A100327.P8171781132648713260

`A003169(n+1)-A294728(2*(n+1))`
-/

namespace A100327.P8171781132648713260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003169 (n + 1) - A294728 (2 * (n + 1))

end

end A100327.P8171781132648713260

/-! ## A100327.P1823407037453004987

`A007165(2*(n+1))-A294728(2*(n+1))`
-/

namespace A100327.P1823407037453004987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007165 (2 * (n + 1)) - A294728 (2 * (n + 1))

end

end A100327.P1823407037453004987

/-! ## A100327.P14776601475010593509

`A003168(n)*A060632(A001316(n))`
-/

namespace A100327.P14776601475010593509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003168 n * A060632 (A001316 n).toNat

end

end A100327.P14776601475010593509

/-! ## A100327.P11008326924330268877

`A003168(n)*A020639(A103517(n))`
-/

namespace A100327.P11008326924330268877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003168 n * A020639 (A103517 n).toNat

end

end A100327.P11008326924330268877

/-! ## A100327.P13484555608116157448

`A000045(p?[A047789(n)])*A003168(n)`
-/

namespace A100327.P13484555608116157448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047789 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat * A003168 n

end

end A100327.P13484555608116157448

/-! ## A100327.P17478263306804663436

`A003168(n)*A060632(A060632(n+1))`
-/

namespace A100327.P17478263306804663436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003168 n * A060632 (A060632 (n + 1)).toNat

end

end A100327.P17478263306804663436

/-! ## A100327.P15476650794304163599

`A003168(n)/A001003(n)*A006318(n)`
-/

namespace A100327.P15476650794304163599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003168 n : ℚ) / (A001003 n : ℚ) * (A006318 n : ℚ)

end

end A100327.P15476650794304163599

/-! ## A100327.P1270975522693745113

`A011782(n+1)/A011782(n)*A003168(n)`
-/

namespace A100327.P1270975522693745113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 (n + 1) : ℚ) / (A011782 n : ℚ) * (A003168 n : ℚ)

end

end A100327.P1270975522693745113

/-! ## A100327.P13954095293810833342

`A155069(n+1)/A001003(n)*A003168(n)`
-/

namespace A100327.P13954095293810833342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155069 (n + 1) : ℚ) / (A001003 n : ℚ) * (A003168 n : ℚ)

end

end A100327.P13954095293810833342

/-! ## A100327.P260630044004859990

`2*A003169(n+1)-A100328(n)`
-/

namespace A100327.P260630044004859990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003169 (n + 1) - A100328 n

end

end A100327.P260630044004859990

/-! ## A100327.P12995602980608398837

`A003168(n)+A003168(n)%A114496(n)`
-/

namespace A100327.P12995602980608398837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003168 n + Int.tmod (A003168 n) (A114496 n)

end

end A100327.P12995602980608398837

/-! ## A100327.P4521040530922040369

`A000122(n²)*A003168(n)`
-/

namespace A100327.P4521040530922040369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n ^ 2) * A003168 n

end

end A100327.P4521040530922040369

/-!
# A100328: Column 1 of triangle A100326, in which row n equals the inverse binomial of column n of square array A100324, with leading zero omitted.

The programs for A100328, there is no canonical definition to state claims against.
-/

/-! ## A100328.P16263679356243656092

`A100326(1+∑[n+1])`
-/

namespace A100328.P16263679356243656092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100326 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100328.P16263679356243656092

/-! ## A100328.P2719961371216879601

`record[A100326(A080036(n)-1)]`
-/

namespace A100328.P2719961371216879601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100326 (A080036 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100328.P2719961371216879601

/-! ## A100328.P18308944444381593663

`record[A100326(n*A326822(n))]`
-/

namespace A100328.P18308944444381593663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100326 ((n : ℤ) * A326822 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100328.P18308944444381593663

/-! ## A100328.P7990058723777578709

`record[A100326(n)/A114489(n)]`
-/

namespace A100328.P7990058723777578709
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100326 n : ℚ) / (A114489 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100328.P7990058723777578709

/-! ## A100328.P2455513970407629829

`record[and(A100326(n), A108299(n))]`
-/

namespace A100328.P2455513970407629829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A100326 n) (A108299 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100328.P2455513970407629829

/-! ## A100328.P1888046808050751994

`record[A100326(A053616(n+1)+n)]`
-/

namespace A100328.P1888046808050751994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100326 (A053616 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100328.P1888046808050751994

/-! ## A100328.P1375139919706199048

`record[A100326(A326822(n+1)+n)]`
-/

namespace A100328.P1375139919706199048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100326 (A326822 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100328.P1375139919706199048

/-! ## A100328.P5235734979632883544

`2*A003169(n+1)-A100327(n)`
-/

namespace A100328.P5235734979632883544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003169 (n + 1) - A100327 n

end

end A100328.P5235734979632883544

/-! ## A100328.P4234586629647060574

`∑{#}[n, A100327(#)*A100327(n-#)]`
-/

namespace A100328.P4234586629647060574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A100327 k * A100327 (n - k)

end

end A100328.P4234586629647060574

/-! ## A100328.P13383368205778280236

`A294728(2*(n+1))+A003169(n+1)`
-/

namespace A100328.P13383368205778280236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294728 (2 * (n + 1)) + A003169 (n + 1)

end

end A100328.P13383368205778280236

/-! ## A100328.P15144266143453847334

`A294728(2*(n+1))+A007165(2*(n+1))`
-/

namespace A100328.P15144266143453847334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294728 (2 * (n + 1)) + A007165 (2 * (n + 1))

end

end A100328.P15144266143453847334

/-! ## A100328.P404230154449320654

`2*A007165(2*(n+1))-A007165(2*n+1)`
-/

namespace A100328.P404230154449320654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007165 (2 * (n + 1)) - A007165 (2 * n + 1)

end

end A100328.P404230154449320654

/-! ## A100328.P5957628745671178710

`record[A100326(A066182(A080036(n)))]`
-/

namespace A100328.P5957628745671178710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100326 (A066182 (A080036 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100328.P5957628745671178710

/-!
# A100329: a(n) = -a(n-1) -a(n-2) -a(n-3) +a(n-4), a(0)=0, a(1)=1, a(2)=-1, a(3)=0.

The programs for A100329, the canonical program `A100329.P8080635101747500147` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100329 has offset 0).

The definition of A100329 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-a(n-1)-a(n-2)-a(n-3)+a(n-4)` (program `A100329.P8080635101747500147`, by `A100329.P8080635101747500147.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100329.P4568073137753946783

`ogf(x/(1+x+x^2+x^3-x^4))`
-/

namespace A100329.P4568073137753946783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, 1, 1, 1, -1] n

end

end A100329.P4568073137753946783

namespace A100329

/-- `ogf(x/(1+x+x^2+x^3-x^4))` -/
def P4568073137753946783.Spec : Prop :=
  ∀ n, P4568073137753946783.a n = A100329 n

/-- Found by the tactic `generating_function`. -/
theorem P4568073137753946783.correct : P4568073137753946783.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100329, Nat.add_sub_cancel, A100329.P4568073137753946783.a, A100329.P8080635101747500147.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100329

/-! ## A100329.P8080635101747500147

`-a(n-1)-a(n-2)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=-1, a(3)=0`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100329

/-- `-a(n-1)-a(n-2)-a(n-3)+a(n-4)` -/
def P8080635101747500147.Spec : Prop :=
  ∀ n, P8080635101747500147.a n = A100329 n

theorem P8080635101747500147.correct : P8080635101747500147.Spec := by
  intro n
  simp only [A100329]

end A100329

/-! ## A100329.P16343725380057902544

`2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=-1, a(3)=0, a(4)=0`
-/

namespace A100329.P16343725380057902544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -1, 0, 0] fun n a =>
  2 * a (n - 4) - a (n - 5)

end

end A100329.P16343725380057902544

namespace A100329

/-- `2*a(n-4)-a(n-5)` -/
def P16343725380057902544.Spec : Prop :=
  ∀ n, P16343725380057902544.a n = A100329 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16343725380057902544.correct : P16343725380057902544.Spec := by
  sequence_tactic Tactics.keepers_merged [A100329] [A100329.P16343725380057902544.a, A100329.P8080635101747500147.a] []

end A100329

/-! ## A100329.P5430284975780306182

`a(n-4)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=-1, a(3)=0, a(4)=0`
-/

namespace A100329.P5430284975780306182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -1, 0, 0] fun n a =>
  a (n - 4) + (a (n - 4) - a (n - 5))

end

end A100329.P5430284975780306182

namespace A100329

/-- `a(n-4)+a(n-4)-a(n-5)` -/
def P5430284975780306182.Spec : Prop :=
  ∀ n, P5430284975780306182.a n = A100329 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5430284975780306182.correct : P5430284975780306182.Spec := by
  sequence_tactic Tactics.keepers_merged [A100329] [A100329.P5430284975780306182.a, A100329.P8080635101747500147.a] []

end A100329

/-!
# A100330: Positive integers k such that k^6 + k^5 + k^4 + k^3 + k^2 + k + 1 is prime.

The programs for A100330, there is no canonical definition to state claims against.
-/

/-! ## A100330.P6174460707439720776

`floor(root(A088550(n+1), 6))`
-/

namespace A100330.P6174460707439720776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A088550 (n + 1) : ℝ) ^ (1 / (6 : ℝ))⌋

end

end A100330.P6174460707439720776

/-! ## A100330.P1225773419242599018

`∪[A163268(n+1), A288939(n+1)]`
-/

namespace A100330.P1225773419242599018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163268 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288939 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100330.P1225773419242599018

/-! ## A100330.P11364553637308846474

`record[floor(root(A256146(n+1), 6))]`
-/

namespace A100330.P11364553637308846474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A256146 (n + 1) : ℝ) ^ (1 / (6 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100330.P11364553637308846474

/-!
# A100334: An inverse Catalan transform of Fibonacci(2n).

The programs for A100334, the canonical program `A100334.P13778999279246642015` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100334 has offset 0).

The definition of A100334 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100334.P12959278986977336911

`ogf((x-x^2)/(1-3x+4x^2-2x^3+x^4))`
-/

namespace A100334.P12959278986977336911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -3, 4, -2, 1] n

end

end A100334.P12959278986977336911

namespace A100334

/-- `ogf((x-x^2)/(1-3x+4x^2-2x^3+x^4))` -/
def P12959278986977336911.Spec : Prop :=
  ∀ n, P12959278986977336911.a n = A100334 n

/-- Found by the tactic `generating_function`. -/
theorem P12959278986977336911.correct : P12959278986977336911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100334, Nat.add_sub_cancel, A100334.P12959278986977336911.a, A100334.P13778999279246642015.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100334

/-! ## A100334.P13778999279246642015

`3*a(n-1)-4*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100334

/-- `3*a(n-1)-4*a(n-2)+2*a(n-3)-a(n-4)` -/
def P13778999279246642015.Spec : Prop :=
  ∀ n, P13778999279246642015.a n = A100334 n

theorem P13778999279246642015.correct : P13778999279246642015.Spec := by
  intro n
  simp only [A100334]

end A100334

/-! ## A100334.P849116004771134808

`∑{#}[n, A109466(C(n+1, 2)+#)*A001906(#)]`
-/

namespace A100334.P849116004771134808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A109466 (Nat.choose (n + 1) 2 + k) * A001906 k

end

end A100334.P849116004771134808

namespace A100334

/-- `∑{#}[n, A109466(C(n+1, 2)+#)*A001906(#)]` -/
def P849116004771134808.Spec : Prop :=
  ∀ n, P849116004771134808.a n = A100334 n

end A100334

/-! ## A100334.P11457851530624497367

`∑[A103311(n)]`
-/

namespace A100334.P11457851530624497367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103311 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100334.P11457851530624497367

namespace A100334

/-- `∑[A103311(n)]` -/
def P11457851530624497367.Spec : Prop :=
  ∀ n, P11457851530624497367.a n = A100334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11457851530624497367.correct : P11457851530624497367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100334] [A100334.P11457851530624497367.f1, A100334.P11457851530624497367.a, A100334.P13778999279246642015.a] [A103311, A103311.P18129888847641695497.a]

end A100334

/-! ## A100334.P13907000865244918140

`Δ[A138112(n+1)]`
-/

namespace A100334.P13907000865244918140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100334.P13907000865244918140

namespace A100334

/-- `Δ[A138112(n+1)]` -/
def P13907000865244918140.Spec : Prop :=
  ∀ n, P13907000865244918140.a n = A100334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13907000865244918140.correct : P13907000865244918140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100334] [A100334.P13907000865244918140.f1, A100334.P13907000865244918140.a, A100334.P13778999279246642015.a] [A138112, A138112.P15272391956144641811.a]

end A100334

/-! ## A100334.P11415752347265589651

`A138112(n+2)-A138112(n+1)`
-/

namespace A100334.P11415752347265589651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138112 (n + 2) - A138112 (n + 1)

end

end A100334.P11415752347265589651

namespace A100334

/-- `A138112(n+2)-A138112(n+1)` -/
def P11415752347265589651.Spec : Prop :=
  ∀ n, P11415752347265589651.a n = A100334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11415752347265589651.correct : P11415752347265589651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100334] [A100334.P11415752347265589651.a, A100334.P13778999279246642015.a] [A138112, A138112.P15272391956144641811.a]

end A100334

/-! ## A100334.P11738344438626498168

`A138112(n+3)-A138003(n)`
-/

namespace A100334.P11738344438626498168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138112 (n + 3) - A138003 n

end

end A100334.P11738344438626498168

namespace A100334

/-- `A138112(n+3)-A138003(n)` -/
def P11738344438626498168.Spec : Prop :=
  ∀ n, P11738344438626498168.a n = A100334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11738344438626498168.correct : P11738344438626498168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100334] [A100334.P11738344438626498168.a, A100334.P13778999279246642015.a] [A138003, A138003.P6651456488233002306.a, A138112, A138112.P15272391956144641811.a]

end A100334

/-! ## A100334.P6087832755920155044

`A138003(n)-A105371(n)-A138112(n)`
-/

namespace A100334.P6087832755920155044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138003 n - A105371 n - A138112 n

end

end A100334.P6087832755920155044

namespace A100334

/-- `A138003(n)-A105371(n)-A138112(n)` -/
def P6087832755920155044.Spec : Prop :=
  ∀ n, P6087832755920155044.a n = A100334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6087832755920155044.correct : P6087832755920155044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100334] [A100334.P6087832755920155044.a, A100334.P13778999279246642015.a] [A105371, A105371.P15252701725184640144.a, A138003, A138003.P6651456488233002306.a, A138112, A138112.P15272391956144641811.a]

end A100334

/-! ## A100334.P9915137200016625917

`A105371(n+1)-A103311(n+2)`
-/

namespace A100334.P9915137200016625917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105371 (n + 1) - A103311 (n + 2)

end

end A100334.P9915137200016625917

namespace A100334

/-- `A105371(n+1)-A103311(n+2)` -/
def P9915137200016625917.Spec : Prop :=
  ∀ n, P9915137200016625917.a n = A100334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9915137200016625917.correct : P9915137200016625917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100334] [A100334.P9915137200016625917.a, A100334.P13778999279246642015.a] [A103311, A103311.P18129888847641695497.a, A105371, A105371.P15252701725184640144.a]

end A100334

/-! ## A100334.P4798152973624883522

`Δ[Δ[n-A105371(n)]]`
-/

namespace A100334.P4798152973624883522
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A105371 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100334.P4798152973624883522

namespace A100334

/-- `Δ[Δ[n-A105371(n)]]` -/
def P4798152973624883522.Spec : Prop :=
  ∀ n, P4798152973624883522.a n = A100334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4798152973624883522.correct : P4798152973624883522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100334] [A100334.P4798152973624883522.f2, A100334.P4798152973624883522.f1, A100334.P4798152973624883522.a, A100334.P13778999279246642015.a] [A105371, A105371.P15252701725184640144.a]

end A100334

/-! ## A100334.P1861726184893360234

`A133476(n)-A139748(n)`
-/

namespace A100334.P1861726184893360234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133476 n - A139748 n

end

end A100334.P1861726184893360234

namespace A100334

/-- `A133476(n)-A139748(n)` -/
def P1861726184893360234.Spec : Prop :=
  ∀ n, P1861726184893360234.a n = A100334 n

end A100334

/-! ## A100334.P654035888440078116

`∑[A133476(n)-A139714(n)]`
-/

namespace A100334.P654035888440078116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133476 n - A139714 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100334.P654035888440078116

namespace A100334

/-- `∑[A133476(n)-A139714(n)]` -/
def P654035888440078116.Spec : Prop :=
  ∀ n, P654035888440078116.a n = A100334 n

end A100334

/-! ## A100334.P3708577350028606528

`A138003(n)+A139761(n)-A139398(n)`
-/

namespace A100334.P3708577350028606528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138003 n + (A139761 n - A139398 n)

end

end A100334.P3708577350028606528

namespace A100334

/-- `A138003(n)+A139761(n)-A139398(n)` -/
def P3708577350028606528.Spec : Prop :=
  ∀ n, P3708577350028606528.a n = A100334 n

end A100334

/-! ## A100334.P6304729394956406123

`A133476(n)-Δ[A139761(n)]`
-/

namespace A100334.P6304729394956406123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139761 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133476 n - (f1 (n + 1) - f1 n)

end

end A100334.P6304729394956406123

namespace A100334

/-- `A133476(n)-Δ[A139761(n)]` -/
def P6304729394956406123.Spec : Prop :=
  ∀ n, P6304729394956406123.a n = A100334 n

end A100334

/-! ## A100334.P1321775496776377265

`Δ[A139714(n)]-A139748(n)`
-/

namespace A100334.P1321775496776377265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139714 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A139748 n

end

end A100334.P1321775496776377265

namespace A100334

/-- `Δ[A139714(n)]-A139748(n)` -/
def P1321775496776377265.Spec : Prop :=
  ∀ n, P1321775496776377265.a n = A100334 n

end A100334

/-! ## A100334.P1774491680332347247

`Δ[A139714(n)-A139761(n)]`
-/

namespace A100334.P1774491680332347247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139714 n - A139761 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100334.P1774491680332347247

namespace A100334

/-- `Δ[A139714(n)-A139761(n)]` -/
def P1774491680332347247.Spec : Prop :=
  ∀ n, P1774491680332347247.a n = A100334 n

end A100334

/-! ## A100334.P3217097259647999611

`A139714(n+1)-∑[A139714(n)]`
-/

namespace A100334.P3217097259647999611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139714 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139714 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100334.P3217097259647999611

namespace A100334

/-- `A139714(n+1)-∑[A139714(n)]` -/
def P3217097259647999611.Spec : Prop :=
  ∀ n, P3217097259647999611.a n = A100334 n

end A100334

/-! ## A100334.P11169345332549765834

`A139714(n+1)-A139748(n+1)`
-/

namespace A100334.P11169345332549765834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139714 (n + 1) - A139748 (n + 1)

end

end A100334.P11169345332549765834

namespace A100334

/-- `A139714(n+1)-A139748(n+1)` -/
def P11169345332549765834.Spec : Prop :=
  ∀ n, P11169345332549765834.a n = A100334 n

end A100334

/-! ## A100334.P10764555401097411965

`A103311(n)+Δ[A139748(n)]-A139748(n)`
-/

namespace A100334.P10764555401097411965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139748 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103311 n + (f1 (n + 1) - f1 n - A139748 n)

end

end A100334.P10764555401097411965

namespace A100334

/-- `A103311(n)+Δ[A139748(n)]-A139748(n)` -/
def P10764555401097411965.Spec : Prop :=
  ∀ n, P10764555401097411965.a n = A100334 n

end A100334

/-! ## A100334.P15996012938523794202

`A133476(n)+A139761(n)-A139761(n+1)`
-/

namespace A100334.P15996012938523794202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133476 n + (A139761 n - A139761 (n + 1))

end

end A100334.P15996012938523794202

namespace A100334

/-- `A133476(n)+A139761(n)-A139761(n+1)` -/
def P15996012938523794202.Spec : Prop :=
  ∀ n, P15996012938523794202.a n = A100334 n

end A100334

/-!
# A100335: An inverse Catalan transform of J(2n).

The programs for A100335, the canonical program `A100335.P4873476801702266139` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100335 has offset 0).

The definition of A100335 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100335.P9864656992822028718

`ogf((x-x^2)/(1-5x+9x^2-8x^3+4x^4))`
-/

namespace A100335.P9864656992822028718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -5, 9, -8, 4] n

end

end A100335.P9864656992822028718

namespace A100335

/-- `ogf((x-x^2)/(1-5x+9x^2-8x^3+4x^4))` -/
def P9864656992822028718.Spec : Prop :=
  ∀ n, P9864656992822028718.a n = A100335 n

/-- Found by the tactic `generating_function`. -/
theorem P9864656992822028718.correct : P9864656992822028718.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100335, Nat.add_sub_cancel, A100335.P9864656992822028718.a, A100335.P4873476801702266139.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100335

/-! ## A100335.P4873476801702266139

`5*a(n-1)-9*a(n-2)+8*a(n-3)-4*a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=11`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100335

/-- `5*a(n-1)-9*a(n-2)+8*a(n-3)-4*a(n-4)` -/
def P4873476801702266139.Spec : Prop :=
  ∀ n, P4873476801702266139.a n = A100335 n

theorem P4873476801702266139.correct : P4873476801702266139.Spec := by
  intro n
  simp only [A100335]

end A100335

/-! ## A100335.P261766355249192457

`1/3*((n+1)*2^n-A010892(n))`
-/

namespace A100335.P261766355249192457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * (((n + 1) * 2 ^ n : ℤ) - A010892 n : ℚ)

end

end A100335.P261766355249192457

namespace A100335

/-- `1/3*((n+1)*2^n-A010892(n))` -/
def P261766355249192457.Spec : Prop :=
  ∀ n, P261766355249192457.a n = (A100335 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P261766355249192457.correct : P261766355249192457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P261766355249192457.a, A100335.P4873476801702266139.a] [A010892, A010892.P4802983290749115514.a]

end A100335

/-! ## A100335.P288842887079783964

`∑{#}[floor(n/2), C(n-#, #)*(-1)^#*(4^(n-#)-1)/3]`
-/

namespace A100335.P288842887079783964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * (-1) ^ k : ℚ) * ((4 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) - 1) / 3

end

end A100335.P288842887079783964

namespace A100335

/-- `∑{#}[floor(n/2), C(n-#, #)*(-1)^#*(4^(n-#)-1)/3]` -/
def P288842887079783964.Spec : Prop :=
  ∀ n, P288842887079783964.a n = (A100335 n : ℚ)

end A100335

/-! ## A100335.P4525254786833279367

`∑{#}[n, A109466(C(n+1, 2)+#)*A002450(#)]`
-/

namespace A100335.P4525254786833279367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A109466 (Nat.choose (n + 1) 2 + k) * A002450 k

end

end A100335.P4525254786833279367

namespace A100335

/-- `∑{#}[n, A109466(C(n+1, 2)+#)*A002450(#)]` -/
def P4525254786833279367.Spec : Prop :=
  ∀ n, P4525254786833279367.a n = A100335 n

end A100335

/-! ## A100335.P6139962386004777002

`round((n+1)*2^n/3)`
-/

namespace A100335.P6139962386004777002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) * ((2 ^ n : ℚ) / 3))

end

end A100335.P6139962386004777002

namespace A100335

/-- `round((n+1)*2^n/3)` -/
def P6139962386004777002.Spec : Prop :=
  ∀ n, P6139962386004777002.a n = A100335 n

end A100335

/-! ## A100335.P789244548116858639

`A131708(n)+2*a(n-1)` with `a(0)=0`
-/

namespace A100335.P789244548116858639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A131708 n + 2 * a (n - 1)

end

end A100335.P789244548116858639

namespace A100335

/-- `A131708(n)+2*a(n-1)` -/
def P789244548116858639.Spec : Prop :=
  ∀ n, P789244548116858639.a n = A100335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P789244548116858639.correct : P789244548116858639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P789244548116858639.a, A100335.P4873476801702266139.a] [A131708, A131708.P14691691622728672737.a]

end A100335

/-! ## A100335.P2244049020012144196

`A127985(n)-A153234(n)`
-/

namespace A100335.P2244049020012144196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127985 n - A153234 n

end

end A100335.P2244049020012144196

namespace A100335

/-- `A127985(n)-A153234(n)` -/
def P2244049020012144196.Spec : Prop :=
  ∀ n, P2244049020012144196.a n = A100335 n

end A100335

/-! ## A100335.P15796235826212788723

`A113405(n+1)+A045883(n)`
-/

namespace A100335.P15796235826212788723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113405 (n + 1) + A045883 n

end

end A100335.P15796235826212788723

namespace A100335

/-- `A113405(n+1)+A045883(n)` -/
def P15796235826212788723.Spec : Prop :=
  ∀ n, P15796235826212788723.a n = A100335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15796235826212788723.correct : P15796235826212788723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P15796235826212788723.a, A100335.P4873476801702266139.a] [A045883, A045883.P18250751842134863464.a, A113405, A113405.P8021731065096771962.a]

end A100335

/-! ## A100335.P4307516871526951012

`A093041(n+1)-A130781(n)`
-/

namespace A100335.P4307516871526951012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093041 (n + 1) - A130781 n

end

end A100335.P4307516871526951012

namespace A100335

/-- `A093041(n+1)-A130781(n)` -/
def P4307516871526951012.Spec : Prop :=
  ∀ n, P4307516871526951012.a n = A100335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4307516871526951012.correct : P4307516871526951012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P4307516871526951012.a, A100335.P4873476801702266139.a] [A093041, A093041.P11035215994302007908.a, A130781, A130781.P10015965005139993821.a]

end A100335

/-! ## A100335.P3763064183530844778

`A137221(n+1)+A024495(n+1)`
-/

namespace A100335.P3763064183530844778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137221 (n + 1) + A024495 (n + 1)

end

end A100335.P3763064183530844778

namespace A100335

/-- `A137221(n+1)+A024495(n+1)` -/
def P3763064183530844778.Spec : Prop :=
  ∀ n, P3763064183530844778.a n = A100335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3763064183530844778.correct : P3763064183530844778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P3763064183530844778.a, A100335.P4873476801702266139.a] [A024495, A024495.P585404265063944700.a, A137221, A137221.P907163541740090224.a]

end A100335

/-! ## A100335.P9978784885952972227

`A137221(n+1)+Δ[A024493(n+1)]`
-/

namespace A100335.P9978784885952972227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137221 (n + 1) + (f1 (n + 1) - f1 n)

end

end A100335.P9978784885952972227

namespace A100335

/-- `A137221(n+1)+Δ[A024493(n+1)]` -/
def P9978784885952972227.Spec : Prop :=
  ∀ n, P9978784885952972227.a n = A100335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9978784885952972227.correct : P9978784885952972227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P9978784885952972227.f1, A100335.P9978784885952972227.a, A100335.P4873476801702266139.a] [A024493, A024493.P11628047555256374901.a, A137221, A137221.P907163541740090224.a]

end A100335

/-! ## A100335.P16782952732257478322

`A131708(n+1)+A137221(n+1)-A010892(n)`
-/

namespace A100335.P16782952732257478322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131708 (n + 1) + (A137221 (n + 1) - A010892 n)

end

end A100335.P16782952732257478322

namespace A100335

/-- `A131708(n+1)+A137221(n+1)-A010892(n)` -/
def P16782952732257478322.Spec : Prop :=
  ∀ n, P16782952732257478322.a n = A100335 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16782952732257478322.correct : P16782952732257478322.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100335] [A100335.P16782952732257478322.a, A100335.P4873476801702266139.a] [A010892, A010892.P4802983290749115514.a, A131708, A131708.P14691691622728672737.a, A137221, A137221.P907163541740090224.a]

end A100335

/-! ## A100335.P14805499639843272140

`Δ[A137221(n+1)]`
-/

namespace A100335.P14805499639843272140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100335.P14805499639843272140

namespace A100335

/-- `Δ[A137221(n+1)]` -/
def P14805499639843272140.Spec : Prop :=
  ∀ n, P14805499639843272140.a n = A100335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14805499639843272140.correct : P14805499639843272140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P14805499639843272140.f1, A100335.P14805499639843272140.a, A100335.P4873476801702266139.a] [A137221, A137221.P907163541740090224.a]

end A100335

/-! ## A100335.P8326148392311536397

`A001787(n)-A137221(n)`
-/

namespace A100335.P8326148392311536397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n - A137221 n

end

end A100335.P8326148392311536397

namespace A100335

/-- `A001787(n)-A137221(n)` -/
def P8326148392311536397.Spec : Prop :=
  ∀ n, P8326148392311536397.a n = A100335 n

end A100335

/-! ## A100335.P7456327408888626659

`A139756(n+1)-A137221(n)`
-/

namespace A100335.P7456327408888626659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139756 (n + 1) - A137221 n

end

end A100335.P7456327408888626659

namespace A100335

/-- `A139756(n+1)-A137221(n)` -/
def P7456327408888626659.Spec : Prop :=
  ∀ n, P7456327408888626659.a n = A100335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7456327408888626659.correct : P7456327408888626659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P7456327408888626659.a, A100335.P4873476801702266139.a] [A137221, A137221.P907163541740090224.a, A139756, A139756.P3003362342514748727.a]

end A100335

/-! ## A100335.P10376668953754962074

`A137221(n+2)-A137221(n+1)`
-/

namespace A100335.P10376668953754962074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137221 (n + 2) - A137221 (n + 1)

end

end A100335.P10376668953754962074

namespace A100335

/-- `A137221(n+2)-A137221(n+1)` -/
def P10376668953754962074.Spec : Prop :=
  ∀ n, P10376668953754962074.a n = A100335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10376668953754962074.correct : P10376668953754962074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100335] [A100335.P10376668953754962074.a, A100335.P4873476801702266139.a] [A137221, A137221.P907163541740090224.a]

end A100335

/-! ## A100335.P10522216163038674863

`ceil(A087323(n)/3)`
-/

namespace A100335.P10522216163038674863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A087323 n : ℚ) / 3⌉

end

end A100335.P10522216163038674863

namespace A100335

/-- `ceil(A087323(n)/3)` -/
def P10522216163038674863.Spec : Prop :=
  ∀ n, P10522216163038674863.a n = A100335 n

end A100335

/-! ## A100335.P12474117183856901233

`floor(A005183(n+1)/3)`
-/

namespace A100335.P12474117183856901233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005183 (n + 1) : ℚ) / 3⌋

end

end A100335.P12474117183856901233

namespace A100335

/-- `floor(A005183(n+1)/3)` -/
def P12474117183856901233.Spec : Prop :=
  ∀ n, P12474117183856901233.a n = A100335 n

end A100335

/-!
# A100336: Arshon's sequence with a different start: start from 2 and replace the letters in odd positions using 1 -> 123, 2 -> 231, 3 -> 312 and the letters in even positions using 1 -> 321, 2-> 132, 3 -> 213.

The programs for A100336, the canonical program `A100336.P854489641558138116` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100336 has offset 1).

The definition of A100336 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100336.P14518593805847790061

`ceil(abs(tan(A099054(n))))`
-/

namespace A100336.P14518593805847790061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|Real.tan (A099054 n : ℝ)|⌉

end

end A100336.P14518593805847790061

namespace A100336

/-- `ceil(abs(tan(A099054(n))))` -/
def P14518593805847790061.Spec : Prop :=
  ∀ n, P14518593805847790061.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P7301758474430969123

`A099054(1+3*n)`
-/

namespace A100336.P7301758474430969123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099054 (1 + 3 * n)

end

end A100336.P7301758474430969123

namespace A100336

/-- `A099054(1+3*n)` -/
def P7301758474430969123.Spec : Prop :=
  ∀ n, P7301758474430969123.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P1810605777954458578

`a(A219762(n+1))` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A100336.P1810605777954458578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  a (A219762 (n + 1)).toNat

end

end A100336.P1810605777954458578

namespace A100336

/-- `a(A219762(n+1))` -/
def P1810605777954458578.Spec : Prop :=
  ∀ n, (P1810605777954458578.a n : ℤ) = A100336 (n + 1)

end A100336

/-! ## A100336.P10862258395266843738

`A219762(3*n+2)+1`
-/

namespace A100336.P10862258395266843738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219762 (3 * n + 2) + 1

end

end A100336.P10862258395266843738

namespace A100336

/-- `A219762(3*n+2)+1` -/
def P10862258395266843738.Spec : Prop :=
  ∀ n, P10862258395266843738.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P7901786444183100554

`ceil(abs(tan(A100337(n+1)+1)))`
-/

namespace A100336.P7901786444183100554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|Real.tan (A100337 (n + 1) + 1 : ℝ)|⌉

end

end A100336.P7901786444183100554

namespace A100336

/-- `ceil(abs(tan(A100337(n+1)+1)))` -/
def P7901786444183100554.Spec : Prop :=
  ∀ n, P7901786444183100554.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P854489641558138116

`A090193(A128173(n))+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100336

/-- `A090193(A128173(n))+1` -/
def P854489641558138116.Spec : Prop :=
  ∀ n, P854489641558138116.a n = A100336 (n + 1)

theorem P854489641558138116.correct : P854489641558138116.Spec := by
  intro n
  simp only [A100336, Nat.add_sub_cancel]

end A100336

/-! ## A100336.P8669603821716346886

`A100337(a(A099054(n)))` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A100336.P8669603821716346886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  A100337 (a (A099054 n).toNat).toNat

end

end A100336.P8669603821716346886

namespace A100336

/-- `A100337(a(A099054(n)))` -/
def P8669603821716346886.Spec : Prop :=
  ∀ n, P8669603821716346886.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P6411445713951611256

`xor(A099054(n), A100337(n+1))`
-/

namespace A100336.P6411445713951611256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A099054 n) (A100337 (n + 1))

end

end A100336.P6411445713951611256

namespace A100336

/-- `xor(A099054(n), A100337(n+1))` -/
def P6411445713951611256.Spec : Prop :=
  ∀ n, P6411445713951611256.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P14796164335565345333

`A001511(a(A099054(n))+3)` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A100336.P14796164335565345333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  A001511 (a (A099054 n).toNat + 3).toNat

end

end A100336.P14796164335565345333

namespace A100336

/-- `A001511(a(A099054(n))+3)` -/
def P14796164335565345333.Spec : Prop :=
  ∀ n, P14796164335565345333.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P16233360458776424086

`A001222(a(A099054(n))+11)` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A100336.P16233360458776424086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  A001222 (a (A099054 n).toNat + 11).toNat

end

end A100336.P16233360458776424086

namespace A100336

/-- `A001222(a(A099054(n))+11)` -/
def P16233360458776424086.Spec : Prop :=
  ∀ n, P16233360458776424086.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P6804060413957877448

`A008917(a(A099054(n)))%4` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A100336.P6804060413957877448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  Int.tmod (A008917 (a (A099054 n).toNat).toNat) 4

end

end A100336.P6804060413957877448

namespace A100336

/-- `A008917(a(A099054(n)))%4` -/
def P6804060413957877448.Spec : Prop :=
  ∀ n, P6804060413957877448.a n = A100336 (n + 1)

end A100336

/-! ## A100336.P673039383869613954

`a(a(A099054(n))%A000267(n))` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A100336.P673039383869613954
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  a (Int.tmod (a (A099054 n).toNat : ℤ) (A000267 n)).toNat

end

end A100336.P673039383869613954

namespace A100336

/-- `a(a(A099054(n))%A000267(n))` -/
def P673039383869613954.Spec : Prop :=
  ∀ n, (P673039383869613954.a n : ℤ) = A100336 (n + 1)

end A100336

/-!
# A100337: Arshon's sequence with a different start: start from 3 and replace the letters in odd positions using 1 -> 123, 2 -> 231, 3 -> 312 and the letters in even positions using 1 -> 321, 2-> 132, 3 -> 213.

The programs for A100337, the canonical program `A100337.P11188072152999393634` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100337 has offset 1).

The definition of A100337 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100337.P5967564365976335223

`A099054(9*n+2)`
-/

namespace A100337.P5967564365976335223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099054 (9 * n + 2)

end

end A100337.P5967564365976335223

namespace A100337

/-- `A099054(9*n+2)` -/
def P5967564365976335223.Spec : Prop :=
  ∀ n, P5967564365976335223.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P3432537740947785004

`dr(gcd(12, A219762(n+1)))`
-/

namespace A100337.P3432537740947785004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.gcd 12 (A219762 (n + 1)) : ℤ)

end

end A100337.P3432537740947785004

namespace A100337

/-- `dr(gcd(12, A219762(n+1)))` -/
def P3432537740947785004.Spec : Prop :=
  ∀ n, (P3432537740947785004.a n : ℤ) = A100337 (n + 1)

end A100337

/-! ## A100337.P552470750756204332

`ceil(abs(tan(A099054(n)+1)))`
-/

namespace A100337.P552470750756204332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|Real.tan (A099054 n + 1 : ℝ)|⌉

end

end A100337.P552470750756204332

namespace A100337

/-- `ceil(abs(tan(A099054(n)+1)))` -/
def P552470750756204332.Spec : Prop :=
  ∀ n, P552470750756204332.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P8073125898020199497

`ceil(abs(tan(A100336(n+1))))`
-/

namespace A100337.P8073125898020199497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|Real.tan (A100336 (n + 1) : ℝ)|⌉

end

end A100337.P8073125898020199497

namespace A100337

/-- `ceil(abs(tan(A100336(n+1))))` -/
def P8073125898020199497.Spec : Prop :=
  ∀ n, P8073125898020199497.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P12614271934049188728

`A219762(9*n+3)+1`
-/

namespace A100337.P12614271934049188728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219762 (9 * n + 3) + 1

end

end A100337.P12614271934049188728

namespace A100337

/-- `A219762(9*n+3)+1` -/
def P12614271934049188728.Spec : Prop :=
  ∀ n, P12614271934049188728.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P12427701879689885238

`xor(A099054(n), A100336(n+1))`
-/

namespace A100337.P12427701879689885238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A099054 n) (A100336 (n + 1))

end

end A100337.P12427701879689885238

namespace A100337

/-- `xor(A099054(n), A100336(n+1))` -/
def P12427701879689885238.Spec : Prop :=
  ∀ n, P12427701879689885238.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P11188072152999393634

`A100336(xor(n, xor(n, A100336(n+1))))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A100337

/-- `A100336(xor(n, xor(n, A100336(n+1))))` -/
def P11188072152999393634.Spec : Prop :=
  ∀ n, P11188072152999393634.a n = A100337 (n + 1)

theorem P11188072152999393634.correct : P11188072152999393634.Spec := by
  intro n
  simp only [A100337, Nat.add_sub_cancel]

end A100337

/-! ## A100337.P18201250814045297407

`A079399(∑[A241418(n)]-A241418(n))`
-/

namespace A100337.P18201250814045297407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241418 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079399 (∑ j ∈ Finset.range (n + 1), f1 j - A241418 n).toNat

end

end A100337.P18201250814045297407

namespace A100337

/-- `A079399(∑[A241418(n)]-A241418(n))` -/
def P18201250814045297407.Spec : Prop :=
  ∀ n, P18201250814045297407.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P13830459403909121065

`A010124(A099054(n)+A099048(n+1))`
-/

namespace A100337.P13830459403909121065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010124 (A099054 n + A099048 (n + 1)).toNat

end

end A100337.P13830459403909121065

namespace A100337

/-- `A010124(A099054(n)+A099048(n+1))` -/
def P13830459403909121065.Spec : Prop :=
  ∀ n, P13830459403909121065.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P6393378065427616021

`A000032(2-(∑[A241418(n)]-A241418(n)))`
-/

namespace A100337.P6393378065427616021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241418 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 - (∑ j ∈ Finset.range (n + 1), f1 j - A241418 n)).toNat

end

end A100337.P6393378065427616021

namespace A100337

/-- `A000032(2-(∑[A241418(n)]-A241418(n)))` -/
def P6393378065427616021.Spec : Prop :=
  ∀ n, P6393378065427616021.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P7846710763748970135

`A067004(5-(∑[A241418(n)]-A241418(n)))`
-/

namespace A100337.P7846710763748970135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241418 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067004 (5 - (∑ j ∈ Finset.range (n + 1), f1 j - A241418 n)).toNat

end

end A100337.P7846710763748970135

namespace A100337

/-- `A067004(5-(∑[A241418(n)]-A241418(n)))` -/
def P7846710763748970135.Spec : Prop :=
  ∀ n, P7846710763748970135.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P17700240358197203816

`A001222(8-(∑[A241418(n)]-A241418(n)))`
-/

namespace A100337.P17700240358197203816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241418 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (8 - (∑ j ∈ Finset.range (n + 1), f1 j - A241418 n)).toNat

end

end A100337.P17700240358197203816

namespace A100337

/-- `A001222(8-(∑[A241418(n)]-A241418(n)))` -/
def P17700240358197203816.Spec : Prop :=
  ∀ n, P17700240358197203816.a n = A100337 (n + 1)

end A100337

/-! ## A100337.P8687316943706925136

`A060502((∑[A241418(n)]-A241418(n)+9)²)`
-/

namespace A100337.P8687316943706925136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241418 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 ((∑ j ∈ Finset.range (n + 1), f1 j - A241418 n + 9) ^ 2).toNat

end

end A100337.P8687316943706925136

namespace A100337

/-- `A060502((∑[A241418(n)]-A241418(n)+9)²)` -/
def P8687316943706925136.Spec : Prop :=
  ∀ n, P8687316943706925136.a n = A100337 (n + 1)

end A100337

/-!
# A100340: Numerators of the convergents in the continued fraction expansion for the constant given by A100338, where the partial quotients equal A006519 (greatest power of 2 dividing n).

The programs for A100340, the canonical program `A100340.P6090323841538418593` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100340 has offset 1).

The definition of A100340 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100340.P6401734408958275181

`a(n-1)*2^val(n+1, 2)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A100340.P6401734408958275181
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) * 2 ^ SequenceMachineLib.valuation (n + 1) 2 + a (n - 2)

end

end A100340.P6401734408958275181

namespace A100340

/-- `a(n-1)*2^val(n+1, 2)+a(n-2)` -/
def P6401734408958275181.Spec : Prop :=
  ∀ n, (P6401734408958275181.a n : ℤ) = A100340 (n + 1)

end A100340

/-! ## A100340.P6090323841538418593

`a(n-1)*A006519(n+1)+a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100340

/-- `a(n-1)*A006519(n+1)+a(n-2)` -/
def P6090323841538418593.Spec : Prop :=
  ∀ n, P6090323841538418593.a n = A100340 (n + 1)

theorem P6090323841538418593.correct : P6090323841538418593.Spec := by
  intro n
  simp only [A100340, Nat.add_sub_cancel]

end A100340

/-! ## A100340.P10578993756334333783

`a(n-2)+(or(n, n+1)-n)*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A100340.P10578993756334333783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + ((Nat.lor n (n + 1) : ℤ) - (n : ℤ)) * a (n - 1)

end

end A100340.P10578993756334333783

namespace A100340

/-- `a(n-2)+(or(n, n+1)-n)*a(n-1)` -/
def P10578993756334333783.Spec : Prop :=
  ∀ n, P10578993756334333783.a n = A100340 (n + 1)

end A100340

/-!
# A100341: Denominators of the convergents in the continued fraction expansion for the constant given by A100338, where the partial quotients equal A006519 (greatest power of 2 dividing n).

The programs for A100341, the canonical program `A100341.P14698015609869133761` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100341 has offset 1).

The definition of A100341 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100341.P7358617159868722674

`a(n-1)*2^val(n+1, 2)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A100341.P7358617159868722674
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) * 2 ^ SequenceMachineLib.valuation (n + 1) 2 + a (n - 2)

end

end A100341.P7358617159868722674

namespace A100341

/-- `a(n-1)*2^val(n+1, 2)+a(n-2)` -/
def P7358617159868722674.Spec : Prop :=
  ∀ n, (P7358617159868722674.a n : ℤ) = A100341 (n + 1)

end A100341

/-! ## A100341.P14698015609869133761

`a(n-1)*A006519(n+1)+a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100341

/-- `a(n-1)*A006519(n+1)+a(n-2)` -/
def P14698015609869133761.Spec : Prop :=
  ∀ n, P14698015609869133761.a n = A100341 (n + 1)

theorem P14698015609869133761.correct : P14698015609869133761.Spec := by
  intro n
  simp only [A100341, Nat.add_sub_cancel]

end A100341

/-! ## A100341.P12619476635784853600

`a(n-2)+(or(n, n+1)-n)*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A100341.P12619476635784853600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + ((Nat.lor n (n + 1) : ℤ) - (n : ℤ)) * a (n - 1)

end

end A100341.P12619476635784853600

namespace A100341

/-- `a(n-2)+(or(n, n+1)-n)*a(n-1)` -/
def P12619476635784853600.Spec : Prop :=
  ∀ n, P12619476635784853600.a n = A100341 (n + 1)

end A100341

/-! ## A100341.P12832371767196608561

`(n%2+1)*A100343(n+1)`
-/

namespace A100341.P12832371767196608561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 + 1 : ℕ) : ℤ) * A100343 (n + 1)

end

end A100341.P12832371767196608561

namespace A100341

/-- `(n%2+1)*A100343(n+1)` -/
def P12832371767196608561.Spec : Prop :=
  ∀ n, P12832371767196608561.a n = A100341 (n + 1)

end A100341

/-!
# A100342: Numerators of the convergents in the continued fraction expansion for twice the constant given by A100338, where the partial quotients equal A006519 (greatest power of 2 dividing n) interleaved with 2's.

The programs for A100342, there is no canonical definition to state claims against.
-/

/-! ## A100342.P8325185737819674158

`gcd(2, n)*A100340(n+1)`
-/

namespace A100342.P8325185737819674158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A100340 (n + 1)

end

end A100342.P8325185737819674158

/-! ## A100342.P11942763351126079845

`Δ[A007494(n)]*A100340(n+1)`
-/

namespace A100342.P11942763351126079845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A100340 (n + 1)

end

end A100342.P11942763351126079845

/-! ## A100342.P14970095590329408471

`A000034(n+1)*A100340(n+1)`
-/

namespace A100342.P14970095590329408471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) * A100340 (n + 1)

end

end A100342.P14970095590329408471

/-! ## A100342.P17508230261575644656

`A014710(2*n)*A100340(n+1)`
-/

namespace A100342.P17508230261575644656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014710 (2 * n) * A100340 (n + 1)

end

end A100342.P17508230261575644656

/-!
# A100343: Denominators of the convergents in the continued fraction expansion for twice the constant given by A100338, where the partial quotients equal A006519 (greatest power of 2 dividing n) interleaved with 2's.

The programs for A100343, there is no canonical definition to state claims against.
-/

/-! ## A100343.P1230494271805529897

`lcm(2, A100341(n+1))/2`
-/

namespace A100343.P1230494271805529897
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A100341 (n + 1)) : ℚ) / 2

end

end A100343.P1230494271805529897

/-! ## A100343.P10591735057392332942

`A100341(n+1)/A000034(n)`
-/

namespace A100343.P10591735057392332942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100341 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A100343.P10591735057392332942

/-! ## A100343.P3314581893373258937

`A100341(n+1)/(A000035(n)+1)`
-/

namespace A100343.P3314581893373258937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100341 (n + 1) : ℚ) / (A000035 n + 1 : ℚ)

end

end A100343.P3314581893373258937

/-! ## A100343.P3837658436340826074

`A100341(n+1)/Δ[A057353(2*n)]`
-/

namespace A100343.P3837658436340826074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 (2 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100341 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A100343.P3837658436340826074

/-!
# A100345: Triangle read by rows: T(n,k) = n*(n+k), 0 <= k <= n.

The programs for A100345, the canonical program `A100345.P12526129573146748191` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100345 has offset 0).

The definition of A100345 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `row(n)*(row(n)+col(n))` (program `A100345.P12526129573146748191`, by `A100345.P12526129573146748191.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100345.P12526129573146748191

`row(n)*(row(n)+col(n))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100345

/-- `row(n)*(row(n)+col(n))` -/
def P12526129573146748191.Spec : Prop :=
  ∀ n, (P12526129573146748191.a n : ℤ) = A100345 n

theorem P12526129573146748191.correct : P12526129573146748191.Spec := by
  intro n
  simp only [A100345]

end A100345

/-! ## A100345.P14636779520255295917

`(n-C(row(n), 2))*row(n)`
-/

namespace A100345.P14636779520255295917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (Nat.choose (SequenceMachineLib.triRow n) 2 : ℤ)) * (SequenceMachineLib.triRow n : ℤ)

end

end A100345.P14636779520255295917

namespace A100345

/-- `(n-C(row(n), 2))*row(n)` -/
def P14636779520255295917.Spec : Prop :=
  ∀ n, P14636779520255295917.a n = A100345 n

end A100345

/-! ## A100345.P940242334784288150

`(2*n-eq[0, floor(2*sqrt(n))%2])*row(n)`
-/

namespace A100345.P940242334784288150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * Real.sqrt (n : ℝ)⌋ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)) * (SequenceMachineLib.triRow n : ℤ)

end

end A100345.P940242334784288150

namespace A100345

/-- `(2*n-eq[0, floor(2*sqrt(n))%2])*row(n)` -/
def P940242334784288150.Spec : Prop :=
  ∀ n, P940242334784288150.a n = A100345 n

end A100345

/-! ## A100345.P7152776346575769584

`row(n)*A051162(n)`
-/

namespace A100345.P7152776346575769584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) * A051162 n

end

end A100345.P7152776346575769584

namespace A100345

/-- `row(n)*A051162(n)` -/
def P7152776346575769584.Spec : Prop :=
  ∀ n, P7152776346575769584.a n = A100345 n

/-- Found by the tactic `unfold_references`. -/
theorem P7152776346575769584.correct : P7152776346575769584.Spec := by
  intro n
  simp only [A100345, Nat.add_sub_cancel, A100345.P7152776346575769584.a, A100345.P12526129573146748191.a, A051162, A051162.P4484969187050632534.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100345

/-! ## A100345.P5361253661522868453

`row(n)*A134478(n)`
-/

namespace A100345.P5361253661522868453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) * A134478 n

end

end A100345.P5361253661522868453

namespace A100345

/-- `row(n)*A134478(n)` -/
def P5361253661522868453.Spec : Prop :=
  ∀ n, P5361253661522868453.a n = A100345 n

end A100345

/-! ## A100345.P2899621688211700956

`(A108872(n+1)-2)*row(n)`
-/

namespace A100345.P2899621688211700956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108872 (n + 1) - 2) * (SequenceMachineLib.triRow n : ℤ)

end

end A100345.P2899621688211700956

namespace A100345

/-- `(A108872(n+1)-2)*row(n)` -/
def P2899621688211700956.Spec : Prop :=
  ∀ n, P2899621688211700956.a n = A100345 n

end A100345

/-! ## A100345.P12062659061310726538

`floor(log2(A233757(n+1)))*row(n)`
-/

namespace A100345.P12062659061310726538
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A233757 (n + 1)).toNat * SequenceMachineLib.triRow n

end

end A100345.P12062659061310726538

namespace A100345

/-- `floor(log2(A233757(n+1)))*row(n)` -/
def P12062659061310726538.Spec : Prop :=
  ∀ n, (P12062659061310726538.a n : ℤ) = A100345 n

end A100345

/-! ## A100345.P10845821732288237496

`(floor(sqrt(A214604(n+1)))-1)*row(n)`
-/

namespace A100345.P10845821732288237496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.sqrt (A214604 (n + 1)) - 1) * (SequenceMachineLib.triRow n : ℤ)

end

end A100345.P10845821732288237496

namespace A100345

/-- `(floor(sqrt(A214604(n+1)))-1)*row(n)` -/
def P10845821732288237496.Spec : Prop :=
  ∀ n, P10845821732288237496.a n = A100345 n

end A100345

/-! ## A100345.P10218068871368461112

`A069011(n)+A004247(n)`
-/

namespace A100345.P10218068871368461112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069011 n + A004247 n

end

end A100345.P10218068871368461112

namespace A100345

/-- `A069011(n)+A004247(n)` -/
def P10218068871368461112.Spec : Prop :=
  ∀ n, P10218068871368461112.a n = A100345 n

/-- Found by the tactic `unfold_references`. -/
theorem P10218068871368461112.correct : P10218068871368461112.Spec := by
  intro n
  simp only [A100345, Nat.add_sub_cancel, A100345.P10218068871368461112.a, A100345.P12526129573146748191.a, A004247, A004247.P2751605162508615148.a, A069011, A069011.P12730965949212328677.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100345

/-! ## A100345.P6686201409245584131

`A281385(n)+A143844(n)`
-/

namespace A100345.P6686201409245584131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281385 n + A143844 n

end

end A100345.P6686201409245584131

namespace A100345

/-- `A281385(n)+A143844(n)` -/
def P6686201409245584131.Spec : Prop :=
  ∀ n, P6686201409245584131.a n = A100345 n

/-- Found by the tactic `unfold_references`. -/
theorem P6686201409245584131.correct : P6686201409245584131.Spec := by
  intro n
  simp only [A100345, Nat.add_sub_cancel, A100345.P6686201409245584131.a, A100345.P12526129573146748191.a, A143844, A143844.P13341456288637914710.a, A281385, A281385.P1365053129118161988.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100345

/-! ## A100345.P2474024037638678972

`A132111(n)-A143844(n)`
-/

namespace A100345.P2474024037638678972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132111 n - A143844 n

end

end A100345.P2474024037638678972

namespace A100345

/-- `A132111(n)-A143844(n)` -/
def P2474024037638678972.Spec : Prop :=
  ∀ n, P2474024037638678972.a n = A100345 n

/-- Found by the tactic `unfold_references`. -/
theorem P2474024037638678972.correct : P2474024037638678972.Spec := by
  intro n
  simp only [A100345, Nat.add_sub_cancel, A100345.P2474024037638678972.a, A100345.P12526129573146748191.a, A132111, A132111.P14495534047387877315.a, A143844, A143844.P13341456288637914710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100345

/-! ## A100345.P17641580669176072232

`A003056(n)*A051162(n)`
-/

namespace A100345.P17641580669176072232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n * A051162 n

end

end A100345.P17641580669176072232

namespace A100345

/-- `A003056(n)*A051162(n)` -/
def P17641580669176072232.Spec : Prop :=
  ∀ n, P17641580669176072232.a n = A100345 n

end A100345

/-! ## A100345.P17388097235694737736

`A003056(n)*A134478(n)`
-/

namespace A100345.P17388097235694737736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n * A134478 n

end

end A100345.P17388097235694737736

namespace A100345

/-- `A003056(n)*A134478(n)` -/
def P17388097235694737736.Spec : Prop :=
  ∀ n, P17388097235694737736.a n = A100345 n

end A100345

/-! ## A100345.P918236070296750558

`A079904(n)+A003056(n)²`
-/

namespace A100345.P918236070296750558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079904 n + A003056 n ^ 2

end

end A100345.P918236070296750558

namespace A100345

/-- `A079904(n)+A003056(n)²` -/
def P918236070296750558.Spec : Prop :=
  ∀ n, P918236070296750558.a n = A100345 n

end A100345

/-! ## A100345.P8194243363827758518

`(A281385(n)+A132111(n))/2`
-/

namespace A100345.P8194243363827758518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A281385 n + A132111 n : ℚ) / 2

end

end A100345.P8194243363827758518

namespace A100345

/-- `(A281385(n)+A132111(n))/2` -/
def P8194243363827758518.Spec : Prop :=
  ∀ n, P8194243363827758518.a n = (A100345 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8194243363827758518.correct : P8194243363827758518.Spec := by
  intro n
  simp only [A100345, Nat.add_sub_cancel, A100345.P8194243363827758518.a, A100345.P12526129573146748191.a, A132111, A132111.P14495534047387877315.a, A281385, A281385.P1365053129118161988.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100345

/-! ## A100345.P1717408496244911046

`A051162(n)/2*A279891(n)`
-/

namespace A100345.P1717408496244911046
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051162 n : ℚ) / 2 * (A279891 n : ℚ)

end

end A100345.P1717408496244911046

namespace A100345

/-- `A051162(n)/2*A279891(n)` -/
def P1717408496244911046.Spec : Prop :=
  ∀ n, P1717408496244911046.a n = (A100345 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1717408496244911046.correct : P1717408496244911046.Spec := by
  intro n
  simp only [A100345, Nat.add_sub_cancel, A100345.P1717408496244911046.a, A100345.P12526129573146748191.a, A051162, A051162.P4484969187050632534.a, A279891, A279891.P11915647867805557395.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100345

/-! ## A100345.P11657402669103129277

`2*A003056(n)²-A091435(n)`
-/

namespace A100345.P11657402669103129277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003056 n ^ 2 - A091435 n

end

end A100345.P11657402669103129277

namespace A100345

/-- `2*A003056(n)²-A091435(n)` -/
def P11657402669103129277.Spec : Prop :=
  ∀ n, P11657402669103129277.a n = A100345 n

end A100345

/-! ## A100345.P3308010938832084

`(A094727(n+1)-1)*A003056(n)`
-/

namespace A100345.P3308010938832084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A094727 (n + 1) - 1) * A003056 n

end

end A100345.P3308010938832084

namespace A100345

/-- `(A094727(n+1)-1)*A003056(n)` -/
def P3308010938832084.Spec : Prop :=
  ∀ n, P3308010938832084.a n = A100345 n

end A100345

/-! ## A100345.P2368923672762489129

`(A108872(n+1)-2)*A003056(n)`
-/

namespace A100345.P2368923672762489129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108872 (n + 1) - 2) * A003056 n

end

end A100345.P2368923672762489129

namespace A100345

/-- `(A108872(n+1)-2)*A003056(n)` -/
def P2368923672762489129.Spec : Prop :=
  ∀ n, P2368923672762489129.a n = A100345 n

end A100345

/-! ## A100345.P14318870047738835063

`A069011(n)+A048147(n)-A349039(n)`
-/

namespace A100345.P14318870047738835063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069011 n + A048147 n - A349039 n

end

end A100345.P14318870047738835063

namespace A100345

/-- `A069011(n)+A048147(n)-A349039(n)` -/
def P14318870047738835063.Spec : Prop :=
  ∀ n, P14318870047738835063.a n = A100345 n

/-- Found by the tactic `unfold_references`. -/
theorem P14318870047738835063.correct : P14318870047738835063.Spec := by
  intro n
  simp only [A100345, Nat.add_sub_cancel, A100345.P14318870047738835063.a, A100345.P12526129573146748191.a, A048147, A048147.P4216793298014454486.a, A069011, A069011.P12730965949212328677.a, A349039, A349039.P8937323776347289677.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100345

/-!
# A100346: Number of compositions of n into divisors of n.

The programs for A100346, there is no canonical definition to state claims against.
-/

/-! ## A100346.P8489017751906563060

`A294138(n)+1-C(2, n+2)`
-/

namespace A100346.P8489017751906563060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n + 1 - (Nat.choose 2 (n + 2) : ℤ)

end

end A100346.P8489017751906563060

/-! ## A100346.P5386224082128221502

`A294138(A028310(n))+1`
-/

namespace A100346.P5386224082128221502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 (A028310 n).toNat + 1

end

end A100346.P5386224082128221502

/-! ## A100346.P2637463850589476223

`A294138(n)+A057427(n)`
-/

namespace A100346.P2637463850589476223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n + A057427 n

end

end A100346.P2637463850589476223

/-! ## A100346.P4948065702634218520

`A294138(n)-A057428(n)`
-/

namespace A100346.P4948065702634218520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n - A057428 n

end

end A100346.P4948065702634218520

/-! ## A100346.P14037044097143801936

`A294138(n)+char[A262519(n)]`
-/

namespace A100346.P14037044097143801936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262519 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A100346.P14037044097143801936

/-! ## A100346.P8549491537030959624

`A294138(n)+A057428(3*n)²`
-/

namespace A100346.P8549491537030959624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n + A057428 (3 * n) ^ 2

end

end A100346.P8549491537030959624

/-! ## A100346.P7810595308688776707

`A294138(n)+A211111(2*n+1)`
-/

namespace A100346.P7810595308688776707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n + A211111 (2 * n + 1)

end

end A100346.P7810595308688776707

/-! ## A100346.P1762688524923130181

`A294138(n)+A279061(A279061(n))`
-/

namespace A100346.P1762688524923130181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n + A279061 (A279061 n).toNat

end

end A100346.P1762688524923130181

/-! ## A100346.P16504464722815077611

`A294138(A027748(n+1))+A294138(n)`
-/

namespace A100346.P16504464722815077611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 (A027748 (n + 1)).toNat + A294138 n

end

end A100346.P16504464722815077611

/-! ## A100346.P8941522166034027600

`A294138(n)+A011623(n²)`
-/

namespace A100346.P8941522166034027600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n + A011623 (n ^ 2)

end

end A100346.P8941522166034027600

/-! ## A100346.P10496628468552350531

`A294138(n)+A190321(n²)`
-/

namespace A100346.P10496628468552350531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n + A190321 (n ^ 2)

end

end A100346.P10496628468552350531

/-! ## A100346.P16491951122737791828

`A294138(A302170(n+1))+A294138(n)`
-/

namespace A100346.P16491951122737791828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 (A302170 (n + 1)).toNat + A294138 n

end

end A100346.P16491951122737791828

/-!
# A100348: Numbers n such that n-4^k is a prime for all k > 0 with 4^k < n.

The programs for A100348, there is no canonical definition to state claims against.
-/

/-! ## A100348.P962247859770979626

`∩[comp[4^n+1], A067528(n+2)]`
-/

namespace A100348.P962247859770979626
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067528 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A100348.P962247859770979626

/-! ## A100348.P5373000081032564227

`∩[A067528(n+1), A367186(n+1)]`
-/

namespace A100348.P5373000081032564227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067528 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367186 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100348.P5373000081032564227

/-! ## A100348.P3687676314641160138

`filter[A067528(n+2), A337264(#)]`
-/

namespace A100348.P3687676314641160138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067528 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A337264 (f1 j).toNat = 1) n)

end

end A100348.P3687676314641160138

/-! ## A100348.P1733100527987366693

`A175221(lt[A324763(n+1), A082342(n+1)])`
-/

namespace A100348.P1733100527987366693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175221 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A100348.P1733100527987366693

/-! ## A100348.P12425126754679701302

`A397259(n+1)+A123932(A002426(n))`
-/

namespace A100348.P12425126754679701302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397259 (n + 1) + A123932 (A002426 n).toNat

end

end A100348.P12425126754679701302

/-!
# A100352: Integers out of lexicographic order in A097104 in order of their presentation.

The programs for A100352, there is no canonical definition to state claims against.
-/

/-! ## A100352.P1118007115332456031

`floor(log2(A199940(n+1)-8))`
-/

namespace A100352.P1118007115332456031
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A199940 (n + 1) - 8).toNat

end

end A100352.P1118007115332456031

/-! ## A100352.P202652014333642280

`A006530(3^n)+floor(π*n)`
-/

namespace A100352.P202652014333642280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (3 ^ n) + ⌊Real.pi * (n : ℝ)⌋

end

end A100352.P202652014333642280

/-! ## A100352.P17233415777919503188

`A007947(3^n)+floor(π*n)`
-/

namespace A100352.P17233415777919503188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (3 ^ n) + ⌊Real.pi * (n : ℝ)⌋

end

end A100352.P17233415777919503188

/-! ## A100352.P11213518619869200848

`A348553(3*n+2)%record[A220072(3*(n+1))]`
-/

namespace A100352.P11213518619869200848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220072 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A348553 (3 * n + 2)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A100352.P11213518619869200848

/-! ## A100352.P10054049228828677500

`A022844(n)+A006530(A000244(n))`
-/

namespace A100352.P10054049228828677500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022844 n + A006530 (A000244 n).toNat

end

end A100352.P10054049228828677500

/-!
# A100353: Inverse of A097104.

The programs for A100353, there is no canonical definition to state claims against.
-/

/-! ## A100353.P1180396379277562007

`n*A147804(a(n-1))` with `a(0)=4`
-/

namespace A100353.P1180396379277562007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  (n : ℤ) * A147804 (a (n - 1)).toNat

end

end A100353.P1180396379277562007

/-!
# A100354: Maximal number of 1432 patterns in a permutation of 1,2,...,n.

The programs for A100354, there is no canonical definition to state claims against.
-/

/-! ## A100354.P18089510769584330573

`∑{e}[A140429(n), A049032(#+1)]`
-/

namespace A100354.P18089510769584330573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A049032 (Nat.factorization (f1 n).natAbs p + 1)

end

end A100354.P18089510769584330573

/-! ## A100354.P15922210148963137324

`∑{e}[∑[A025192(n)], A049032(#)]`
-/

namespace A100354.P15922210148963137324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A049032 (Nat.factorization (f1 n).natAbs p)

end

end A100354.P15922210148963137324

/-! ## A100354.P232644447626114357

`∑{e}[A025192(n), A049032(#+1)]`
-/

namespace A100354.P232644447626114357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A049032 (Nat.factorization (f1 n).natAbs p + 1)

end

end A100354.P232644447626114357

/-! ## A100354.P7469549893880930471

`A352666(A043315(n+1))`
-/

namespace A100354.P7469549893880930471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352666 (A043315 (n + 1)).toNat

end

end A100354.P7469549893880930471

/-!
# A100355: Maximal number of 15432 patterns in a permutation of 1,2,...,n.

The programs for A100355, there is no canonical definition to state claims against.
-/

/-! ## A100355.P5854346930011004278

`A334708(A000124(n)-A056811(n+1))`
-/

namespace A100355.P5854346930011004278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334708 (A000124 n - A056811 (n + 1)).toNat

end

end A100355.P5854346930011004278

/-! ## A100355.P12065045230996912466

`A185284(C(n, 2))+C(n, 4)`
-/

namespace A100355.P12065045230996912466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (Nat.choose n 2) + (Nat.choose n 4 : ℤ)

end

end A100355.P12065045230996912466

/-! ## A100355.P7423571550697782116

`A289895(A036653(n))`
-/

namespace A100355.P7423571550697782116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289895 (A036653 n).toNat

end

end A100355.P7423571550697782116

/-! ## A100355.P14987422543026456463

`A115859(A005177(n))+A000332(n)`
-/

namespace A100355.P14987422543026456463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115859 (A005177 n).toNat + A000332 n

end

end A100355.P14987422543026456463

/-! ## A100355.P2960945119651022574

`A185238(A000045(n))+A000332(n)`
-/

namespace A100355.P2960945119651022574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (A000045 n).toNat + A000332 n

end

end A100355.P2960945119651022574

/-!
# A100356: Maximal number of 165432 patterns in a permutation of 1,2,...,n.

The programs for A100356, there is no canonical definition to state claims against.
-/

/-! ## A100356.P6720669004655571209

`A286270(A108558(n))+A000389(n)`
-/

namespace A100356.P6720669004655571209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286270 (A108558 n).toNat + A000389 n

end

end A100356.P6720669004655571209

/-! ## A100356.P17476858205187354169

`A290993(n)+A174615(A172350(n))`
-/

namespace A100356.P17476858205187354169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290993 n + A174615 (A172350 n).toNat

end

end A100356.P17476858205187354169

/-! ## A100356.P17235567609450377038

`xor(A000389(n), A308920(A174615(n)))`
-/

namespace A100356.P17235567609450377038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000389 n) (A308920 (A174615 n).toNat)

end

end A100356.P17235567609450377038

/-! ## A100356.P13999303630229437329

`xor(A000389(n), A308920(A276532(n)))`
-/

namespace A100356.P13999303630229437329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000389 n) (A308920 (A276532 n).toNat)

end

end A100356.P13999303630229437329

/-!
# A100357: Numbers k such that 2^k + k^2 + 1 is prime.

The programs for A100357, there is no canonical definition to state claims against.
-/

/-! ## A100357.P7756923319795517106

`A145897(A102947(n+1))-1`
-/

namespace A100357.P7756923319795517106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145897 (A102947 (n + 1)).toNat - 1

end

end A100357.P7756923319795517106

/-! ## A100357.P1923092046671066067

`lt[A175392(n+4), A178225(n+3)+2]`
-/

namespace A100357.P1923092046671066067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175392 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178225 (n + 3) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A100357.P1923092046671066067

/-!
# A100359: Numbers k such that 2^k + k + 1 is prime.

The programs for A100359, there is no canonical definition to state claims against.
-/

/-! ## A100359.P13149529014337680400

`A061422(n+1)-1`
-/

namespace A100359.P13149529014337680400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061422 (n + 1) - 1

end

end A100359.P13149529014337680400

/-! ## A100359.P17447183250536800065

`2*A173053(1+n)`
-/

namespace A100359.P17447183250536800065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A173053 (1 + n)

end

end A100359.P17447183250536800065

/-! ## A100359.P14425272188942798361

`xor(1, A061422(gcd(n²+n, ∏{p}[n+1, #²])))`
-/

namespace A100359.P14425272188942798361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A061422 (Nat.gcd (n ^ 2 + n) (∏ p ∈ Nat.primeFactors (f1 n), p ^ 2)))

end

end A100359.P14425272188942798361

/-!
# A100361: Numbers k such that 2^k - k + 1 is prime.

The programs for A100361, there is no canonical definition to state claims against.
-/

/-! ## A100361.P7469654886076070649

`val(Δ[A268209(n+1)], 2)`
-/

namespace A100361.P7469654886076070649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268209 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A100361.P7469654886076070649

/-! ## A100361.P1054214796727029206

`lt[A123492(n), A059639(A034693(n+1))]`
-/

namespace A100361.P1054214796727029206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123492 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059639 (A034693 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A100361.P1054214796727029206

/-! ## A100361.P12108838448119957752

`∪[A010430(A118551(2*n)), A147945(n+1)]`
-/

namespace A100361.P12108838448119957752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010430 (A118551 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100361.P12108838448119957752

/-! ## A100361.P3468534527062825752

`record[A201241(n+1)%A000196(A091522(n+1))]`
-/

namespace A100361.P3468534527062825752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A201241 (n + 1)) (A000196 (A091522 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100361.P3468534527062825752

/-! ## A100361.P9885082939651116405

`eq[A064989(2*(n+2)), A316715(A005117(n+1))]`
-/

namespace A100361.P9885082939651116405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316715 (A005117 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100361.P9885082939651116405

/-!
# A100362: Primes of the form 2^k - k + 1.

The programs for A100362, there is no canonical definition to state claims against.
-/

/-! ## A100362.P7325901789317123491

`A000325(A100361(n+1))+1`
-/

namespace A100362.P7325901789317123491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 (A100361 (n + 1)).toNat + 1

end

end A100362.P7325901789317123491

/-! ## A100362.P8841935264096906171

`A268209(n+1)-A100361(n+1)`
-/

namespace A100362.P8841935264096906171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268209 (n + 1) - A100361 (n + 1)

end

end A100362.P8841935264096906171

/-! ## A100362.P17792449577336782096

`A132045(A100361(n+1)+A000007(n))`
-/

namespace A100362.P17792449577336782096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132045 (A100361 (n + 1) + A000007 n).toNat

end

end A100362.P17792449577336782096

/-!
# A100363: Numbers n such that the numbers of divisors of n,n+1 and n+2 are k,2k,4k respectively for some k.

The programs for A100363, the canonical program `A100363.P13811518360178267428` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100363 has offset 1).

The definition of A100363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 760 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100363.P13811518360178267428

`∩[A063446(n+1)-1, A063446(n+1)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A100363

/-- `∩[A063446(n+1)-1, A063446(n+1)]` -/
def P13811518360178267428.Spec : Prop :=
  ∀ n, (P13811518360178267428.a n : ℤ) = A100363 (n + 1)

theorem P13811518360178267428.correct : P13811518360178267428.Spec := by
  intro n
  simp only [A100363, Nat.add_sub_cancel]

end A100363

/-! ## A100363.P9654914340898065181

`∩[A063446(n+1), A023443(A063446(n+1))]`
-/

namespace A100363.P9654914340898065181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063446 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A063446 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100363.P9654914340898065181

namespace A100363

/-- `∩[A063446(n+1), A023443(A063446(n+1))]` -/
def P9654914340898065181.Spec : Prop :=
  ∀ n, (P9654914340898065181.a n : ℤ) = A100363 (n + 1)

end A100363

/-!
# A100364: Numbers n such that the numbers of divisors of n,n+1,n+2 and n+3 are k,2k,4k,8k respectively for some k.

The programs for A100364, there is no canonical definition to state claims against.
-/

/-! ## A100364.P11393346128570085056

`∩[A100363(n+1)-1, A100363(n+1)]`
-/

namespace A100364.P11393346128570085056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100363 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100363 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100364.P11393346128570085056

/-! ## A100364.P8202918723247129519

`∩[A100363(n+1), A023443(A100363(n+1))]`
-/

namespace A100364.P8202918723247129519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100363 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A100363 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100364.P8202918723247129519

/-!
# A100365: Prime numbers q such that q, q+1, q+2, q+3, q+4 have 2, 4, 8, 16, 32 divisors respectively.

The programs for A100365, there is no canonical definition to state claims against.
-/

/-! ## A100365.P720683554328563956

`A340229(lt[A007054(n), A324800(n+1)])`
-/

namespace A100365.P720683554328563956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007054 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340229 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A100365.P720683554328563956

/-! ## A100365.P5713644251584196074

`A340229(A043718(n+1))`
-/

namespace A100365.P5713644251584196074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340229 (A043718 (n + 1)).toNat

end

end A100365.P5713644251584196074

/-! ## A100365.P4612101436310264832

`A340229(A077168(n))`
-/

namespace A100365.P4612101436310264832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340229 (A077168 n).toNat

end

end A100365.P4612101436310264832

/-!
# A100366: a(n) is the least prime number q such that q,q+1,q+2,q+3,...,q+n-1 have 2,4,8,...,2^n divisors respectively.

The programs for A100366, there is no canonical definition to state claims against.
-/

/-! ## A100366.P13668458333398800302

`A340230(n+1)+A130706(n)²`
-/

namespace A100366.P13668458333398800302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340230 (n + 1) + A130706 n ^ 2

end

end A100366.P13668458333398800302

/-! ## A100366.P4936335026759451839

`xor(A132139(n+4), A340230(n+1))`
-/

namespace A100366.P4936335026759451839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A132139 (n + 4)) (A340230 (n + 1))

end

end A100366.P4936335026759451839

/-! ## A100366.P7045264006819704062

`A340230(n+1)+A072507(n+1)²`
-/

namespace A100366.P7045264006819704062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340230 (n + 1) + A072507 (n + 1) ^ 2

end

end A100366.P7045264006819704062

/-!
# A100367: Even numbers with two prime factors, not counting multiplicity.

The programs for A100367, the canonical program `A100367.P14256185625619579639` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100367 has offset 1).

The definition of A100367 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100367.P13513521152450749589

`2*A336101(1+n)`
-/

namespace A100367.P13513521152450749589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A336101 (1 + n)

end

end A100367.P13513521152450749589

namespace A100367

/-- `2*A336101(1+n)` -/
def P13513521152450749589.Spec : Prop :=
  ∀ n, P13513521152450749589.a n = A100367 (n + 1)

end A100367

/-! ## A100367.P14256185625619579639

`2*(eq[1, A340373(n+1)]+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100367

/-- `2*(eq[1, A340373(n+1)]+1)` -/
def P14256185625619579639.Spec : Prop :=
  ∀ n, (P14256185625619579639.a n : ℤ) = A100367 (n + 1)

theorem P14256185625619579639.correct : P14256185625619579639.Spec := by
  intro n
  simp only [A100367, Nat.add_sub_cancel]

end A100367

/-! ## A100367.P10416732812303600055

`2*(eq[2, A001221(2*(n+1))]+1)`
-/

namespace A100367.P10416732812303600055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A100367.P10416732812303600055

namespace A100367

/-- `2*(eq[2, A001221(2*(n+1))]+1)` -/
def P10416732812303600055.Spec : Prop :=
  ∀ n, (P10416732812303600055.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P1804726014548936539

`A336101(n+1)+A336101(n+1)`
-/

namespace A100367.P1804726014548936539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336101 (n + 1) + A336101 (n + 1)

end

end A100367.P1804726014548936539

namespace A100367

/-- `A336101(n+1)+A336101(n+1)` -/
def P1804726014548936539.Spec : Prop :=
  ∀ n, P1804726014548936539.a n = A100367 (n + 1)

end A100367

/-! ## A100367.P17347501289219046647

`2*(lt[1, A347633(A336158(n+1))]+1)`
-/

namespace A100367.P17347501289219046647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347633 (A336158 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A100367.P17347501289219046647

namespace A100367

/-- `2*(lt[1, A347633(A336158(n+1))]+1)` -/
def P17347501289219046647.Spec : Prop :=
  ∀ n, (P17347501289219046647.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P3577265047356143271

`2*sqrt(A372724(n+2))`
-/

namespace A100367.P3577265047356143271
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (A372724 (n + 2) : ℝ)

end

end A100367.P3577265047356143271

namespace A100367

/-- `2*sqrt(A372724(n+2))` -/
def P3577265047356143271.Spec : Prop :=
  ∀ n, P3577265047356143271.a n = (A100367 (n + 1) : ℝ)

end A100367

/-! ## A100367.P4302564195985608322

`filter[2*(n+1), A340373(#)]`
-/

namespace A100367.P4302564195985608322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j) = 1) n)

end

end A100367.P4302564195985608322

namespace A100367

/-- `filter[2*(n+1), A340373(#)]` -/
def P4302564195985608322.Spec : Prop :=
  ∀ n, (P4302564195985608322.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P16427675495765536104

`filter[A174164(n+1), A340363(#)]`
-/

namespace A100367.P16427675495765536104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340363 (f1 j).toNat = 1) n)

end

end A100367.P16427675495765536104

namespace A100367

/-- `filter[A174164(n+1), A340363(#)]` -/
def P16427675495765536104.Spec : Prop :=
  ∀ n, P16427675495765536104.a n = A100367 (n + 1)

end A100367

/-! ## A100367.P8300317381293992686

`filter[A321193(n+1), A202238(#)]`
-/

namespace A100367.P8300317381293992686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321193 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A100367.P8300317381293992686

namespace A100367

/-- `filter[A321193(n+1), A202238(#)]` -/
def P8300317381293992686.Spec : Prop :=
  ∀ n, P8300317381293992686.a n = A100367 (n + 1)

end A100367

/-! ## A100367.P16039544481255520330

`filter[A174164(n+1), A353672(#)]`
-/

namespace A100367.P16039544481255520330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353672 (f1 j).toNat = 1) n)

end

end A100367.P16039544481255520330

namespace A100367

/-- `filter[A174164(n+1), A353672(#)]` -/
def P16039544481255520330.Spec : Prop :=
  ∀ n, P16039544481255520330.a n = A100367 (n + 1)

end A100367

/-! ## A100367.P13089404944229621174

`filter[A321193(n+1), A323170(#)]`
-/

namespace A100367.P13089404944229621174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321193 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323170 (f1 j).toNat = 1) n)

end

end A100367.P13089404944229621174

namespace A100367

/-- `filter[A321193(n+1), A323170(#)]` -/
def P13089404944229621174.Spec : Prop :=
  ∀ n, P13089404944229621174.a n = A100367 (n + 1)

end A100367

/-! ## A100367.P11151563580210751513

`filter[A321193(n+1), A347523(#)]`
-/

namespace A100367.P11151563580210751513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321193 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A100367.P11151563580210751513

namespace A100367

/-- `filter[A321193(n+1), A347523(#)]` -/
def P11151563580210751513.Spec : Prop :=
  ∀ n, P11151563580210751513.a n = A100367 (n + 1)

end A100367

/-! ## A100367.P9336422594865910800

`filter[A321193(n+1), A353672(#)]`
-/

namespace A100367.P9336422594865910800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321193 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353672 (f1 j).toNat = 1) n)

end

end A100367.P9336422594865910800

namespace A100367

/-- `filter[A321193(n+1), A353672(#)]` -/
def P9336422594865910800.Spec : Prop :=
  ∀ n, P9336422594865910800.a n = A100367 (n + 1)

end A100367

/-! ## A100367.P12166557679077037337

`eq[2, A076820(n+1)]+1`
-/

namespace A100367.P12166557679077037337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076820 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A100367.P12166557679077037337

namespace A100367

/-- `eq[2, A076820(n+1)]+1` -/
def P12166557679077037337.Spec : Prop :=
  ∀ n, (P12166557679077037337.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P11788435910242159783

`eq[5, A336150(n+1)]+1`
-/

namespace A100367.P11788435910242159783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336150 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A100367.P11788435910242159783

namespace A100367

/-- `eq[5, A336150(n+1)]+1` -/
def P11788435910242159783.Spec : Prop :=
  ∀ n, (P11788435910242159783.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P13003048891598096999

`eq[5, A336152(n+1)]+1`
-/

namespace A100367.P13003048891598096999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336152 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A100367.P13003048891598096999

namespace A100367

/-- `eq[5, A336152(n+1)]+1` -/
def P13003048891598096999.Spec : Prop :=
  ∀ n, (P13003048891598096999.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P11080428561469981763

`eq[-a(n-1), A001221(n+2)]+2` with `a(0)=2`
-/

namespace A100367.P11080428561469981763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  -f1 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A100367.P11080428561469981763

namespace A100367

/-- `eq[-a(n-1), A001221(n+2)]+2` -/
def P11080428561469981763.Spec : Prop :=
  ∀ n, (P11080428561469981763.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P9880065017386778959

`eq[2, A001222(A007947(n+1))^gcd(2, n)]+1`
-/

namespace A100367.P9880065017386778959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007947 (n + 1)).toNat ^ Nat.gcd 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A100367.P9880065017386778959

namespace A100367

/-- `eq[2, A001222(A007947(n+1))^gcd(2, n)]+1` -/
def P9880065017386778959.Spec : Prop :=
  ∀ n, (P9880065017386778959.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P17588826248378309159

`∩[2*n, A007774(n+1)]`
-/

namespace A100367.P17588826248378309159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100367.P17588826248378309159

namespace A100367

/-- `∩[2*n, A007774(n+1)]` -/
def P17588826248378309159.Spec : Prop :=
  ∀ n, (P17588826248378309159.a n : ℤ) = A100367 (n + 1)

end A100367

/-! ## A100367.P15375689904245964837

`A004277(A336101(n+1))`
-/

namespace A100367.P15375689904245964837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A336101 (n + 1)).toNat

end

end A100367.P15375689904245964837

namespace A100367

/-- `A004277(A336101(n+1))` -/
def P15375689904245964837.Spec : Prop :=
  ∀ n, P15375689904245964837.a n = A100367 (n + 1)

end A100367

/-!
# A100368: Numbers of the form 2^k * p where k > 0 and p is an odd prime.

The programs for A100368, the canonical program `A100368.P13264735113197873513` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100368 has offset 1).

The definition of A100368 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A038550, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A100368.P13264735113197873513

`2*A038550(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A100368

/-- `2*A038550(n+1)` -/
def P13264735113197873513.Spec : Prop :=
  ∀ n, P13264735113197873513.a n = A100368 (n + 1)

theorem P13264735113197873513.correct : P13264735113197873513.Spec := by
  intro n
  simp only [A100368, Nat.add_sub_cancel]

end A100368

/-! ## A100368.P166940536576383640

`2*(eq[1, A318451(1+n)]+1)`
-/

namespace A100368.P166940536576383640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318451 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A100368.P166940536576383640

namespace A100368

/-- `2*(eq[1, A318451(1+n)]+1)` -/
def P166940536576383640.Spec : Prop :=
  ∀ n, (P166940536576383640.a n : ℤ) = A100368 (n + 1)

end A100368

/-! ## A100368.P4134413657113272056

`2*(eq[2, A318874(n+1)]+1)`
-/

namespace A100368.P4134413657113272056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318874 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A100368.P4134413657113272056

namespace A100368

/-- `2*(eq[2, A318874(n+1)]+1)` -/
def P4134413657113272056.Spec : Prop :=
  ∀ n, (P4134413657113272056.a n : ℤ) = A100368 (n + 1)

end A100368

/-! ## A100368.P10703567005915892923

`2*(eq[2, A336158(n+1)]+1)`
-/

namespace A100368.P10703567005915892923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336158 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A100368.P10703567005915892923

namespace A100368

/-- `2*(eq[2, A336158(n+1)]+1)` -/
def P10703567005915892923.Spec : Prop :=
  ∀ n, (P10703567005915892923.a n : ℤ) = A100368 (n + 1)

end A100368

/-! ## A100368.P5156455865891489265

`A038550(n+1)+eq[2, A318874(n+1)]+1`
-/

namespace A100368.P5156455865891489265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318874 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038550 (n + 1) + (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℤ)

end

end A100368.P5156455865891489265

namespace A100368

/-- `A038550(n+1)+eq[2, A318874(n+1)]+1` -/
def P5156455865891489265.Spec : Prop :=
  ∀ n, P5156455865891489265.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P8371070712072046887

`A038550(A000027(n+1))+A038550(n+1)`
-/

namespace A100368.P8371070712072046887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038550 (A000027 (n + 1)).toNat + A038550 (n + 1)

end

end A100368.P8371070712072046887

namespace A100368

/-- `A038550(A000027(n+1))+A038550(n+1)` -/
def P8371070712072046887.Spec : Prop :=
  ∀ n, P8371070712072046887.a n = A100368 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8371070712072046887.correct : P8371070712072046887.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100368] [A100368.P8371070712072046887.a, A100368.P13264735113197873513.a] [A000027, A000027.P10331202704469894836.a, A038550, A038550.P2945403005886742259.f1, A038550.P2945403005886742259.f2, A038550.P2945403005886742259.a, A087436, A087436.P13287701826401831056.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007814, A007814.P13537437864234730737.a, A001511, A001511.P17146462531039486101.a]

end A100368

/-! ## A100368.P11707205397905569775

`A038550(A028310(n+1))+A038550(n+1)`
-/

namespace A100368.P11707205397905569775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038550 (A028310 (n + 1)).toNat + A038550 (n + 1)

end

end A100368.P11707205397905569775

namespace A100368

/-- `A038550(A028310(n+1))+A038550(n+1)` -/
def P11707205397905569775.Spec : Prop :=
  ∀ n, P11707205397905569775.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P6220074637308906153

`A038550(n+1)+eq[A000265(n+1), A318884(n+1)]+1`
-/

namespace A100368.P6220074637308906153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038550 (n + 1) + (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1 : ℤ)

end

end A100368.P6220074637308906153

namespace A100368

/-- `A038550(n+1)+eq[A000265(n+1), A318884(n+1)]+1` -/
def P6220074637308906153.Spec : Prop :=
  ∀ n, P6220074637308906153.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P1288192051315209732

`2*∩[A093641(n+1), A267895(n+1)]`
-/

namespace A100368.P1288192051315209732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267895 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100368.P1288192051315209732

namespace A100368

/-- `2*∩[A093641(n+1), A267895(n+1)]` -/
def P1288192051315209732.Spec : Prop :=
  ∀ n, (P1288192051315209732.a n : ℤ) = A100368 (n + 1)

end A100368

/-! ## A100368.P13607688338794139873

`filter[2*(n+1), A353671(#)]`
-/

namespace A100368.P13607688338794139873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353671 (f1 j) = 1) n)

end

end A100368.P13607688338794139873

namespace A100368

/-- `filter[2*(n+1), A353671(#)]` -/
def P13607688338794139873.Spec : Prop :=
  ∀ n, (P13607688338794139873.a n : ℤ) = A100368 (n + 1)

end A100368

/-! ## A100368.P6473939296514332062

`comp[n-A353671(n+1)]+1`
-/

namespace A100368.P6473939296514332062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A353671 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A100368.P6473939296514332062

namespace A100368

/-- `comp[n-A353671(n+1)]+1` -/
def P6473939296514332062.Spec : Prop :=
  ∀ n, (P6473939296514332062.a n : ℤ) = A100368 (n + 1)

end A100368

/-! ## A100368.P3867175959630258529

`filter[A100367(n+1), A340371(#)]`
-/

namespace A100368.P3867175959630258529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100367 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A100368.P3867175959630258529

namespace A100368

/-- `filter[A100367(n+1), A340371(#)]` -/
def P3867175959630258529.Spec : Prop :=
  ∀ n, P3867175959630258529.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P13326089455177623600

`filter[A100367(n+1), A340374(#)]`
-/

namespace A100368.P13326089455177623600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100367 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340374 (f1 j).toNat = 1) n)

end

end A100368.P13326089455177623600

namespace A100368

/-- `filter[A100367(n+1), A340374(#)]` -/
def P13326089455177623600.Spec : Prop :=
  ∀ n, P13326089455177623600.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P811181939556133161

`filter[A100367(n+1), A353627(#)]`
-/

namespace A100368.P811181939556133161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100367 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353627 (f1 j).toNat = 1) n)

end

end A100368.P811181939556133161

namespace A100368

/-- `filter[A100367(n+1), A353627(#)]` -/
def P811181939556133161.Spec : Prop :=
  ∀ n, P811181939556133161.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P2372323812479656603

`filter[A100367(n+1), A353670(#)]`
-/

namespace A100368.P2372323812479656603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100367 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A100368.P2372323812479656603

namespace A100368

/-- `filter[A100367(n+1), A353670(#)]` -/
def P2372323812479656603.Spec : Prop :=
  ∀ n, P2372323812479656603.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P9749688963367490333

`filter[A174164(n+1), A340371(#)]`
-/

namespace A100368.P9749688963367490333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A100368.P9749688963367490333

namespace A100368

/-- `filter[A174164(n+1), A340371(#)]` -/
def P9749688963367490333.Spec : Prop :=
  ∀ n, P9749688963367490333.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P4611604880291952971

`filter[A174164(n+1), A340374(#)]`
-/

namespace A100368.P4611604880291952971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340374 (f1 j).toNat = 1) n)

end

end A100368.P4611604880291952971

namespace A100368

/-- `filter[A174164(n+1), A340374(#)]` -/
def P4611604880291952971.Spec : Prop :=
  ∀ n, P4611604880291952971.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P6189262598802059486

`filter[A174164(n+1), A353670(#)]`
-/

namespace A100368.P6189262598802059486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174164 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A100368.P6189262598802059486

namespace A100368

/-- `filter[A174164(n+1), A353670(#)]` -/
def P6189262598802059486.Spec : Prop :=
  ∀ n, P6189262598802059486.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P14324374705610931328

`filter[A321193(n+1), A353670(#)]`
-/

namespace A100368.P14324374705610931328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321193 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A100368.P14324374705610931328

namespace A100368

/-- `filter[A321193(n+1), A353670(#)]` -/
def P14324374705610931328.Spec : Prop :=
  ∀ n, P14324374705610931328.a n = A100368 (n + 1)

end A100368

/-! ## A100368.P1914731988257585763

`filter[A360127(n+1), A353670(#)]`
-/

namespace A100368.P1914731988257585763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360127 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A100368.P1914731988257585763

namespace A100368

/-- `filter[A360127(n+1), A353670(#)]` -/
def P1914731988257585763.Spec : Prop :=
  ∀ n, P1914731988257585763.a n = A100368 (n + 1)

end A100368

/-!
# A100370: Primes in A099756, sorted.

The programs for A100370, there is no canonical definition to state claims against.
-/

/-! ## A100370.P14988040389695692357

`eq[A000111(A093057(n+1)), A003415(n)]`
-/

namespace A100370.P14988040389695692357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000111 (A093057 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100370.P14988040389695692357

/-! ## A100370.P17027710581135786846

`eq[A003415(n), A373671(A050873(n+1))]`
-/

namespace A100370.P17027710581135786846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373671 (A050873 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100370.P17027710581135786846

/-! ## A100370.P15930862398903738432

`eq[A175126(n), A373671(A050873(n+1))]`
-/

namespace A100370.P15930862398903738432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373671 (A050873 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100370.P15930862398903738432

/-! ## A100370.P8261218229126184363

`A000040(lt[A305008(3*n+1), n+1])`
-/

namespace A100370.P8261218229126184363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305008 (3 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A100370.P8261218229126184363

/-! ## A100370.P9596110555338837155

`eq[A032741(n), A069292(A164874(n+1))]`
-/

namespace A100370.P9596110555338837155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069292 (A164874 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A100370.P9596110555338837155

/-!
# A100371: a(n) = 2^phi(n) - 1 = A066781(n) - 1.

The programs for A100371, the canonical program `A100371.P1765266703165715938` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100371 has offset 1).

The definition of A100371 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A066781(n+1)-1` (program `A100371.P1765266703165715938`, by `A100371.P1765266703165715938.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100371.P1765266703165715938

`A066781(n+1)-1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A100371

/-- `A066781(n+1)-1` -/
def P1765266703165715938.Spec : Prop :=
  ∀ n, P1765266703165715938.a n = A100371 (n + 1)

theorem P1765266703165715938.correct : P1765266703165715938.Spec := by
  intro n
  simp only [A100371, Nat.add_sub_cancel]

end A100371

/-! ## A100371.P18201011126576084943

`2^A000010(n+1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A100371.P18201011126576084943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000010 (n + 1) : ℤ) - 1

end

end A100371.P18201011126576084943

namespace A100371

/-- `2^A000010(n+1)-1` -/
def P18201011126576084943.Spec : Prop :=
  ∀ n, P18201011126576084943.a n = (A100371 (n + 1) : ℚ)

end A100371

/-! ## A100371.P13462918864706578988

`∑{#}[n, C(A000010(n+1), #+1)]`
-/

namespace A100371.P13462918864706578988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (A000010 (n + 1)).toNat (k + 1)

end

end A100371.P13462918864706578988

namespace A100371

/-- `∑{#}[n, C(A000010(n+1), #+1)]` -/
def P13462918864706578988.Spec : Prop :=
  ∀ n, (P13462918864706578988.a n : ℤ) = A100371 (n + 1)

end A100371

/-! ## A100371.P11517985476794982456

`2^(n-∑{#}[n, 1-floor(1/gcd(n+1, #))]+1)-1`
-/

namespace A100371.P11517985476794982456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋) + 1 : ℤ) - 1

end

end A100371.P11517985476794982456

namespace A100371

/-- `2^(n-∑{#}[n, 1-floor(1/gcd(n+1, #))]+1)-1` -/
def P11517985476794982456.Spec : Prop :=
  ∀ n, P11517985476794982456.a n = (A100371 (n + 1) : ℚ)

end A100371

/-! ## A100371.P118909302420588497

`2^((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])-1`
-/

namespace A100371.P118909302420588497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) : ℝ) - 1

end

end A100371.P118909302420588497

namespace A100371

/-- `2^((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])-1` -/
def P118909302420588497.Spec : Prop :=
  ∀ n, P118909302420588497.a n = (A100371 (n + 1) : ℝ)

end A100371

/-! ## A100371.P3066263496278566246

`A243305(1+n)-2`
-/

namespace A100371.P3066263496278566246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243305 (1 + n) - 2

end

end A100371.P3066263496278566246

namespace A100371

/-- `A243305(1+n)-2` -/
def P3066263496278566246.Spec : Prop :=
  ∀ n, P3066263496278566246.a n = A100371 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3066263496278566246.correct : P3066263496278566246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100371] [A100371.P3066263496278566246.a, A100371.P1765266703165715938.a] [A066781, A066781.P13882244352398290553.a, A243305, A243305.P11485261021790212205.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A100371

/-! ## A100371.P12744697254701769015

`2^Δ[A002088(n)]-1`
-/

namespace A100371.P12744697254701769015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (f1 (n + 1) - f1 n : ℤ) - 1

end

end A100371.P12744697254701769015

namespace A100371

/-- `2^Δ[A002088(n)]-1` -/
def P12744697254701769015.Spec : Prop :=
  ∀ n, P12744697254701769015.a n = (A100371 (n + 1) : ℚ)

end A100371

/-! ## A100371.P11279280938808690536

`2^Δ[A005728(n)]-1`
-/

namespace A100371.P11279280938808690536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (f1 (n + 1) - f1 n : ℤ) - 1

end

end A100371.P11279280938808690536

namespace A100371

/-- `2^Δ[A005728(n)]-1` -/
def P11279280938808690536.Spec : Prop :=
  ∀ n, P11279280938808690536.a n = (A100371 (n + 1) : ℚ)

end A100371

/-! ## A100371.P16159171769824183020

`A286025(n-∑{#}[n, 1-floor(1/gcd(n+1, #))])`
-/

namespace A100371.P16159171769824183020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286025 ((n : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋)).toNat

end

end A100371.P16159171769824183020

namespace A100371

/-- `A286025(n-∑{#}[n, 1-floor(1/gcd(n+1, #))])` -/
def P16159171769824183020.Spec : Prop :=
  ∀ n, P16159171769824183020.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P6671851045162085792

`∑{#}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-1, A000079(#)]`
-/

namespace A100371.P6671851045162085792
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (SequenceMachineLib.roundAway (f1 n) + 1).toNat, A000079 k

end

end A100371.P6671851045162085792

namespace A100371

/-- `∑{#}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-1, A000079(#)]` -/
def P6671851045162085792.Spec : Prop :=
  ∀ n, P6671851045162085792.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P4211167586582770426

`A000225(Δ[A002088(n)])`
-/

namespace A100371.P4211167586582770426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (f1 (n + 1) - f1 n).toNat

end

end A100371.P4211167586582770426

namespace A100371

/-- `A000225(Δ[A002088(n)])` -/
def P4211167586582770426.Spec : Prop :=
  ∀ n, P4211167586582770426.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P17708649459675717243

`A126646(A109606(n+1))`
-/

namespace A100371.P17708649459675717243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (A109606 (n + 1)).toNat

end

end A100371.P17708649459675717243

namespace A100371

/-- `A126646(A109606(n+1))` -/
def P17708649459675717243.Spec : Prop :=
  ∀ n, P17708649459675717243.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P10655445806348999405

`A243071(A048848(n+1))`
-/

namespace A100371.P10655445806348999405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243071 (A048848 (n + 1)).toNat

end

end A100371.P10655445806348999405

namespace A100371

/-- `A243071(A048848(n+1))` -/
def P10655445806348999405.Spec : Prop :=
  ∀ n, P10655445806348999405.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P4987003134033374153

`A000079(Δ[A002088(n)])-1`
-/

namespace A100371.P4987003134033374153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (f1 (n + 1) - f1 n).toNat - 1

end

end A100371.P4987003134033374153

namespace A100371

/-- `A000079(Δ[A002088(n)])-1` -/
def P4987003134033374153.Spec : Prop :=
  ∀ n, P4987003134033374153.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P14561748104371315266

`A011782(A039649(n+1))-1`
-/

namespace A100371.P14561748104371315266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A039649 (n + 1)).toNat - 1

end

end A100371.P14561748104371315266

namespace A100371

/-- `A011782(A039649(n+1))-1` -/
def P14561748104371315266.Spec : Prop :=
  ∀ n, P14561748104371315266.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P16510339822664278354

`A017912(A140434(n+1))-1`
-/

namespace A100371.P16510339822664278354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017912 (A140434 (n + 1)).toNat - 1

end

end A100371.P16510339822664278354

namespace A100371

/-- `A017912(A140434(n+1))-1` -/
def P16510339822664278354.Spec : Prop :=
  ∀ n, P16510339822664278354.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P14643420884353218744

`A017979(A200905(n+1))-1`
-/

namespace A100371.P14643420884353218744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017979 (A200905 (n + 1)).toNat - 1

end

end A100371.P14643420884353218744

namespace A100371

/-- `A017979(A200905(n+1))-1` -/
def P14643420884353218744.Spec : Prop :=
  ∀ n, P14643420884353218744.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P241210749546947679

`A239678(A000010(n+1)+2)`
-/

namespace A100371.P241210749546947679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239678 (A000010 (n + 1) + 2).toNat

end

end A100371.P241210749546947679

namespace A100371

/-- `A239678(A000010(n+1)+2)` -/
def P241210749546947679.Spec : Prop :=
  ∀ n, P241210749546947679.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P9324814608857267781

`A243306(n+1)+A109606(n+1)`
-/

namespace A100371.P9324814608857267781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243306 (n + 1) + A109606 (n + 1)

end

end A100371.P9324814608857267781

namespace A100371

/-- `A243306(n+1)+A109606(n+1)` -/
def P9324814608857267781.Spec : Prop :=
  ∀ n, P9324814608857267781.a n = A100371 (n + 1)

end A100371

/-! ## A100371.P12379321411543218540

`A243307(n+1)-A039649(n+1)`
-/

namespace A100371.P12379321411543218540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243307 (n + 1) - A039649 (n + 1)

end

end A100371.P12379321411543218540

namespace A100371

/-- `A243307(n+1)-A039649(n+1)` -/
def P12379321411543218540.Spec : Prop :=
  ∀ n, P12379321411543218540.a n = A100371 (n + 1)

end A100371

/-!
# A100373: Lexicographically earliest increasing sequence of composite numbers such that the digits of a(n) do not appear in a(n-1).

The programs for A100373, there is no canonical definition to state claims against.
-/

/-! ## A100373.P17327423995251911198

`A337945(A255260(n+1)+1)`
-/

namespace A100373.P17327423995251911198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337945 (A255260 (n + 1) + 1).toNat

end

end A100373.P17327423995251911198

/-!
# A100374: Largest power of 2 dividing prime(n+1) - prime(n), the n-th consecutive prime difference.

The programs for A100374, the canonical program `A100374.P3644398539316585198` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100374 has offset 1).

The definition of A100374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100374.P3644398539316585198

`A006519(A001223(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100374

/-- `A006519(A001223(n+1))` -/
def P3644398539316585198.Spec : Prop :=
  ∀ n, P3644398539316585198.a n = A100374 (n + 1)

theorem P3644398539316585198.correct : P3644398539316585198.Spec := by
  intro n
  simp only [A100374, Nat.add_sub_cancel]

end A100374

/-! ## A100374.P14284305803707091161

`2^A007814(A001223(n+1))`
-/

namespace A100374.P14284305803707091161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A007814 (A001223 (n + 1)).toNat : ℤ)

end

end A100374.P14284305803707091161

namespace A100374

/-- `2^A007814(A001223(n+1))` -/
def P14284305803707091161.Spec : Prop :=
  ∀ n, P14284305803707091161.a n = (A100374 (n + 1) : ℚ)

end A100374

/-! ## A100374.P1048663941468162784

`gcd(64, A001223(n+1))`
-/

namespace A100374.P1048663941468162784
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 64 (A001223 (n + 1))

end

end A100374.P1048663941468162784

namespace A100374

/-- `gcd(64, A001223(n+1))` -/
def P1048663941468162784.Spec : Prop :=
  ∀ n, (P1048663941468162784.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P7766140464989700556

`gcd(Δ[Δ[A007504(n)]], 256)`
-/

namespace A100374.P7766140464989700556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) 256

end

end A100374.P7766140464989700556

namespace A100374

/-- `gcd(Δ[Δ[A007504(n)]], 256)` -/
def P7766140464989700556.Spec : Prop :=
  ∀ n, (P7766140464989700556.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P17481920299434334440

`A214546(A100803(n+1))`
-/

namespace A100374.P17481920299434334440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214546 (A100803 (n + 1)).toNat

end

end A100374.P17481920299434334440

namespace A100374

/-- `A214546(A100803(n+1))` -/
def P17481920299434334440.Spec : Prop :=
  ∀ n, P17481920299434334440.a n = A100374 (n + 1)

end A100374

/-! ## A100374.P12977265331855028888

`A308896(A076821(n+1))`
-/

namespace A100374.P12977265331855028888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308896 (A076821 (n + 1)).toNat

end

end A100374.P12977265331855028888

namespace A100374

/-- `A308896(A076821(n+1))` -/
def P12977265331855028888.Spec : Prop :=
  ∀ n, P12977265331855028888.a n = A100374 (n + 1)

end A100374

/-! ## A100374.P7471013004741794174

`A160467(2*A001223(n+1))`
-/

namespace A100374.P7471013004741794174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160467 (2 * A001223 (n + 1)).toNat

end

end A100374.P7471013004741794174

namespace A100374

/-- `A160467(2*A001223(n+1))` -/
def P7471013004741794174.Spec : Prop :=
  ∀ n, P7471013004741794174.a n = A100374 (n + 1)

end A100374

/-! ## A100374.P10551729897265222096

`A330086(2*A001223(n+1))`
-/

namespace A100374.P10551729897265222096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330086 (2 * A001223 (n + 1)).toNat

end

end A100374.P10551729897265222096

namespace A100374

/-- `A330086(2*A001223(n+1))` -/
def P10551729897265222096.Spec : Prop :=
  ∀ n, P10551729897265222096.a n = A100374 (n + 1)

end A100374

/-! ## A100374.P11651670647323976331

`gcd(A029930(n), A129701(n+1))`
-/

namespace A100374.P11651670647323976331
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A029930 n) (A129701 (n + 1))

end

end A100374.P11651670647323976331

namespace A100374

/-- `gcd(A029930(n), A129701(n+1))` -/
def P11651670647323976331.Spec : Prop :=
  ∀ n, (P11651670647323976331.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P17210201568560465018

`gcd(A062383(n), A291463(n+1))`
-/

namespace A100374.P17210201568560465018
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062383 n) (A291463 (n + 1))

end

end A100374.P17210201568560465018

namespace A100374

/-- `gcd(A062383(n), A291463(n+1))` -/
def P17210201568560465018.Spec : Prop :=
  ∀ n, (P17210201568560465018.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P7799372148031229580

`A001223(n+1)/A100375(n+1)`
-/

namespace A100374.P7799372148031229580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001223 (n + 1) : ℚ) / (A100375 (n + 1) : ℚ)

end

end A100374.P7799372148031229580

namespace A100374

/-- `A001223(n+1)/A100375(n+1)` -/
def P7799372148031229580.Spec : Prop :=
  ∀ n, P7799372148031229580.a n = (A100374 (n + 1) : ℚ)

end A100374

/-! ## A100374.P4162466178971117193

`A001223(n+1)/A000265(2*A001223(n+1))`
-/

namespace A100374.P4162466178971117193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001223 (n + 1) : ℚ) / (A000265 (2 * A001223 (n + 1)).toNat : ℚ)

end

end A100374.P4162466178971117193

namespace A100374

/-- `A001223(n+1)/A000265(2*A001223(n+1))` -/
def P4162466178971117193.Spec : Prop :=
  ∀ n, P4162466178971117193.a n = (A100374 (n + 1) : ℚ)

end A100374

/-! ## A100374.P14144739610516041680

`2^val(Δ[A000040(n+1)], 2)`
-/

namespace A100374.P14144739610516041680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A100374.P14144739610516041680

namespace A100374

/-- `2^val(Δ[A000040(n+1)], 2)` -/
def P14144739610516041680.Spec : Prop :=
  ∀ n, (P14144739610516041680.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P7887495515884398430

`A028233(A054541(n+2))`
-/

namespace A100374.P7887495515884398430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (A054541 (n + 2)).toNat

end

end A100374.P7887495515884398430

namespace A100374

/-- `A028233(A054541(n+2))` -/
def P7887495515884398430.Spec : Prop :=
  ∀ n, P7887495515884398430.a n = A100374 (n + 1)

end A100374

/-! ## A100374.P2995166891556804225

`gcd(A034583(n), A291463(n+1))`
-/

namespace A100374.P2995166891556804225
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034583 n) (A291463 (n + 1))

end

end A100374.P2995166891556804225

namespace A100374

/-- `gcd(A034583(n), A291463(n+1))` -/
def P2995166891556804225.Spec : Prop :=
  ∀ n, (P2995166891556804225.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P15988734263905421553

`gcd(A112591(n+1), A181662(n))`
-/

namespace A100374.P15988734263905421553
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112591 (n + 1)) (A181662 n)

end

end A100374.P15988734263905421553

namespace A100374

/-- `gcd(A112591(n+1), A181662(n))` -/
def P15988734263905421553.Spec : Prop :=
  ∀ n, (P15988734263905421553.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P2687310888338750913

`A092505(A392034(n+1))`
-/

namespace A100374.P2687310888338750913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092505 (A392034 (n + 1)).toNat

end

end A100374.P2687310888338750913

namespace A100374

/-- `A092505(A392034(n+1))` -/
def P2687310888338750913.Spec : Prop :=
  ∀ n, P2687310888338750913.a n = A100374 (n + 1)

end A100374

/-! ## A100374.P8532277577093455032

`gcd(A112591(n+1), A127226(n))`
-/

namespace A100374.P8532277577093455032
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112591 (n + 1)) (A127226 n)

end

end A100374.P8532277577093455032

namespace A100374

/-- `gcd(A112591(n+1), A127226(n))` -/
def P8532277577093455032.Spec : Prop :=
  ∀ n, (P8532277577093455032.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P17751216354722842178

`gcd(A112591(n+1), A120777(n))`
-/

namespace A100374.P17751216354722842178
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112591 (n + 1)) (A120777 n)

end

end A100374.P17751216354722842178

namespace A100374

/-- `gcd(A112591(n+1), A120777(n))` -/
def P17751216354722842178.Spec : Prop :=
  ∀ n, (P17751216354722842178.a n : ℤ) = A100374 (n + 1)

end A100374

/-! ## A100374.P16615913947205357626

`gcd(A009117(n), A112591(n+1))`
-/

namespace A100374.P16615913947205357626
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A009117 n) (A112591 (n + 1))

end

end A100374.P16615913947205357626

namespace A100374

/-- `gcd(A009117(n), A112591(n+1))` -/
def P16615913947205357626.Spec : Prop :=
  ∀ n, (P16615913947205357626.a n : ℤ) = A100374 (n + 1)

end A100374

/-!
# A100375: a(n) is the n-th consecutive prime difference divided by the largest power of 2 which divides it.

The programs for A100375, the canonical program `A100375.P7290689656260670325` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100375 has offset 1).

The definition of A100375 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100375.P7290689656260670325

`A001223(n+1)/A006519(A001223(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100375

/-- `A001223(n+1)/A006519(A001223(n+1))` -/
def P7290689656260670325.Spec : Prop :=
  ∀ n, P7290689656260670325.a n = (A100375 (n + 1) : ℚ)

end A100375

/-! ## A100375.P16506370921018273796

`A000265(A001223(1+n))`
-/

namespace A100375.P16506370921018273796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A001223 (1 + n)).toNat

end

end A100375.P16506370921018273796

namespace A100375

/-- `A000265(A001223(1+n))` -/
def P16506370921018273796.Spec : Prop :=
  ∀ n, P16506370921018273796.a n = A100375 (n + 1)

end A100375

/-! ## A100375.P626367380390950230

`A028234(A001223(n+1))`
-/

namespace A100375.P626367380390950230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (A001223 (n + 1)).toNat

end

end A100375.P626367380390950230

namespace A100375

/-- `A028234(A001223(n+1))` -/
def P626367380390950230.Spec : Prop :=
  ∀ n, P626367380390950230.a n = A100375 (n + 1)

end A100375

/-! ## A100375.P9465175580758381521

`A086767(A046933(n+1))`
-/

namespace A100375.P9465175580758381521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086767 (A046933 (n + 1)).toNat

end

end A100375.P9465175580758381521

namespace A100375

/-- `A086767(A046933(n+1))` -/
def P9465175580758381521.Spec : Prop :=
  ∀ n, P9465175580758381521.a n = A100375 (n + 1)

end A100375

/-! ## A100375.P737284436600977270

`A127197(A082910(n+1))`
-/

namespace A100375.P737284436600977270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127197 (A082910 (n + 1)).toNat

end

end A100375.P737284436600977270

namespace A100375

/-- `A127197(A082910(n+1))` -/
def P737284436600977270.Spec : Prop :=
  ∀ n, P737284436600977270.a n = A100375 (n + 1)

end A100375

/-! ## A100375.P16054610710922305638

`A001223(n+1)/A100374(n+1)`
-/

namespace A100375.P16054610710922305638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001223 (n + 1) : ℚ) / (A100374 (n + 1) : ℚ)

end

end A100375.P16054610710922305638

namespace A100375

/-- `A001223(n+1)/A100374(n+1)` -/
def P16054610710922305638.Spec : Prop :=
  ∀ n, P16054610710922305638.a n = (A100375 (n + 1) : ℚ)

end A100375

/-! ## A100375.P6291174832477202263

`A093803(Δ[A000040(n+1)])`
-/

namespace A100375.P6291174832477202263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093803 (f1 (n + 1) - f1 n).toNat

end

end A100375.P6291174832477202263

namespace A100375

/-- `A093803(Δ[A000040(n+1)])` -/
def P6291174832477202263.Spec : Prop :=
  ∀ n, P6291174832477202263.a n = A100375 (n + 1)

end A100375

/-! ## A100375.P15080560260393620786

`A139391(Δ[A000040(n+1)])`
-/

namespace A100375.P15080560260393620786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139391 (f1 (n + 1) - f1 n).toNat

end

end A100375.P15080560260393620786

namespace A100375

/-- `A139391(Δ[A000040(n+1)])` -/
def P15080560260393620786.Spec : Prop :=
  ∀ n, P15080560260393620786.a n = A100375 (n + 1)

end A100375

/-! ## A100375.P4965959999645886009

`gcd(A061215(n+1), A392034(n+1))`
-/

namespace A100375.P4965959999645886009
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A061215 (n + 1)) (A392034 (n + 1))

end

end A100375.P4965959999645886009

namespace A100375

/-- `gcd(A061215(n+1), A392034(n+1))` -/
def P4965959999645886009.Spec : Prop :=
  ∀ n, (P4965959999645886009.a n : ℤ) = A100375 (n + 1)

end A100375

/-! ## A100375.P3026397007507335985

`gcd(A173424(n), A291463(n+1))`
-/

namespace A100375.P3026397007507335985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A173424 n) (A291463 (n + 1))

end

end A100375.P3026397007507335985

namespace A100375

/-- `gcd(A173424(n), A291463(n+1))` -/
def P3026397007507335985.Spec : Prop :=
  ∀ n, (P3026397007507335985.a n : ℤ) = A100375 (n + 1)

end A100375

/-! ## A100375.P5575809958643361183

`gcd(A001223(n+1), A331519(n))`
-/

namespace A100375.P5575809958643361183
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001223 (n + 1)) (A331519 n)

end

end A100375.P5575809958643361183

namespace A100375

/-- `gcd(A001223(n+1), A331519(n))` -/
def P5575809958643361183.Spec : Prop :=
  ∀ n, (P5575809958643361183.a n : ℤ) = A100375 (n + 1)

end A100375

/-! ## A100375.P8098557218855359893

`gcd(A001223(n+1), A224085(n))`
-/

namespace A100375.P8098557218855359893
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001223 (n + 1)) (A224085 n)

end

end A100375.P8098557218855359893

namespace A100375

/-- `gcd(A001223(n+1), A224085(n))` -/
def P8098557218855359893.Spec : Prop :=
  ∀ n, (P8098557218855359893.a n : ℤ) = A100375 (n + 1)

end A100375

/-! ## A100375.P2398684057026841302

`gcd(A001223(n+1), A095987(n))`
-/

namespace A100375.P2398684057026841302
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001223 (n + 1)) (A095987 n)

end

end A100375.P2398684057026841302

namespace A100375

/-- `gcd(A001223(n+1), A095987(n))` -/
def P2398684057026841302.Spec : Prop :=
  ∀ n, (P2398684057026841302.a n : ℤ) = A100375 (n + 1)

end A100375

/-! ## A100375.P6365977742345654650

`A366519(A048852(n+1))`
-/

namespace A100375.P6365977742345654650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366519 (A048852 (n + 1)).toNat

end

end A100375.P6365977742345654650

namespace A100375

/-- `A366519(A048852(n+1))` -/
def P6365977742345654650.Spec : Prop :=
  ∀ n, P6365977742345654650.a n = A100375 (n + 1)

end A100375

/-! ## A100375.P15677785773223951600

`A366520(A291463(n+1))`
-/

namespace A100375.P15677785773223951600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366520 (A291463 (n + 1)).toNat

end

end A100375.P15677785773223951600

namespace A100375

/-- `A366520(A291463(n+1))` -/
def P15677785773223951600.Spec : Prop :=
  ∀ n, P15677785773223951600.a n = A100375 (n + 1)

end A100375

/-! ## A100375.P11895031570106213358

`gcd(A133221(n), A291463(n+1))`
-/

namespace A100375.P11895031570106213358
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A133221 n) (A291463 (n + 1))

end

end A100375.P11895031570106213358

namespace A100375

/-- `gcd(A133221(n), A291463(n+1))` -/
def P11895031570106213358.Spec : Prop :=
  ∀ n, (P11895031570106213358.a n : ℤ) = A100375 (n + 1)

end A100375

/-! ## A100375.P5227038569858226116

`gcd(A001223(n+1), A055634(n))`
-/

namespace A100375.P5227038569858226116
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001223 (n + 1)) (A055634 n)

end

end A100375.P5227038569858226116

namespace A100375

/-- `gcd(A001223(n+1), A055634(n))` -/
def P5227038569858226116.Spec : Prop :=
  ∀ n, (P5227038569858226116.a n : ℤ) = A100375 (n + 1)

end A100375

/-! ## A100375.P7647510415854334158

`gcd(A060696(n), A392034(n+1))`
-/

namespace A100375.P7647510415854334158
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060696 n) (A392034 (n + 1))

end

end A100375.P7647510415854334158

namespace A100375

/-- `gcd(A060696(n), A392034(n+1))` -/
def P7647510415854334158.Spec : Prop :=
  ∀ n, (P7647510415854334158.a n : ℤ) = A100375 (n + 1)

end A100375

/-!
# A100376: a(n) is the largest number x such that for m=n to n+x-1, A006530(m) increases.

The programs for A100376, the canonical program `A100376.P793315732072041826` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100376 has offset 2).

The definition of A100376 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100376.P2697083913646808770

`A079748(2+n)+1`
-/

namespace A100376.P2697083913646808770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079748 (2 + n) + 1

end

end A100376.P2697083913646808770

namespace A100376

/-- `A079748(2+n)+1` -/
def P2697083913646808770.Spec : Prop :=
  ∀ n, P2697083913646808770.a n = A100376 (n + 2)

end A100376

/-! ## A100376.P793315732072041826

`A070087(∑[1-A087429(n+1)]+1)-(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100376

/-- `A070087(∑[1-A087429(n+1)]+1)-(n+1)` -/
def P793315732072041826.Spec : Prop :=
  ∀ n, P793315732072041826.a n = A100376 (n + 2)

theorem P793315732072041826.correct : P793315732072041826.Spec := by
  intro n
  simp only [A100376, Nat.add_sub_cancel]

end A100376

/-! ## A100376.P6884444542048982678

`gcd(A014886(n+1), A376307(A135137(n+1)))`
-/

namespace A100376.P6884444542048982678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014886 (n + 1)) (A376307 (A135137 (n + 1)).toNat)

end

end A100376.P6884444542048982678

namespace A100376

/-- `gcd(A014886(n+1), A376307(A135137(n+1)))` -/
def P6884444542048982678.Spec : Prop :=
  ∀ n, (P6884444542048982678.a n : ℤ) = A100376 (n + 2)

end A100376

/-! ## A100376.P17773708056852804839

`gcd(A006015(A001676(n+1)), A277012(n))`
-/

namespace A100376.P17773708056852804839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006015 (A001676 (n + 1)).toNat) (A277012 n)

end

end A100376.P17773708056852804839

namespace A100376

/-- `gcd(A006015(A001676(n+1)), A277012(n))` -/
def P17773708056852804839.Spec : Prop :=
  ∀ n, (P17773708056852804839.a n : ℤ) = A100376 (n + 2)

end A100376

/-! ## A100376.P12888282170404136153

`gcd(A139614(n), A343180(A318228(n+1)))`
-/

namespace A100376.P12888282170404136153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A139614 n) (A343180 (A318228 (n + 1)).toNat)

end

end A100376.P12888282170404136153

namespace A100376

/-- `gcd(A139614(n), A343180(A318228(n+1)))` -/
def P12888282170404136153.Spec : Prop :=
  ∀ n, (P12888282170404136153.a n : ℤ) = A100376 (n + 2)

end A100376

/-!
# A100377: Number of prime numbers >= P(n)# and < P(n+1)# where P(i)=i-th prime, P(i)#=i-th primorial.

The programs for A100377, there is no canonical definition to state claims against.
-/

/-! ## A100377.P8868589437022442960

`floor(A072236(n+1)+acot(n))`
-/

namespace A100377.P8868589437022442960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A072236 (n + 1) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A100377.P8868589437022442960

/-! ## A100377.P8851936885109508627

`Δ[A000849(n+1)]+floor(acot(n))`
-/

namespace A100377.P8851936885109508627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A100377.P8851936885109508627

/-! ## A100377.P11938738741293960935

`A072236((n+1)%a(n-1))` with `a(0)=3`
-/

namespace A100377.P11938738741293960935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A072236 (Int.tmod (n + 1 : ℤ) (a (n - 1))).toNat

end

end A100377.P11938738741293960935

/-! ## A100377.P821606459726433052

`Δ[A000849(comp[(n+1)*Δ[n^3]])]`
-/

namespace A100377.P821606459726433052
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000849 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100377.P821606459726433052

/-! ## A100377.P5407601639000113129

`A072236(n+1)+A000007(n)`
-/

namespace A100377.P5407601639000113129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072236 (n + 1) + A000007 n

end

end A100377.P5407601639000113129

/-!
# A100380: a(n) = least k such that prime(n) + A002110(k) is prime.

The programs for A100380, there is no canonical definition to state claims against.
-/

/-! ## A100380.P245854558455631190

`A001221(A092793(n+2)-A000040(n+1))`
-/

namespace A100380.P245854558455631190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A092793 (n + 2) - A000040 (n + 1)).toNat

end

end A100380.P245854558455631190

/-! ## A100380.P16544920683314006003

`A001222(A092793(n+2)-A000040(n+1))`
-/

namespace A100380.P16544920683314006003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A092793 (n + 2) - A000040 (n + 1)).toNat

end

end A100380.P16544920683314006003

/-! ## A100380.P8832033558104162722

`A120891(A290555(n))`
-/

namespace A100380.P8832033558104162722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120891 (A290555 n).toNat

end

end A100380.P8832033558104162722

/-! ## A100380.P18096258770374208056

`A257089(A061479(n+1))`
-/

namespace A100380.P18096258770374208056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257089 (A061479 (n + 1)).toNat

end

end A100380.P18096258770374208056

/-! ## A100380.P3092288460281567140

`A328892(A348799(n+1))`
-/

namespace A100380.P3092288460281567140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328892 (A348799 (n + 1)).toNat

end

end A100380.P3092288460281567140

/-!
# A100381: a(n) = 2^n*binomial(n,2).

The programs for A100381, the canonical program `A100381.P11000662029855507408` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100381 has offset 0).

The definition of A100381 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n*C(n, 2)` (program `A100381.P11000662029855507408`, by `A100381.P11000662029855507408.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100381.P11000662029855507408

`2^n*C(n, 2)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100381

/-- `2^n*C(n, 2)` -/
def P11000662029855507408.Spec : Prop :=
  ∀ n, (P11000662029855507408.a n : ℤ) = A100381 n

theorem P11000662029855507408.correct : P11000662029855507408.Spec := by
  intro n
  simp only [A100381]

end A100381

/-! ## A100381.P15258559399801255377

`2*A001815(n)`
-/

namespace A100381.P15258559399801255377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001815 n

end

end A100381.P15258559399801255377

namespace A100381

/-- `2*A001815(n)` -/
def P15258559399801255377.Spec : Prop :=
  ∀ n, P15258559399801255377.a n = A100381 n

end A100381

/-! ## A100381.P7838257080945720282

`ogf(4x^2/(1-6x+12x^2-8x^3))`
-/

namespace A100381.P7838257080945720282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4] [1, -6, 12, -8] n

end

end A100381.P7838257080945720282

namespace A100381

/-- `ogf(4x^2/(1-6x+12x^2-8x^3))` -/
def P7838257080945720282.Spec : Prop :=
  ∀ n, P7838257080945720282.a n = A100381 n

/-- Found by the tactic `generating_function`. -/
theorem P7838257080945720282.correct : P7838257080945720282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100381, Nat.add_sub_cancel, A100381.P7838257080945720282.a, A100381.P11000662029855507408.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A100381

/-! ## A100381.P9384559987602520607

`C(n, 2)/2^-n`
-/

namespace A100381.P9384559987602520607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A100381.P9384559987602520607

namespace A100381

/-- `C(n, 2)/2^-n` -/
def P9384559987602520607.Spec : Prop :=
  ∀ n, P9384559987602520607.a n = (A100381 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9384559987602520607.correct : P9384559987602520607.Spec := by
  sequence_tactic Tactics.offset_window_closers [A100381] [A100381.P9384559987602520607.a, A100381.P11000662029855507408.a] []

end A100381

/-! ## A100381.P15587709638786228528

`2^n*(∑[n]-n)`
-/

namespace A100381.P15587709638786228528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ))

end

end A100381.P15587709638786228528

namespace A100381

/-- `2^n*(∑[n]-n)` -/
def P15587709638786228528.Spec : Prop :=
  ∀ n, P15587709638786228528.a n = A100381 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15587709638786228528.correct : P15587709638786228528.Spec := by
  sequence_tactic Tactics.keepers_merged [A100381] [A100381.P15587709638786228528.f1, A100381.P15587709638786228528.a, A100381.P11000662029855507408.a] []

end A100381

/-! ## A100381.P1743060685705683080

`∑{#}[n-1, #*2^n]`
-/

namespace A100381.P1743060685705683080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k * 2 ^ n

end

end A100381.P1743060685705683080

namespace A100381

/-- `∑{#}[n-1, #*2^n]` -/
def P1743060685705683080.Spec : Prop :=
  ∀ n, (P1743060685705683080.a n : ℤ) = A100381 n

end A100381

/-! ## A100381.P11335160541771125961

`A048504(n)-(n+1)`
-/

namespace A100381.P11335160541771125961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048504 n - (n + 1 : ℤ)

end

end A100381.P11335160541771125961

namespace A100381

/-- `A048504(n)-(n+1)` -/
def P11335160541771125961.Spec : Prop :=
  ∀ n, P11335160541771125961.a n = A100381 n

end A100381

/-! ## A100381.P17471317581763947953

`A052481(n)-2^n`
-/

namespace A100381.P17471317581763947953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052481 n - (2 ^ n : ℤ)

end

end A100381.P17471317581763947953

namespace A100381

/-- `A052481(n)-2^n` -/
def P17471317581763947953.Spec : Prop :=
  ∀ n, P17471317581763947953.a n = A100381 n

/-- Found by the tactic `unfold_references`. -/
theorem P17471317581763947953.correct : P17471317581763947953.Spec := by
  intro n
  simp only [A100381, Nat.add_sub_cancel, A100381.P17471317581763947953.a, A100381.P11000662029855507408.a, A052481, A052481.P12009171480250880183.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100381

/-! ## A100381.P14709834997893693758

`abs((1-n)*A118442(n))`
-/

namespace A100381.P14709834997893693758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(1 - (n : ℤ)) * A118442 n|

end

end A100381.P14709834997893693758

namespace A100381

/-- `abs((1-n)*A118442(n))` -/
def P14709834997893693758.Spec : Prop :=
  ∀ n, P14709834997893693758.a n = A100381 n

end A100381

/-! ## A100381.P16775235796001992887

`abs(n/2*A159964(n))`
-/

namespace A100381.P16775235796001992887
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(n : ℚ) / 2 * (A159964 n : ℚ)|

end

end A100381.P16775235796001992887

namespace A100381

/-- `abs(n/2*A159964(n))` -/
def P16775235796001992887.Spec : Prop :=
  ∀ n, P16775235796001992887.a n = (A100381 n : ℚ)

end A100381

/-! ## A100381.P15018311265436633066

`∑[(n-1)*A129953(n)]`
-/

namespace A100381.P15018311265436633066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A129953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100381.P15018311265436633066

namespace A100381

/-- `∑[(n-1)*A129953(n)]` -/
def P15018311265436633066.Spec : Prop :=
  ∀ n, P15018311265436633066.a n = A100381 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15018311265436633066.correct : P15018311265436633066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100381] [A100381.P15018311265436633066.f1, A100381.P15018311265436633066.a, A100381.P11000662029855507408.a] [A129953, A129953.P2036751280986642059.a, A129952, A129952.P17553488655830504930.a]

end A100381

/-! ## A100381.P699334064688701195

`∑[(n+2)*A139756(n)]`
-/

namespace A100381.P699334064688701195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A139756 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100381.P699334064688701195

namespace A100381

/-- `∑[(n+2)*A139756(n)]` -/
def P699334064688701195.Spec : Prop :=
  ∀ n, P699334064688701195.a n = A100381 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P699334064688701195.correct : P699334064688701195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100381] [A100381.P699334064688701195.f1, A100381.P699334064688701195.a, A100381.P11000662029855507408.a] [A139756, A139756.P3003362342514748727.a]

end A100381

/-! ## A100381.P4726093528132231462

`A178987(n+1)+2^n`
-/

namespace A100381.P4726093528132231462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178987 (n + 1) + (2 ^ n : ℤ)

end

end A100381.P4726093528132231462

namespace A100381

/-- `A178987(n+1)+2^n` -/
def P4726093528132231462.Spec : Prop :=
  ∀ n, P4726093528132231462.a n = A100381 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4726093528132231462.correct : P4726093528132231462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100381] [A100381.P4726093528132231462.a, A100381.P11000662029855507408.a] [A178987, A178987.P12516379404190588547.a]

end A100381

/-! ## A100381.P6874319180386249961

`abs((1-n)*A085750(n+1))`
-/

namespace A100381.P6874319180386249961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(1 - (n : ℤ)) * A085750 (n + 1)|

end

end A100381.P6874319180386249961

namespace A100381

/-- `abs((1-n)*A085750(n+1))` -/
def P6874319180386249961.Spec : Prop :=
  ∀ n, P6874319180386249961.a n = A100381 n

end A100381

/-! ## A100381.P7068237981617569296

`a(n-1)+A058922(n)+a(n-1)` with `a(0)=0`
-/

namespace A100381.P7068237981617569296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (A058922 n + a (n - 1))

end

end A100381.P7068237981617569296

namespace A100381

/-- `a(n-1)+A058922(n)+a(n-1)` -/
def P7068237981617569296.Spec : Prop :=
  ∀ n, P7068237981617569296.a n = A100381 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7068237981617569296.correct : P7068237981617569296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100381] [A100381.P7068237981617569296.a, A100381.P11000662029855507408.a] [A058922, A058922.P3560394704057486784.a]

end A100381

/-! ## A100381.P4846911621541260435

`A330592(A004277(n))`
-/

namespace A100381.P4846911621541260435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330592 (A004277 n).toNat

end

end A100381.P4846911621541260435

namespace A100381

/-- `A330592(A004277(n))` -/
def P4846911621541260435.Spec : Prop :=
  ∀ n, P4846911621541260435.a n = A100381 n

end A100381

/-! ## A100381.P16999089258187288853

`A048482(n)-A002064(n)`
-/

namespace A100381.P16999089258187288853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048482 n - A002064 n

end

end A100381.P16999089258187288853

namespace A100381

/-- `A048482(n)-A002064(n)` -/
def P16999089258187288853.Spec : Prop :=
  ∀ n, P16999089258187288853.a n = A100381 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16999089258187288853.correct : P16999089258187288853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100381] [A100381.P16999089258187288853.a, A100381.P11000662029855507408.a] [A002064, A002064.P16424863031535762998.a, A048482, A048482.P12325578775991912642.a]

end A100381

/-! ## A100381.P21493884994875739

`A084857(n)-A001788(n)`
-/

namespace A100381.P21493884994875739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084857 n - A001788 n

end

end A100381.P21493884994875739

namespace A100381

/-- `A084857(n)-A001788(n)` -/
def P21493884994875739.Spec : Prop :=
  ∀ n, P21493884994875739.a n = A100381 n

end A100381

/-! ## A100381.P204425381325819198

`A100312(n)-A130129(n)`
-/

namespace A100381.P204425381325819198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100312 n - A130129 n

end

end A100381.P204425381325819198

namespace A100381

/-- `A100312(n)-A130129(n)` -/
def P204425381325819198.Spec : Prop :=
  ∀ n, P204425381325819198.a n = A100381 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P204425381325819198.correct : P204425381325819198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100381] [A100381.P204425381325819198.a, A100381.P11000662029855507408.a] [A100312, A100312.P4930628716042739121.f1, A100312.P4930628716042739121.a, A130129, A130129.P11653450629785786375.a]

end A100381

/-! ## A100381.P1458285942162258436

`lcm(A001787(n), A097064(n))`
-/

namespace A100381.P1458285942162258436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001787 n) (A097064 n)

end

end A100381.P1458285942162258436

namespace A100381

/-- `lcm(A001787(n), A097064(n))` -/
def P1458285942162258436.Spec : Prop :=
  ∀ n, (P1458285942162258436.a n : ℤ) = A100381 n

end A100381

/-!
# A100382: Record values of A062700.

The programs for A100382, there is no canonical definition to state claims against.
-/

/-! ## A100382.P6736118450663177520

`record[A062700(1+n)]`
-/

namespace A100382.P6736118450663177520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062700 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100382.P6736118450663177520

/-! ## A100382.P5155702601209418458

`record[A062700(A008619(n))-n%2]`
-/

namespace A100382.P5155702601209418458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062700 (A008619 n).toNat - ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100382.P5155702601209418458

/-! ## A100382.P9349048089127103946

`record[A390815(n+1)]`
-/

namespace A100382.P9349048089127103946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390815 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100382.P9349048089127103946

/-! ## A100382.P4238155212940902927

`record[p?[A152677(n+1)]]`
-/

namespace A100382.P4238155212940902927
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152677 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100382.P4238155212940902927

/-! ## A100382.P783544725272807910

`filter[A023195(n+1), A196368(#)]`
-/

namespace A100382.P783544725272807910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023195 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A196368 (f1 j).toNat = 1) n)

end

end A100382.P783544725272807910

/-!
# A100384: a(n) = the smallest number x >= 2 such that for m = x to x + n - 1, A006530(m) increases.

The programs for A100384, there is no canonical definition to state claims against.
-/

/-! ## A100384.P10910826027317594769

`A051801(2*A324954(n))`
-/

namespace A100384.P10910826027317594769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051801 (2 * A324954 n).toNat

end

end A100384.P10910826027317594769

/-! ## A100384.P14354706915536112407

`∏{d}[A335602(n), A161768(#)]`
-/

namespace A100384.P14354706915536112407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335602 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A161768 d

end

end A100384.P14354706915536112407

/-!
# A100385: a(n) is the least number x >= 2 such that for m=x to x+n-1, A006530(m) decreases.

The programs for A100385, there is no canonical definition to state claims against.
-/

/-! ## A100385.P670114551511747949

`A151574(A075272(n)-1)+1`
-/

namespace A100385.P670114551511747949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151574 (A075272 n - 1).toNat + 1

end

end A100385.P670114551511747949

/-!
# A100387: a(n) is the largest number x such that for m=n to n+x-1, A006530(m) decreases.

The programs for A100387, the canonical program `A100387.P11346560181924153831` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100387 has offset 2).

The definition of A100387 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 104 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100387.P11346560181924153831

`A070089(∑[A087429(n+1)]+1)-(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A100387

/-- `A070089(∑[A087429(n+1)]+1)-(n+1)` -/
def P11346560181924153831.Spec : Prop :=
  ∀ n, P11346560181924153831.a n = A100387 (n + 2)

theorem P11346560181924153831.correct : P11346560181924153831.Spec := by
  intro n
  simp only [A100387, Nat.add_sub_cancel]

end A100387

/-! ## A100387.P7738337719007816822

`gcd(n+9, A061579(A167040(n)))`
-/

namespace A100387.P7738337719007816822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 9 : ℤ) (A061579 (A167040 n).toNat)

end

end A100387.P7738337719007816822

namespace A100387

/-- `gcd(n+9, A061579(A167040(n)))` -/
def P7738337719007816822.Spec : Prop :=
  ∀ n, (P7738337719007816822.a n : ℤ) = A100387 (n + 2)

end A100387

/-! ## A100387.P4304825058844161374

`gcd(3*(n+1), A059292(A066094(n)))`
-/

namespace A100387.P4304825058844161374
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (3 * (n + 1) : ℤ) (A059292 (A066094 n).toNat)

end

end A100387.P4304825058844161374

namespace A100387

/-- `gcd(3*(n+1), A059292(A066094(n)))` -/
def P4304825058844161374.Spec : Prop :=
  ∀ n, (P4304825058844161374.a n : ℤ) = A100387 (n + 2)

end A100387

/-! ## A100387.P12757731733838408069

`gcd(A014085(A045912(n)), A080723(n))`
-/

namespace A100387.P12757731733838408069
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014085 (A045912 n).toNat) (A080723 n)

end

end A100387.P12757731733838408069

namespace A100387

/-- `gcd(A014085(A045912(n)), A080723(n))` -/
def P12757731733838408069.Spec : Prop :=
  ∀ n, (P12757731733838408069.a n : ℤ) = A100387 (n + 2)

end A100387

/-! ## A100387.P12436871001706436507

`gcd(A061579(A167040(n)), A080727(n))`
-/

namespace A100387.P12436871001706436507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A061579 (A167040 n).toNat) (A080727 n)

end

end A100387.P12436871001706436507

namespace A100387

/-- `gcd(A061579(A167040(n)), A080727(n))` -/
def P12436871001706436507.Spec : Prop :=
  ∀ n, (P12436871001706436507.a n : ℤ) = A100387 (n + 2)

end A100387

/-!
# A100388: a(n) = Bell(n) + Fibonacci(n).

The programs for A100388, the canonical program `A100388.P3433262729925208208` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100388 has offset 0).

The definition of A100388 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000110(n)+A000045(n)` (program `A100388.P3433262729925208208`, by `A100388.P3433262729925208208.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100388.P11620858605352803645

`A000045(n)+A000110(n)`
-/

namespace A100388.P11620858605352803645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + A000110 n

end

end A100388.P11620858605352803645

namespace A100388

/-- `A000045(n)+A000110(n)` -/
def P11620858605352803645.Spec : Prop :=
  ∀ n, P11620858605352803645.a n = A100388 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11620858605352803645.correct : P11620858605352803645.Spec := by
  intro n
  simp only [A100388, Nat.add_sub_cancel, A100388.P11620858605352803645.a, A100388.P3433262729925208208.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A100388

/-! ## A100388.P3433262729925208208

`A000110(n)+A000045(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A100388

/-- `A000110(n)+A000045(n)` -/
def P3433262729925208208.Spec : Prop :=
  ∀ n, P3433262729925208208.a n = A100388 n

theorem P3433262729925208208.correct : P3433262729925208208.Spec := by
  intro n
  simp only [A100388]

end A100388

/-! ## A100388.P13241707752201637711

`A000110(n)+((1+sqrt(5))^n-(1-sqrt(5))^n)/(2^n*sqrt(5))`
-/

namespace A100388.P13241707752201637711
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000110 n : ℝ) + ((1 + Real.sqrt (5 : ℝ)) ^ n - (1 - Real.sqrt (5 : ℝ)) ^ n) / ((2 ^ n : ℝ) * Real.sqrt (5 : ℝ))

end

end A100388.P13241707752201637711

namespace A100388

/-- `A000110(n)+((1+sqrt(5))^n-(1-sqrt(5))^n)/(2^n*sqrt(5))` -/
def P13241707752201637711.Spec : Prop :=
  ∀ n, P13241707752201637711.a n = (A100388 n : ℝ)

end A100388

/-! ## A100388.P205097666959071309

`A000045(n)+abs(A292935(n))`
-/

namespace A100388.P205097666959071309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + |A292935 n|

end

end A100388.P205097666959071309

namespace A100388

/-- `A000045(n)+abs(A292935(n))` -/
def P205097666959071309.Spec : Prop :=
  ∀ n, P205097666959071309.a n = A100388 n

end A100388

/-! ## A100388.P15161313497055702978

`A011971(∑[n])+A000045(n)`
-/

namespace A100388.P15161313497055702978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (∑ j ∈ Finset.range (n + 1), f1 j) + A000045 n

end

end A100388.P15161313497055702978

namespace A100388

/-- `A011971(∑[n])+A000045(n)` -/
def P15161313497055702978.Spec : Prop :=
  ∀ n, P15161313497055702978.a n = A100388 n

end A100388

/-! ## A100388.P16064396659591124207

`A095149(∑[n])+A000045(n)`
-/

namespace A100388.P16064396659591124207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (∑ j ∈ Finset.range (n + 1), f1 j) + A000045 n

end

end A100388.P16064396659591124207

namespace A100388

/-- `A095149(∑[n])+A000045(n)` -/
def P16064396659591124207.Spec : Prop :=
  ∀ n, P16064396659591124207.a n = A100388 n

end A100388

/-! ## A100388.P15511368503331843965

`A108087(∑[n])+A000045(n)`
-/

namespace A100388.P15511368503331843965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108087 (∑ j ∈ Finset.range (n + 1), f1 j) + A000045 n

end

end A100388.P15511368503331843965

namespace A100388

/-- `A108087(∑[n])+A000045(n)` -/
def P15511368503331843965.Spec : Prop :=
  ∀ n, P15511368503331843965.a n = A100388 n

end A100388

/-! ## A100388.P17379065928766568939

`A123081(∑[n])+A000045(n)`
-/

namespace A100388.P17379065928766568939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123081 (∑ j ∈ Finset.range (n + 1), f1 j) + A000045 n

end

end A100388.P17379065928766568939

namespace A100388

/-- `A123081(∑[n])+A000045(n)` -/
def P17379065928766568939.Spec : Prop :=
  ∀ n, P17379065928766568939.a n = A100388 n

end A100388

/-! ## A100388.P13355190393906919221

`A186020(∑[n])+A000045(n)`
-/

namespace A100388.P13355190393906919221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186020 (∑ j ∈ Finset.range (n + 1), f1 j) + A000045 n

end

end A100388.P13355190393906919221

namespace A100388

/-- `A186020(∑[n])+A000045(n)` -/
def P13355190393906919221.Spec : Prop :=
  ∀ n, P13355190393906919221.a n = A100388 n

end A100388

/-! ## A100388.P6535655473896605817

`A327884(∑[n])+A000045(n)`
-/

namespace A100388.P6535655473896605817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327884 (∑ j ∈ Finset.range (n + 1), f1 j) + A000045 n

end

end A100388.P6535655473896605817

namespace A100388

/-- `A327884(∑[n])+A000045(n)` -/
def P6535655473896605817.Spec : Prop :=
  ∀ n, P6535655473896605817.a n = A100388 n

end A100388

/-!
# A100389: a(n) = Bell(n) - Fibonacci(n).

The programs for A100389, the canonical program `A100389.P1875209427902554330` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100389 has offset 0).

The definition of A100389 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000110(n)-A000045(n)` (program `A100389.P1875209427902554330`, by `A100389.P1875209427902554330.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100389.P1875209427902554330

`A000110(n)-A000045(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A100389

/-- `A000110(n)-A000045(n)` -/
def P1875209427902554330.Spec : Prop :=
  ∀ n, P1875209427902554330.a n = A100389 n

theorem P1875209427902554330.correct : P1875209427902554330.Spec := by
  intro n
  simp only [A100389]

end A100389

/-! ## A100389.P18178747352461829802

`A000110(n)-((1+sqrt(5))^n-(1-sqrt(5))^n)/(2^n*sqrt(5))`
-/

namespace A100389.P18178747352461829802
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000110 n : ℝ) - ((1 + Real.sqrt (5 : ℝ)) ^ n - (1 - Real.sqrt (5 : ℝ)) ^ n) / ((2 ^ n : ℝ) * Real.sqrt (5 : ℝ))

end

end A100389.P18178747352461829802

namespace A100389

/-- `A000110(n)-((1+sqrt(5))^n-(1-sqrt(5))^n)/(2^n*sqrt(5))` -/
def P18178747352461829802.Spec : Prop :=
  ∀ n, P18178747352461829802.a n = (A100389 n : ℝ)

end A100389

/-! ## A100389.P14495414676964153209

`abs(A292935(n))-A000045(n)`
-/

namespace A100389.P14495414676964153209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A292935 n| - A000045 n

end

end A100389.P14495414676964153209

namespace A100389

/-- `abs(A292935(n))-A000045(n)` -/
def P14495414676964153209.Spec : Prop :=
  ∀ n, P14495414676964153209.a n = A100389 n

end A100389

/-! ## A100389.P4388083965678583634

`A011971(∑[n])-A000045(n)`
-/

namespace A100389.P4388083965678583634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (∑ j ∈ Finset.range (n + 1), f1 j) - A000045 n

end

end A100389.P4388083965678583634

namespace A100389

/-- `A011971(∑[n])-A000045(n)` -/
def P4388083965678583634.Spec : Prop :=
  ∀ n, P4388083965678583634.a n = A100389 n

end A100389

/-! ## A100389.P12033074300193445928

`A095149(∑[n])-A000045(n)`
-/

namespace A100389.P12033074300193445928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (∑ j ∈ Finset.range (n + 1), f1 j) - A000045 n

end

end A100389.P12033074300193445928

namespace A100389

/-- `A095149(∑[n])-A000045(n)` -/
def P12033074300193445928.Spec : Prop :=
  ∀ n, P12033074300193445928.a n = A100389 n

end A100389

/-! ## A100389.P10331428094393196798

`A108087(∑[n])-A000045(n)`
-/

namespace A100389.P10331428094393196798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108087 (∑ j ∈ Finset.range (n + 1), f1 j) - A000045 n

end

end A100389.P10331428094393196798

namespace A100389

/-- `A108087(∑[n])-A000045(n)` -/
def P10331428094393196798.Spec : Prop :=
  ∀ n, P10331428094393196798.a n = A100389 n

end A100389

/-! ## A100389.P12355468685039060605

`A123081(∑[n])-A000045(n)`
-/

namespace A100389.P12355468685039060605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123081 (∑ j ∈ Finset.range (n + 1), f1 j) - A000045 n

end

end A100389.P12355468685039060605

namespace A100389

/-- `A123081(∑[n])-A000045(n)` -/
def P12355468685039060605.Spec : Prop :=
  ∀ n, P12355468685039060605.a n = A100389 n

end A100389

/-! ## A100389.P14862229488243287950

`A186020(∑[n])-A000045(n)`
-/

namespace A100389.P14862229488243287950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186020 (∑ j ∈ Finset.range (n + 1), f1 j) - A000045 n

end

end A100389.P14862229488243287950

namespace A100389

/-- `A186020(∑[n])-A000045(n)` -/
def P14862229488243287950.Spec : Prop :=
  ∀ n, P14862229488243287950.a n = A100389 n

end A100389

/-! ## A100389.P3534074910679737113

`A327884(∑[n])-A000045(n)`
-/

namespace A100389.P3534074910679737113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327884 (∑ j ∈ Finset.range (n + 1), f1 j) - A000045 n

end

end A100389.P3534074910679737113

namespace A100389

/-- `A327884(∑[n])-A000045(n)` -/
def P3534074910679737113.Spec : Prop :=
  ∀ n, P3534074910679737113.a n = A100389 n

end A100389

/-! ## A100389.P4727710836821036029

`Δ[A005001(n)]-A000045(n)`
-/

namespace A100389.P4727710836821036029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005001 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000045 n

end

end A100389.P4727710836821036029

namespace A100389

/-- `Δ[A005001(n)]-A000045(n)` -/
def P4727710836821036029.Spec : Prop :=
  ∀ n, P4727710836821036029.a n = A100389 n

end A100389

/-!
# A100390: Numbers n where A006530 has a local minimum.

The programs for A100390, the canonical program `A100390.P17410593274530359535` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100390 has offset 1).

The definition of A100390 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A082418, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A100390.P17410593274530359535

`A082418(n+1)+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A100390

/-- `A082418(n+1)+1` -/
def P17410593274530359535.Spec : Prop :=
  ∀ n, P17410593274530359535.a n = A100390 (n + 1)

theorem P17410593274530359535.correct : P17410593274530359535.Spec := by
  intro n
  simp only [A100390, Nat.add_sub_cancel]

end A100390

/-! ## A100390.P2901798543888658218

`∪[A082421(1+n), A082422(n+1)]+1`
-/

namespace A100390.P2901798543888658218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082421 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A100390.P2901798543888658218

namespace A100390

/-- `∪[A082421(1+n), A082422(n+1)]+1` -/
def P2901798543888658218.Spec : Prop :=
  ∀ n, (P2901798543888658218.a n : ℤ) = A100390 (n + 1)

end A100390

/-! ## A100390.P1563999204825939833

`∩[A070087(n+1)+1, A070089(n+1)]`
-/

namespace A100390.P1563999204825939833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070087 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100390.P1563999204825939833

namespace A100390

/-- `∩[A070087(n+1)+1, A070089(n+1)]` -/
def P1563999204825939833.Spec : Prop :=
  ∀ n, (P1563999204825939833.a n : ℤ) = A100390 (n + 1)

end A100390

/-! ## A100390.P17559843716096467593

`A020725(A082418(n+1))`
-/

namespace A100390.P17559843716096467593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A082418 (n + 1)).toNat

end

end A100390.P17559843716096467593

namespace A100390

/-- `A020725(A082418(n+1))` -/
def P17559843716096467593.Spec : Prop :=
  ∀ n, P17559843716096467593.a n = A100390 (n + 1)

end A100390

/-! ## A100390.P1885473485557158355

`∩[A020725(A070087(n+1)), A070089(n+1)]`
-/

namespace A100390.P1885473485557158355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A070087 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100390.P1885473485557158355

namespace A100390

/-- `∩[A020725(A070087(n+1)), A070089(n+1)]` -/
def P1885473485557158355.Spec : Prop :=
  ∀ n, (P1885473485557158355.a n : ℤ) = A100390 (n + 1)

end A100390

/-! ## A100390.P10710477237851410103

`A065475(∪[A082421(n+1), A082422(n+1)])`
-/

namespace A100390.P10710477237851410103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082421 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082422 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A100390.P10710477237851410103

namespace A100390

/-- `A065475(∪[A082421(n+1), A082422(n+1)])` -/
def P10710477237851410103.Spec : Prop :=
  ∀ n, P10710477237851410103.a n = A100390 (n + 1)

end A100390

/-!
# A100391: Prime powers which are local minima of A006530.

The programs for A100391, there is no canonical definition to state claims against.
-/

/-! ## A100391.P10403208155985037784

`filter[A100390(n+1), A069513(#)]`
-/

namespace A100391.P10403208155985037784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100390 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A100391.P10403208155985037784

/-! ## A100391.P9170132898421866621

`filter[A100390(n+1), A268340(#)]`
-/

namespace A100391.P9170132898421866621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100390 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A268340 (f1 j).toNat = 1) n)

end

end A100391.P9170132898421866621

/-! ## A100391.P17391740462380773561

`record[A034699(A082418(n+1)+1)]`
-/

namespace A100391.P17391740462380773561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (A082418 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100391.P17391740462380773561

/-! ## A100391.P3933885078381769860

`∩[A000961(n+1), A100390(n+1)]`
-/

namespace A100391.P3933885078381769860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100390 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100391.P3933885078381769860

/-! ## A100391.P5132515118784313226

`∩[A025475(n+1), A100390(n+1)]`
-/

namespace A100391.P5132515118784313226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100390 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100391.P5132515118784313226

/-!
# A100392: Numbers k such that A006530(k-1) < A006530(k) > A006530(k+1).

The programs for A100392, the canonical program `A100392.P5549897110138831043` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100392 has offset 1).

The definition of A100392 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A082417, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A100392.P5549897110138831043

`A082417(n+1)+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A100392

/-- `A082417(n+1)+1` -/
def P5549897110138831043.Spec : Prop :=
  ∀ n, P5549897110138831043.a n = A100392 (n + 1)

theorem P5549897110138831043.correct : P5549897110138831043.Spec := by
  intro n
  simp only [A100392, Nat.add_sub_cancel]

end A100392

/-! ## A100392.P8589204012232817942

`∪[A065091(n+1), A100393(n+1)]`
-/

namespace A100392.P8589204012232817942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A100392.P8589204012232817942

namespace A100392

/-- `∪[A065091(n+1), A100393(n+1)]` -/
def P8589204012232817942.Spec : Prop :=
  ∀ n, (P8589204012232817942.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P2564419157569025009

`∩[A070087(n+1), A070089(n+1)+1]`
-/

namespace A100392.P2564419157569025009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070089 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100392.P2564419157569025009

namespace A100392

/-- `∩[A070087(n+1), A070089(n+1)+1]` -/
def P2564419157569025009.Spec : Prop :=
  ∀ n, (P2564419157569025009.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P15173781492710550882

`eq[2, A100376(n+2)]+3`
-/

namespace A100392.P15173781492710550882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100376 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 3

end

end A100392.P15173781492710550882

namespace A100392

/-- `eq[2, A100376(n+2)]+3` -/
def P15173781492710550882.Spec : Prop :=
  ∀ n, (P15173781492710550882.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P9682316344689864098

`A020725(A082417(n+1))`
-/

namespace A100392.P9682316344689864098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A082417 (n + 1)).toNat

end

end A100392.P9682316344689864098

namespace A100392

/-- `A020725(A082417(n+1))` -/
def P9682316344689864098.Spec : Prop :=
  ∀ n, P9682316344689864098.a n = A100392 (n + 1)

end A100392

/-! ## A100392.P11204105479472242875

`eq[A006530(n+1), A093074(n+1)]+1`
-/

namespace A100392.P11204105479472242875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A100392.P11204105479472242875

namespace A100392

/-- `eq[A006530(n+1), A093074(n+1)]+1` -/
def P11204105479472242875.Spec : Prop :=
  ∀ n, (P11204105479472242875.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P17825236490719399982

`eq[A025492(n+1), A093074(n+1)]+1`
-/

namespace A100392.P17825236490719399982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A100392.P17825236490719399982

namespace A100392

/-- `eq[A025492(n+1), A093074(n+1)]+1` -/
def P17825236490719399982.Spec : Prop :=
  ∀ n, (P17825236490719399982.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P8636306570346084903

`eq[A093074(n+1), A284695(n+1)]+1`
-/

namespace A100392.P8636306570346084903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284695 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A100392.P8636306570346084903

namespace A100392

/-- `eq[A093074(n+1), A284695(n+1)]+1` -/
def P8636306570346084903.Spec : Prop :=
  ∀ n, (P8636306570346084903.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P10590482970349977928

`eq[A093074(n+1), A299766(n+1)]+1`
-/

namespace A100392.P10590482970349977928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299766 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A100392.P10590482970349977928

namespace A100392

/-- `eq[A093074(n+1), A299766(n+1)]+1` -/
def P10590482970349977928.Spec : Prop :=
  ∀ n, (P10590482970349977928.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P506890270098795702

`eq[A093074(n+1), A345931(n+1)]+1`
-/

namespace A100392.P506890270098795702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345931 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A100392.P506890270098795702

namespace A100392

/-- `eq[A093074(n+1), A345931(n+1)]+1` -/
def P506890270098795702.Spec : Prop :=
  ∀ n, (P506890270098795702.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P16915164865168804573

`eq[A074399(n+2), A074399(n+1)]+2`
-/

namespace A100392.P16915164865168804573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074399 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074399 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A100392.P16915164865168804573

namespace A100392

/-- `eq[A074399(n+2), A074399(n+1)]+2` -/
def P16915164865168804573.Spec : Prop :=
  ∀ n, (P16915164865168804573.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P16813002644012210894

`eq[A252489(n+2), A252489(n+1)]+2`
-/

namespace A100392.P16813002644012210894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252489 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252489 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A100392.P16813002644012210894

namespace A100392

/-- `eq[A252489(n+2), A252489(n+1)]+2` -/
def P16813002644012210894.Spec : Prop :=
  ∀ n, (P16813002644012210894.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P2785414162599238846

`∩[A070087(n+1), A020725(A070089(n+1))]`
-/

namespace A100392.P2785414162599238846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A070089 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100392.P2785414162599238846

namespace A100392

/-- `∩[A070087(n+1), A020725(A070089(n+1))]` -/
def P2785414162599238846.Spec : Prop :=
  ∀ n, (P2785414162599238846.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P4087740520636385199

`eq[A014963(A053585(n+1)), A093074(n+1)]+1`
-/

namespace A100392.P4087740520636385199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A053585 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A100392.P4087740520636385199

namespace A100392

/-- `eq[A014963(A053585(n+1)), A093074(n+1)]+1` -/
def P4087740520636385199.Spec : Prop :=
  ∀ n, (P4087740520636385199.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P6535202454899938580

`eq[A055396(A093074(n+1)), A061395(n+1)]+1`
-/

namespace A100392.P6535202454899938580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A093074 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A100392.P6535202454899938580

namespace A100392

/-- `eq[A055396(A093074(n+1)), A061395(n+1)]+1` -/
def P6535202454899938580.Spec : Prop :=
  ∀ n, (P6535202454899938580.a n : ℤ) = A100392 (n + 1)

end A100392

/-! ## A100392.P6693852679641707919

`eq[0, Δ[A006530((n+1)*(n+2))]]+2`
-/

namespace A100392.P6693852679641707919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((n + 1) * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A100392.P6693852679641707919

namespace A100392

/-- `eq[0, Δ[A006530((n+1)*(n+2))]]+2` -/
def P6693852679641707919.Spec : Prop :=
  ∀ n, (P6693852679641707919.a n : ℤ) = A100392 (n + 1)

end A100392

/-!
# A100393: Composite numbers k such that Gpf(k-1) < Gpf(k) > Gpf(k+1), where Gpf = A006530.

The programs for A100393, the canonical program `A100393.P18065579122725686937` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100393 has offset 1).

The definition of A100393 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6784 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100393.P18065579122725686937

`filter[A100392(1+n), A005171(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A100393

/-- `filter[A100392(1+n), A005171(#)]` -/
def P18065579122725686937.Spec : Prop :=
  ∀ n, P18065579122725686937.a n = A100393 (n + 1)

theorem P18065579122725686937.correct : P18065579122725686937.Spec := by
  intro n
  simp only [A100393, Nat.add_sub_cancel]

end A100393

/-! ## A100393.P17278625714355151192

`filter[A100392(1+n), A066247(#)]`
-/

namespace A100393.P17278625714355151192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A100393.P17278625714355151192

namespace A100393

/-- `filter[A100392(1+n), A066247(#)]` -/
def P17278625714355151192.Spec : Prop :=
  ∀ n, P17278625714355151192.a n = A100393 (n + 1)

end A100393

/-! ## A100393.P11040896389083371610

`filter[A100392(n+1), A202238(#)]`
-/

namespace A100393.P11040896389083371610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A100393.P11040896389083371610

namespace A100393

/-- `filter[A100392(n+1), A202238(#)]` -/
def P11040896389083371610.Spec : Prop :=
  ∀ n, P11040896389083371610.a n = A100393 (n + 1)

end A100393

/-! ## A100393.P11389867274626508397

`filter[A100392(n+1), A292438(#)]`
-/

namespace A100393.P11389867274626508397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A100393.P11389867274626508397

namespace A100393

/-- `filter[A100392(n+1), A292438(#)]` -/
def P11389867274626508397.Spec : Prop :=
  ∀ n, P11389867274626508397.a n = A100393 (n + 1)

end A100393

/-! ## A100393.P10798209333498911086

`filter[A100392(n+1), A323162(#)]`
-/

namespace A100393.P10798209333498911086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A100393.P10798209333498911086

namespace A100393

/-- `filter[A100392(n+1), A323162(#)]` -/
def P10798209333498911086.Spec : Prop :=
  ∀ n, P10798209333498911086.a n = A100393 (n + 1)

end A100393

/-! ## A100393.P5417679151987957326

`∩[A087430(n+1), A100392(n+1)]`
-/

namespace A100393.P5417679151987957326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P5417679151987957326

namespace A100393

/-- `∩[A087430(n+1), A100392(n+1)]` -/
def P5417679151987957326.Spec : Prop :=
  ∀ n, (P5417679151987957326.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P4812036268502997972

`filter[A100392(n+1), A174898(#)]`
-/

namespace A100393.P4812036268502997972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174898 (f1 j).toNat = 1) n)

end

end A100393.P4812036268502997972

namespace A100393

/-- `filter[A100392(n+1), A174898(#)]` -/
def P4812036268502997972.Spec : Prop :=
  ∀ n, P4812036268502997972.a n = A100393 (n + 1)

end A100393

/-! ## A100393.P4896587546530298842

`∩[A002808(n+1), A100392(n+1)]`
-/

namespace A100393.P4896587546530298842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P4896587546530298842

namespace A100393

/-- `∩[A002808(n+1), A100392(n+1)]` -/
def P4896587546530298842.Spec : Prop :=
  ∀ n, (P4896587546530298842.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P10702579579545656608

`∩[A018252(n+1), A100392(n+1)]`
-/

namespace A100393.P10702579579545656608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P10702579579545656608

namespace A100393

/-- `∩[A018252(n+1), A100392(n+1)]` -/
def P10702579579545656608.Spec : Prop :=
  ∀ n, (P10702579579545656608.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P8521647858401953202

`∩[A100392(n+1), A141468(n+1)]`
-/

namespace A100393.P8521647858401953202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P8521647858401953202

namespace A100393

/-- `∩[A100392(n+1), A141468(n+1)]` -/
def P8521647858401953202.Spec : Prop :=
  ∀ n, (P8521647858401953202.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P13057500770238557995

`∩[A079364(n+1), A100392(n+1)]`
-/

namespace A100393.P13057500770238557995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079364 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P13057500770238557995

namespace A100393

/-- `∩[A079364(n+1), A100392(n+1)]` -/
def P13057500770238557995.Spec : Prop :=
  ∀ n, (P13057500770238557995.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P498386941448065770

`∩[A100392(n+1), A171845(n+1)]`
-/

namespace A100393.P498386941448065770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171845 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P498386941448065770

namespace A100393

/-- `∩[A100392(n+1), A171845(n+1)]` -/
def P498386941448065770.Spec : Prop :=
  ∀ n, (P498386941448065770.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P2759176160642435117

`∩[A005381(n+1), A100392(n+1)]`
-/

namespace A100393.P2759176160642435117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P2759176160642435117

namespace A100393

/-- `∩[A005381(n+1), A100392(n+1)]` -/
def P2759176160642435117.Spec : Prop :=
  ∀ n, (P2759176160642435117.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P14284693840942405431

`∩[A068780(n+1), A100392(n+1)]`
-/

namespace A100393.P14284693840942405431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068780 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P14284693840942405431

namespace A100393

/-- `∩[A068780(n+1), A100392(n+1)]` -/
def P14284693840942405431.Spec : Prop :=
  ∀ n, (P14284693840942405431.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P7328977882564662993

`∩[A100392(n+1), A164276(n+1)]`
-/

namespace A100393.P7328977882564662993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P7328977882564662993

namespace A100393

/-- `∩[A100392(n+1), A164276(n+1)]` -/
def P7328977882564662993.Spec : Prop :=
  ∀ n, (P7328977882564662993.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P9532220264375374794

`∩[A078542(n+1), A100392(n+1)]`
-/

namespace A100393.P9532220264375374794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P9532220264375374794

namespace A100393

/-- `∩[A078542(n+1), A100392(n+1)]` -/
def P9532220264375374794.Spec : Prop :=
  ∀ n, (P9532220264375374794.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P6008023567776471218

`∩[A067810(n+1), A100392(n+1)]`
-/

namespace A100393.P6008023567776471218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067810 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P6008023567776471218

namespace A100393

/-- `∩[A067810(n+1), A100392(n+1)]` -/
def P6008023567776471218.Spec : Prop :=
  ∀ n, (P6008023567776471218.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P18247279081623269707

`∩[A100392(n+1), A138592(n+1)]`
-/

namespace A100393.P18247279081623269707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138592 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P18247279081623269707

namespace A100393

/-- `∩[A100392(n+1), A138592(n+1)]` -/
def P18247279081623269707.Spec : Prop :=
  ∀ n, (P18247279081623269707.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P13177357865969656891

`∩[A062973(n+1), A100392(n+1)]`
-/

namespace A100393.P13177357865969656891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062973 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P13177357865969656891

namespace A100393

/-- `∩[A062973(n+1), A100392(n+1)]` -/
def P13177357865969656891.Spec : Prop :=
  ∀ n, (P13177357865969656891.a n : ℤ) = A100393 (n + 1)

end A100393

/-! ## A100393.P3055535203435371511

`∩[A100392(n+1), A343311(n+1)]`
-/

namespace A100393.P3055535203435371511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A100393.P3055535203435371511

namespace A100393

/-- `∩[A100392(n+1), A343311(n+1)]` -/
def P3055535203435371511.Spec : Prop :=
  ∀ n, (P3055535203435371511.a n : ℤ) = A100393 (n + 1)

end A100393

/-!
# A100394: a(n) is the subscript of the greatest prime factor of (2*prime(n) + 1).

The programs for A100394, the canonical program `A100394.P7851725404528444770` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100394 has offset 1).

The definition of A100394 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100394.P7851725404528444770

`A000720(A023590(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100394

/-- `A000720(A023590(n+1))` -/
def P7851725404528444770.Spec : Prop :=
  ∀ n, P7851725404528444770.a n = A100394 (n + 1)

theorem P7851725404528444770.correct : P7851725404528444770.Spec := by
  intro n
  simp only [A100394, Nat.add_sub_cancel]

end A100394

/-! ## A100394.P1880373662043632610

`A000720(A006530(2*A000040(n+1)+1))`
-/

namespace A100394.P1880373662043632610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A006530 (2 * A000040 (n + 1) + 1).toNat).toNat

end

end A100394.P1880373662043632610

namespace A100394

/-- `A000720(A006530(2*A000040(n+1)+1))` -/
def P1880373662043632610.Spec : Prop :=
  ∀ n, P1880373662043632610.a n = A100394 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1880373662043632610.correct : P1880373662043632610.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A100394] [A100394.P1880373662043632610.a, A100394.P7851725404528444770.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A023590, A023590.P10993388026348196137.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A072055, A072055.P8252801676711237860.a]

end A100394

/-! ## A100394.P15010663607219049715

`A061395(A072055(1+n))`
-/

namespace A100394.P15010663607219049715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A072055 (1 + n)).toNat

end

end A100394.P15010663607219049715

namespace A100394

/-- `A061395(A072055(1+n))` -/
def P15010663607219049715.Spec : Prop :=
  ∀ n, P15010663607219049715.a n = A100394 (n + 1)

end A100394

/-! ## A100394.P8956556888681104066

`A285715(A000040(n+1)+1)+1`
-/

namespace A100394.P8956556888681104066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285715 (A000040 (n + 1) + 1).toNat + 1

end

end A100394.P8956556888681104066

namespace A100394

/-- `A285715(A000040(n+1)+1)+1` -/
def P8956556888681104066.Spec : Prop :=
  ∀ n, P8956556888681104066.a n = A100394 (n + 1)

end A100394

/-! ## A100394.P6283672044565378327

`A055396(A023590(1+n))`
-/

namespace A100394.P6283672044565378327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A023590 (1 + n)).toNat

end

end A100394.P6283672044565378327

namespace A100394

/-- `A055396(A023590(1+n))` -/
def P6283672044565378327.Spec : Prop :=
  ∀ n, P6283672044565378327.a n = A100394 (n + 1)

end A100394

/-! ## A100394.P8684330222107297251

`A290103(2*A023590(n+1))`
-/

namespace A100394.P8684330222107297251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (2 * A023590 (n + 1)).toNat

end

end A100394.P8684330222107297251

namespace A100394

/-- `A290103(2*A023590(n+1))` -/
def P8684330222107297251.Spec : Prop :=
  ∀ n, P8684330222107297251.a n = A100394 (n + 1)

end A100394

/-! ## A100394.P12825388779148419421

`val(A181821(2*A000040(n+1)+1), 2)`
-/

namespace A100394.P12825388779148419421
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A181821 (2 * A000040 (n + 1) + 1).toNat).toNat 2

end

end A100394.P12825388779148419421

namespace A100394

/-- `val(A181821(2*A000040(n+1)+1), 2)` -/
def P12825388779148419421.Spec : Prop :=
  ∀ n, (P12825388779148419421.a n : ℤ) = A100394 (n + 1)

end A100394

/-!
# A100396: Bell(n-1) + Fibonacci(n).

The programs for A100396, there is no canonical definition to state claims against.
-/

/-! ## A100396.P3958484796105184475

`A011971(C(n, 2))+A000045(n)`
-/

namespace A100396.P3958484796105184475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (Nat.choose n 2) + A000045 n

end

end A100396.P3958484796105184475

/-! ## A100396.P271427417478440203

`A095149(C(n, 2))+A000045(n)`
-/

namespace A100396.P271427417478440203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (Nat.choose n 2) + A000045 n

end

end A100396.P271427417478440203

/-! ## A100396.P9379135906042113297

`A108087(C(n, 2))+A000045(n)`
-/

namespace A100396.P9379135906042113297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108087 (Nat.choose n 2) + A000045 n

end

end A100396.P9379135906042113297

/-! ## A100396.P8557170730781722927

`A123081(C(n, 2))+A000045(n)`
-/

namespace A100396.P8557170730781722927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123081 (Nat.choose n 2) + A000045 n

end

end A100396.P8557170730781722927

/-! ## A100396.P7867866742141802941

`A346500(C(n, 2))+A000045(n)`
-/

namespace A100396.P7867866742141802941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346500 (Nat.choose n 2) + A000045 n

end

end A100396.P7867866742141802941

/-!
# A100397: Bell(n-1) - Fibonacci(n).

The programs for A100397, there is no canonical definition to state claims against.
-/

/-! ## A100397.P467912971669311428

`A000110(abs(2-n))-Δ[A000045(n)]`
-/

namespace A100397.P467912971669311428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 |2 - (n : ℤ)|.toNat - (f1 (n + 1) - f1 n)

end

end A100397.P467912971669311428

/-! ## A100397.P12991693226645681288

`A033183(A014585(n))-A038189(n)`
-/

namespace A100397.P12991693226645681288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (A014585 n).toNat - A038189 n

end

end A100397.P12991693226645681288

/-!
# A100399: a(n) = Fibonacci(n)^n.

The programs for A100399, the canonical program `A100399.P867976258850218576` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100399 has offset 0).

The definition of A100399 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n)^n` (program `A100399.P867976258850218576`, by `A100399.P867976258850218576.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100399.P867976258850218576

`A000045(n)^n`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A100399

/-- `A000045(n)^n` -/
def P867976258850218576.Spec : Prop :=
  ∀ n, P867976258850218576.a n = A100399 n

theorem P867976258850218576.correct : P867976258850218576.Spec := by
  intro n
  simp only [A100399]

end A100399

/-! ## A100399.P10176689162104681758

`round(ϕ^n/sqrt(5))^n`
-/

namespace A100399.P10176689162104681758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) ^ n

end

end A100399.P10176689162104681758

namespace A100399

/-- `round(ϕ^n/sqrt(5))^n` -/
def P10176689162104681758.Spec : Prop :=
  ∀ n, P10176689162104681758.a n = A100399 n

end A100399

