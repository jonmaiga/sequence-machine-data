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
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A215600: Expansion of psi(-x)^2 * f(-x)^6 in powers of x where psi(), f() are Ramanujan theta functions.

The programs for A215600, there is no canonical definition to state claims against.
-/

/-! ## A215600.P16352999250800020206

`∑{#}[n, A215597(#)*A215597(n-#)]`
-/

namespace A215600.P16352999250800020206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A215597 k * A215597 (n - k)

end

end A215600.P16352999250800020206

/-!
# A215601: Expansion of phi(-x)^2 * f(-x)^6 + 32 * x * psi(-x)^2 * f(-x^4)^6 in powers of x where phi(), psi(), f() are Ramanujan theta functions.

The programs for A215601, there is no canonical definition to state claims against.
-/

/-! ## A215601.P17790651849945927380

`A215600(2*n)`
-/

namespace A215601.P17790651849945927380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215600 (2 * n)

end

end A215601.P17790651849945927380

/-!
# A215602: a(n) = L(n)*L(n+1), where L = A000032 (Lucas numbers).

The programs for A215602, the canonical program `A215602.P476152105316514316` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215602 has offset 0).

The definition of A215602 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215602.P5995567013017525041

`ogf((2-x+2x^2)/(1-2x-2x^2+x^3))`
-/

namespace A215602.P5995567013017525041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, 2] [1, -2, -2, 1] n

end

end A215602.P5995567013017525041

namespace A215602

/-- `ogf((2-x+2x^2)/(1-2x-2x^2+x^3))` -/
def P5995567013017525041.Spec : Prop :=
  ∀ n, P5995567013017525041.a n = A215602 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5995567013017525041.correct : P5995567013017525041.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A215602, Nat.add_sub_cancel, A215602.P5995567013017525041.a, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, -1, 2] [1, -2, -2, 1] [1] [1, -2, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A215602

/-! ## A215602.P476152105316514316

`A002878(n)+(-1)^n`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A215602

/-- `A002878(n)+(-1)^n` -/
def P476152105316514316.Spec : Prop :=
  ∀ n, P476152105316514316.a n = A215602 n

theorem P476152105316514316.correct : P476152105316514316.Spec := by
  intro n
  simp only [A215602]

end A215602

/-! ## A215602.P3909555536826527284

`A000032(n)*A000032(n+1)`
-/

namespace A215602.P3909555536826527284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n * A000032 (n + 1)

end

end A215602.P3909555536826527284

namespace A215602

/-- `A000032(n)*A000032(n+1)` -/
def P3909555536826527284.Spec : Prop :=
  ∀ n, P3909555536826527284.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3909555536826527284.correct : P3909555536826527284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P3909555536826527284.a, A215602.P476152105316514316.a] [A000032, A000032.P8352177345629330861.a, A002878, A002878.P5799880328717481799.a]

end A215602

/-! ## A215602.P2732518800203620102

`A000045(2*n)+A000045(2*n+2)+(-1)^n`
-/

namespace A215602.P2732518800203620102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) + A000045 (2 * n + 2) + (-1) ^ n

end

end A215602.P2732518800203620102

namespace A215602

/-- `A000045(2*n)+A000045(2*n+2)+(-1)^n` -/
def P2732518800203620102.Spec : Prop :=
  ∀ n, P2732518800203620102.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2732518800203620102.correct : P2732518800203620102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P2732518800203620102.a, A215602.P476152105316514316.a] [A000045, A000045.P11838749114346432762.a, A002878, A002878.P5799880328717481799.a]

end A215602

/-! ## A215602.P15998028993044813823

`a(n-1)+(a(n-1)/gcd(a(n-1), a(n-2)))²` with `a(0)=2, a(1)=3`
-/

namespace A215602.P15998028993044813823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) + (a (n - 1) / (Int.gcd (SequenceMachineLib.roundAway (a (n - 1))) (SequenceMachineLib.roundAway (a (n - 2))) : ℚ)) ^ 2

end

end A215602.P15998028993044813823

namespace A215602

/-- `a(n-1)+(a(n-1)/gcd(a(n-1), a(n-2)))²` -/
def P15998028993044813823.Spec : Prop :=
  ∀ n, P15998028993044813823.a n = (A215602 n : ℚ)

end A215602

/-! ## A215602.P10279074535175630628

`(a(n-1)/(a(n-1)-a(n-2))+1)*a(n-1)` with `a(0)=2, a(1)=3`
-/

namespace A215602.P10279074535175630628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 3] fun n a =>
  (a (n - 1) / (a (n - 1) - a (n - 2)) + 1) * a (n - 1)

end

end A215602.P10279074535175630628

namespace A215602

/-- `(a(n-1)/(a(n-1)-a(n-2))+1)*a(n-1)` -/
def P10279074535175630628.Spec : Prop :=
  ∀ n, P10279074535175630628.a n = (A215602 n : ℚ)

end A215602

/-! ## A215602.P2078373288852006744

`(1-a(n-1)/(a(n-2)-a(n-1)))*a(n-1)` with `a(0)=2, a(1)=3`
-/

namespace A215602.P2078373288852006744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 3] fun n a =>
  (1 - a (n - 1) / (a (n - 2) - a (n - 1))) * a (n - 1)

end

end A215602.P2078373288852006744

namespace A215602

/-- `(1-a(n-1)/(a(n-2)-a(n-1)))*a(n-1)` -/
def P2078373288852006744.Spec : Prop :=
  ∀ n, P2078373288852006744.a n = (A215602 n : ℚ)

end A215602

/-! ## A215602.P16213274459794891672

`a(n-1)+a(n-1)/(1-a(n-2)/a(n-1))` with `a(0)=2, a(1)=3`
-/

namespace A215602.P16213274459794891672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) + a (n - 1) / (1 - a (n - 2) / a (n - 1))

end

end A215602.P16213274459794891672

namespace A215602

/-- `a(n-1)+a(n-1)/(1-a(n-2)/a(n-1))` -/
def P16213274459794891672.Spec : Prop :=
  ∀ n, P16213274459794891672.a n = (A215602 n : ℚ)

end A215602

/-! ## A215602.P8502507073590385465

`a(n-1)-a(n-1)/(a(n-2)/a(n-1)-1)` with `a(0)=2, a(1)=3`
-/

namespace A215602.P8502507073590385465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - a (n - 1) / (a (n - 2) / a (n - 1) - 1)

end

end A215602.P8502507073590385465

namespace A215602

/-- `a(n-1)-a(n-1)/(a(n-2)/a(n-1)-1)` -/
def P8502507073590385465.Spec : Prop :=
  ∀ n, P8502507073590385465.a n = (A215602 n : ℚ)

end A215602

/-! ## A215602.P6201260037991138056

`A216243(n)-2`
-/

namespace A215602.P6201260037991138056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216243 n - 2

end

end A215602.P6201260037991138056

namespace A215602

/-- `A216243(n)-2` -/
def P6201260037991138056.Spec : Prop :=
  ∀ n, P6201260037991138056.a n = A215602 n

/-- Found by the tactic `unfold_references`. -/
theorem P6201260037991138056.correct : P6201260037991138056.Spec := by
  intro n
  simp only [A215602, Nat.add_sub_cancel, A215602.P6201260037991138056.a, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a, A216243, A216243.P17518036523963729443.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215602

/-! ## A215602.P11230663647086477612

`∑[A001254(n)]-2`
-/

namespace A215602.P11230663647086477612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A215602.P11230663647086477612

namespace A215602

/-- `∑[A001254(n)]-2` -/
def P11230663647086477612.Spec : Prop :=
  ∀ n, P11230663647086477612.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11230663647086477612.correct : P11230663647086477612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P11230663647086477612.f1, A215602.P11230663647086477612.a, A215602.P476152105316514316.a] [A001254, A001254.P2744266004556785989.a, A002878, A002878.P5799880328717481799.a]

end A215602

/-! ## A215602.P10166538354098655449

`∑[A000032(n)²]-2`
-/

namespace A215602.P10166538354098655449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A215602.P10166538354098655449

namespace A215602

/-- `∑[A000032(n)²]-2` -/
def P10166538354098655449.Spec : Prop :=
  ∀ n, P10166538354098655449.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10166538354098655449.correct : P10166538354098655449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P10166538354098655449.f1, A215602.P10166538354098655449.a, A215602.P476152105316514316.a] [A000032, A000032.P8352177345629330861.a, A002878, A002878.P5799880328717481799.a]

end A215602

/-! ## A215602.P11984925855803378619

`abs(1-A098149(n+1))`
-/

namespace A215602.P11984925855803378619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A098149 (n + 1)|

end

end A215602.P11984925855803378619

namespace A215602

/-- `abs(1-A098149(n+1))` -/
def P11984925855803378619.Spec : Prop :=
  ∀ n, P11984925855803378619.a n = A215602 n

end A215602

/-! ## A215602.P1270857236597995567

`∑[A001638(2*n)]-2`
-/

namespace A215602.P1270857236597995567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001638 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A215602.P1270857236597995567

namespace A215602

/-- `∑[A001638(2*n)]-2` -/
def P1270857236597995567.Spec : Prop :=
  ∀ n, P1270857236597995567.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1270857236597995567.correct : P1270857236597995567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P1270857236597995567.f1, A215602.P1270857236597995567.a, A215602.P476152105316514316.a] [A001638, A001638.P962976786258876721.a, A002878, A002878.P5799880328717481799.a]

end A215602

/-! ## A215602.P14311783915795849901

`A054888(n)-a(n-1)` with `a(0)=2`
-/

namespace A215602.P14311783915795849901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A054888 n - a (n - 1)

end

end A215602.P14311783915795849901

namespace A215602

/-- `A054888(n)-a(n-1)` -/
def P14311783915795849901.Spec : Prop :=
  ∀ n, P14311783915795849901.a n = A215602 n

end A215602

/-! ## A215602.P13320244181573191705

`∑[A061084(n+1)²]-2`
-/

namespace A215602.P13320244181573191705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061084 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A215602.P13320244181573191705

namespace A215602

/-- `∑[A061084(n+1)²]-2` -/
def P13320244181573191705.Spec : Prop :=
  ∀ n, P13320244181573191705.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13320244181573191705.correct : P13320244181573191705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P13320244181573191705.f1, A215602.P13320244181573191705.a, A215602.P476152105316514316.a] [A002878, A002878.P5799880328717481799.a, A061084, A061084.P3983370791363787033.a]

end A215602

/-! ## A215602.P1922837096243335464

`A000032(Δ[n²])+(-1)^n`
-/

namespace A215602.P1922837096243335464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + (-1) ^ n

end

end A215602.P1922837096243335464

namespace A215602

/-- `A000032(Δ[n²])+(-1)^n` -/
def P1922837096243335464.Spec : Prop :=
  ∀ n, P1922837096243335464.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1922837096243335464.correct : P1922837096243335464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P1922837096243335464.f1, A215602.P1922837096243335464.a, A215602.P476152105316514316.a] [A000032, A000032.P8352177345629330861.a, A002878, A002878.P5799880328717481799.a]

end A215602

/-! ## A215602.P10715802583133769082

`a(n-1)+A000204(n)²` with `a(0)=2`
-/

namespace A215602.P10715802583133769082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + A000204 n ^ 2

end

end A215602.P10715802583133769082

namespace A215602

/-- `a(n-1)+A000204(n)²` -/
def P10715802583133769082.Spec : Prop :=
  ∀ n, P10715802583133769082.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10715802583133769082.correct : P10715802583133769082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P10715802583133769082.a, A215602.P476152105316514316.a] [A000204, A000204.P16665566879852712575.a, A002878, A002878.P5799880328717481799.a]

end A215602

/-! ## A215602.P3948345733986506422

`Δ[A000032(2*n)-gcd(2, n)]`
-/

namespace A215602.P3948345733986506422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * n) - (Nat.gcd 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215602.P3948345733986506422

namespace A215602

/-- `Δ[A000032(2*n)-gcd(2, n)]` -/
def P3948345733986506422.Spec : Prop :=
  ∀ n, P3948345733986506422.a n = A215602 n

end A215602

/-! ## A215602.P11019894316737505345

`A201157(n+1)-a(n-1)` with `a(0)=2`
-/

namespace A215602.P11019894316737505345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A201157 (n + 1) - a (n - 1)

end

end A215602.P11019894316737505345

namespace A215602

/-- `A201157(n+1)-a(n-1)` -/
def P11019894316737505345.Spec : Prop :=
  ∀ n, P11019894316737505345.a n = A215602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11019894316737505345.correct : P11019894316737505345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215602] [A215602.P11019894316737505345.a, A215602.P476152105316514316.a] [A002878, A002878.P5799880328717481799.a, A201157, A201157.P16464963827805204860.a]

end A215602

/-!
# A215604: a(0)=0, a(n) = (n + a(floor(n/2))) mod 3.

The programs for A215604, the canonical program `A215604.P12472251813211380146` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215604 has offset 0).

The definition of A215604 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+a(floor(n/2)))%3` (program `A215604.P12472251813211380146`, by `A215604.P12472251813211380146.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215604.P12472251813211380146

`(n+a(floor(n/2)))%3` with `a(0)=0, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215604

/-- `(n+a(floor(n/2)))%3` -/
def P12472251813211380146.Spec : Prop :=
  ∀ n, (P12472251813211380146.a n : ℤ) = A215604 n

theorem P12472251813211380146.correct : P12472251813211380146.Spec := by
  intro n
  simp only [A215604]

end A215604

/-! ## A215604.P7063549883133779417

`∑[∑{e}[xor(n, -n), #]]%3`
-/

namespace A215604.P7063549883133779417
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 3

end

end A215604.P7063549883133779417

namespace A215604

/-- `∑[∑{e}[xor(n, -n), #]]%3` -/
def P7063549883133779417.Spec : Prop :=
  ∀ n, (P7063549883133779417.a n : ℤ) = A215604 n

end A215604

/-! ## A215604.P1253551478079131189

`∑[val(floor(2/acot(n)), 2)]%3`
-/

namespace A215604.P1253551478079131189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋.toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 3

end

end A215604.P1253551478079131189

namespace A215604

/-- `∑[val(floor(2/acot(n)), 2)]%3` -/
def P1253551478079131189.Spec : Prop :=
  ∀ n, (P1253551478079131189.a n : ℤ) = A215604 n

end A215604

/-! ## A215604.P8406625102248996194

`∑[a(∑[n]%n)+1]%3` with `a(0)=0`
-/

namespace A215604.P8406625102248996194
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ((∑ j ∈ Finset.range (n + 1), f2 j) % n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 3

end

end A215604.P8406625102248996194

namespace A215604

/-- `∑[a(∑[n]%n)+1]%3` -/
def P8406625102248996194.Spec : Prop :=
  ∀ n, (P8406625102248996194.a n : ℤ) = A215604 n

end A215604

/-! ## A215604.P10983063669747480210

`∑[val(comp[2*(n+1)]+1, 2)]%3`
-/

namespace A215604.P10983063669747480210
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 3

end

end A215604.P10983063669747480210

namespace A215604

/-- `∑[val(comp[2*(n+1)]+1, 2)]%3` -/
def P10983063669747480210.Spec : Prop :=
  ∀ n, (P10983063669747480210.a n : ℤ) = A215604 n

end A215604

/-! ## A215604.P15332534415419098128

`A005187(n)%3`
-/

namespace A215604.P15332534415419098128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005187 n) 3

end

end A215604.P15332534415419098128

namespace A215604

/-- `A005187(n)%3` -/
def P15332534415419098128.Spec : Prop :=
  ∀ n, P15332534415419098128.a n = A215604 n

end A215604

/-! ## A215604.P8290760972327276963

`A063694(n)%3`
-/

namespace A215604.P8290760972327276963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063694 n) 3

end

end A215604.P8290760972327276963

namespace A215604

/-- `A063694(n)%3` -/
def P8290760972327276963.Spec : Prop :=
  ∀ n, P8290760972327276963.a n = A215604 n

end A215604

/-! ## A215604.P13099053923143791381

`A139351(n)%3`
-/

namespace A215604.P13099053923143791381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139351 n) 3

end

end A215604.P13099053923143791381

namespace A215604

/-- `A139351(n)%3` -/
def P13099053923143791381.Spec : Prop :=
  ∀ n, P13099053923143791381.a n = A215604 n

end A215604

/-! ## A215604.P7650172068510871991

`A010872(A063694(n))`
-/

namespace A215604.P7650172068510871991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A063694 n).toNat

end

end A215604.P7650172068510871991

namespace A215604

/-- `A010872(A063694(n))` -/
def P7650172068510871991.Spec : Prop :=
  ∀ n, P7650172068510871991.a n = A215604 n

end A215604

/-! ## A215604.P5907866545123534545

`A071858(A059905(n))`
-/

namespace A215604.P5907866545123534545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071858 (A059905 n).toNat

end

end A215604.P5907866545123534545

namespace A215604

/-- `A071858(A059905(n))` -/
def P5907866545123534545.Spec : Prop :=
  ∀ n, P5907866545123534545.a n = A215604 n

end A215604

/-! ## A215604.P10564161846376558527

`A080425(A092391(n))`
-/

namespace A215604.P10564161846376558527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080425 (A092391 n).toNat

end

end A215604.P10564161846376558527

namespace A215604

/-- `A080425(A092391(n))` -/
def P10564161846376558527.Spec : Prop :=
  ∀ n, P10564161846376558527.a n = A215604 n

end A215604

/-! ## A215604.P2852225975015970805

`A060571(A088442(n))`
-/

namespace A215604.P2852225975015970805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060571 (A088442 n).toNat

end

end A215604.P2852225975015970805

namespace A215604

/-- `A060571(A088442(n))` -/
def P2852225975015970805.Spec : Prop :=
  ∀ n, P2852225975015970805.a n = A215604 n

end A215604

/-! ## A215604.P17185443003935162741

`A010872(A005187(n))`
-/

namespace A215604.P17185443003935162741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A005187 n).toNat

end

end A215604.P17185443003935162741

namespace A215604

/-- `A010872(A005187(n))` -/
def P17185443003935162741.Spec : Prop :=
  ∀ n, P17185443003935162741.a n = A215604 n

end A215604

/-! ## A215604.P1768913223475581509

`A011371(2*n)%3`
-/

namespace A215604.P1768913223475581509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A011371 (2 * n)) 3

end

end A215604.P1768913223475581509

namespace A215604

/-- `A011371(2*n)%3` -/
def P1768913223475581509.Spec : Prop :=
  ∀ n, P1768913223475581509.a n = A215604 n

end A215604

/-! ## A215604.P1417278090730725413

`A120738(2*n)%3`
-/

namespace A215604.P1417278090730725413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A120738 (2 * n)) 3

end

end A215604.P1417278090730725413

namespace A215604

/-- `A120738(2*n)%3` -/
def P1417278090730725413.Spec : Prop :=
  ∀ n, P1417278090730725413.a n = A215604 n

end A215604

/-! ## A215604.P9084267907149856215

`A139352(2*n)%3`
-/

namespace A215604.P9084267907149856215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139352 (2 * n)) 3

end

end A215604.P9084267907149856215

namespace A215604

/-- `A139352(2*n)%3` -/
def P9084267907149856215.Spec : Prop :=
  ∀ n, P9084267907149856215.a n = A215604 n

end A215604

/-! ## A215604.P9971197995119362617

`val(A136695(2*n), 2)`
-/

namespace A215604.P9971197995119362617
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A136695 (2 * n)).toNat 2

end

end A215604.P9971197995119362617

namespace A215604

/-- `val(A136695(2*n), 2)` -/
def P9971197995119362617.Spec : Prop :=
  ∀ n, (P9971197995119362617.a n : ℤ) = A215604 n

end A215604

/-! ## A215604.P16222198058921022401

`A227361(2*n+1)%3`
-/

namespace A215604.P16222198058921022401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A227361 (2 * n + 1)) 3

end

end A215604.P16222198058921022401

namespace A215604

/-- `A227361(2*n+1)%3` -/
def P16222198058921022401.Spec : Prop :=
  ∀ n, P16222198058921022401.a n = A215604 n

end A215604

/-! ## A215604.P17137406717207072043

`A274716(2*n+1)%3`
-/

namespace A215604.P17137406717207072043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A274716 (2 * n + 1)) 3

end

end A215604.P17137406717207072043

namespace A215604

/-- `A274716(2*n+1)%3` -/
def P17137406717207072043.Spec : Prop :=
  ∀ n, P17137406717207072043.a n = A215604 n

end A215604

/-! ## A215604.P17053564514325018966

`A234538(A401625(n))`
-/

namespace A215604.P17053564514325018966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234538 (A401625 n).toNat

end

end A215604.P17053564514325018966

namespace A215604

/-- `A234538(A401625(n))` -/
def P17053564514325018966.Spec : Prop :=
  ∀ n, P17053564514325018966.a n = A215604 n

end A215604

/-!
# A215609: Smallest prime p congruent to 1 modulo prime(10^n).

The programs for A215609, there is no canonical definition to state claims against.
-/

/-! ## A215609.P7723069536030001269

`A035095(10^n)`
-/

namespace A215609.P7723069536030001269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035095 (10 ^ n)

end

end A215609.P7723069536030001269

/-!
# A215613: Odd integers n such that 2^n == 2^12 (mod n).

The programs for A215613, there is no canonical definition to state claims against.
-/

/-! ## A215613.P5159765012206417594

`record[A093178(A015937(n+1))]`
-/

namespace A215613.P5159765012206417594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A015937 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215613.P5159765012206417594

/-!
# A215614: Numbers k that are not multiples of 10 and such that sum of digits of k^2 is 7.

The programs for A215614, there is no canonical definition to state claims against.
-/

/-! ## A215614.P12241895714294326720

`A262711(A018065(n))`
-/

namespace A215614.P12241895714294326720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262711 (A018065 n).toNat

end

end A215614.P12241895714294326720

/-!
# A215615: From Wendt's determinant compute sqrt(abs(A048954(n))/(2^n - 1)).

The programs for A215615, there is no canonical definition to state claims against.
-/

/-! ## A215615.P12897383163563494816

`sqrt(abs(A048954(n+1))/(2^(n+1)-1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A215615.P12897383163563494816
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((|A048954 (n + 1)| : ℚ) / ((2 ^ (n + 1) : ℤ) - 1 : ℚ) : ℝ)

end

end A215615.P12897383163563494816

/-! ## A215615.P843592436737264695

`((-1)^n*A048954(n+1)/(2^(n+1)-1))^(1/2)`
-/

namespace A215615.P843592436737264695
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((-1) ^ n * A048954 (n + 1) : ℚ) / ((2 ^ (n + 1) : ℤ) - 1 : ℚ) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A215615.P843592436737264695

/-! ## A215615.P11404878161744394147

`A113949(A261690(n+1)+A019565(n))`
-/

namespace A215615.P11404878161744394147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113949 (A261690 (n + 1) + A019565 n).toNat

end

end A215615.P11404878161744394147

/-!
# A215618: Sum of digits of n^2 is a square.

The programs for A215618, there is no canonical definition to state claims against.
-/

/-! ## A215618.P12036033928180081081

`∩[A061910(n+1), A067251(n+1)]`
-/

namespace A215618.P12036033928180081081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061910 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A215618.P12036033928180081081

/-! ## A215618.P3466669519711946066

`∩[A061910(n+1), A342851(n+1)]`
-/

namespace A215618.P3466669519711946066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061910 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342851 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A215618.P3466669519711946066

/-! ## A215618.P7176214370455375465

`record[A004151(A061910(1+n))]`
-/

namespace A215618.P7176214370455375465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (A061910 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215618.P7176214370455375465

/-! ## A215618.P15580643185259088211

`filter[A061910(n+1), A168184(#)]`
-/

namespace A215618.P15580643185259088211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061910 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168184 (f1 j).toNat = 1) n)

end

end A215618.P15580643185259088211

/-! ## A215618.P15539171748403883731

`eq[char[A061910(n+1)], A040790(n)]`
-/

namespace A215618.P15539171748403883731
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061910 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040790 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A215618.P15539171748403883731

/-! ## A215618.P4306043731130663449

`eq[A010052(n²-A224977(n)), A040790(n)]`
-/

namespace A215618.P4306043731130663449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 ((n ^ 2 : ℤ) - A224977 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040790 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A215618.P4306043731130663449

/-! ## A215618.P10340005806762862871

`lt[A040790(n), A000122(A268227(5*n))]`
-/

namespace A215618.P10340005806762862871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040790 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (A268227 (5 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A215618.P10340005806762862871

/-!
# A215619: a(n) is the number of consecutive terms of A100071, beginning with index n, which are divisible by n.

The programs for A215619, there is no canonical definition to state claims against.
-/

/-! ## A215619.P3743480104306931599

`Δ[A323186(A033951(n+3))]%A248835(n+3)`
-/

namespace A215619.P3743480104306931599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323186 (A033951 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A248835 (n + 3))

end

end A215619.P3743480104306931599

/-!
# A215620: Numbers of apex graphs (graphs which become or remain planar upon the removal of a single vertex) on n vertices.

The programs for A215620, there is no canonical definition to state claims against.
-/

/-! ## A215620.P606260043933017148

`A187947(∑[A245882(n+1)])`
-/

namespace A215620.P606260043933017148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245882 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187947 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A215620.P606260043933017148

/-! ## A215620.P14408353776389378602

`A028310(A076321(n+1)-A324431(n))`
-/

namespace A215620.P14408353776389378602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A076321 (n + 1) - A324431 n).toNat

end

end A215620.P14408353776389378602

/-!
# A215621: Number of nonplanar apex graphs on n vertices.

The programs for A215621, there is no canonical definition to state claims against.
-/

/-! ## A215621.P661869533741434821

`A344235(C(n+3, 7))`
-/

namespace A215621.P661869533741434821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344235 (Nat.choose (n + 3) 7)

end

end A215621.P661869533741434821

/-! ## A215621.P8597619237975946759

`Δ[A090632(C(n+1, 6))]`
-/

namespace A215621.P8597619237975946759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090632 (Nat.choose (n + 1) 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215621.P8597619237975946759

/-! ## A215621.P14124171191169114453

`A111900(∑[(∑[n²]+1)²])`
-/

namespace A215621.P14124171191169114453
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111900 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A215621.P14124171191169114453

/-!
# A215623: G.f. satisfies A(x) = (1 + x*A(x)) * (1 + x*A(x)^4).

The programs for A215623, the canonical program `A215623.P8069688540512797361` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215623 has offset 0).

The definition of A215623 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215623.P8069688540512797361

`∑{#}[n, C(n+3*#+1, #)*C(n+3*#+1, n-#)/(n+3*#+1)]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215623

/-- `∑{#}[n, C(n+3*#+1, #)*C(n+3*#+1, n-#)/(n+3*#+1)]` -/
def P8069688540512797361.Spec : Prop :=
  ∀ n, P8069688540512797361.a n = (A215623 n : ℚ)

end A215623

/-!
# A215624: G.f. satisfies A(x) = (1 + x*A(x)) * (1 + x*A(x)^5).

The programs for A215624, the canonical program `A215624.P4840030478531498154` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215624 has offset 0).

The definition of A215624 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215624.P4840030478531498154

`∑{#}[n, C(n+4*#+1, #)*C(n+4*#+1, n-#)/(n+4*#+1)]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215624

/-- `∑{#}[n, C(n+4*#+1, #)*C(n+4*#+1, n-#)/(n+4*#+1)]` -/
def P4840030478531498154.Spec : Prop :=
  ∀ n, P4840030478531498154.a n = (A215624 n : ℚ)

end A215624

/-!
# A215626: Number of terms in 8th derivative of a function composed with itself n times.

The programs for A215626, the canonical program `A215626.P9792135996459130753` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215626 has offset 1).

The definition of A215626 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215626.P9792135996459130753

`ogf((1+14x-19x^2-4x^3+15x^4-7x^5+x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215626

/-- `ogf((1+14x-19x^2-4x^3+15x^4-7x^5+x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P9792135996459130753.Spec : Prop :=
  ∀ n, P9792135996459130753.a n = A215626 (n + 1)

theorem P9792135996459130753.correct : P9792135996459130753.Spec := by
  intro n
  simp only [A215626, Nat.add_sub_cancel]

end A215626

/-! ## A215626.P14594272912241791062

`A022818(A167487(n+6)+1)`
-/

namespace A215626.P14594272912241791062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022818 (A167487 (n + 6) + 1).toNat

end

end A215626.P14594272912241791062

namespace A215626

/-- `A022818(A167487(n+6)+1)` -/
def P14594272912241791062.Spec : Prop :=
  ∀ n, P14594272912241791062.a n = A215626 (n + 1)

end A215626

/-!
# A215627: Number of terms in 9th derivative of a function composed with itself n times.

The programs for A215627, the canonical program `A215627.P15245189892067732806` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215627 has offset 1).

The definition of A215627 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215627.P15245189892067732806

`ogf((1+21x-24x^2-27x^3+53x^4-28x^5+5x^6)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215627

/-- `ogf((1+21x-24x^2-27x^3+53x^4-28x^5+5x^6)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P15245189892067732806.Spec : Prop :=
  ∀ n, P15245189892067732806.a n = A215627 (n + 1)

theorem P15245189892067732806.correct : P15245189892067732806.Spec := by
  intro n
  simp only [A215627, Nat.add_sub_cancel]

end A215627

/-! ## A215627.P13397032615368255774

`A022818(A133263(n+8)+7)`
-/

namespace A215627.P13397032615368255774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022818 (A133263 (n + 8) + 7).toNat

end

end A215627.P13397032615368255774

namespace A215627

/-- `A022818(A133263(n+8)+7)` -/
def P13397032615368255774.Spec : Prop :=
  ∀ n, P13397032615368255774.a n = A215627 (n + 1)

end A215627

/-!
# A215628: Number of terms in 10th derivative of a function composed with itself n times.

The programs for A215628, the canonical program `A215628.P3353285790781747209` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215628 has offset 1).

The definition of A215628 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215628.P3353285790781747209

`ogf((1+32x-30x^2-83x^3+161x^4-110x^5+34x^6-4x^7)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215628

/-- `ogf((1+32x-30x^2-83x^3+161x^4-110x^5+34x^6-4x^7)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P3353285790781747209.Spec : Prop :=
  ∀ n, P3353285790781747209.a n = A215628 (n + 1)

theorem P3353285790781747209.correct : P3353285790781747209.Spec := by
  intro n
  simp only [A215628, Nat.add_sub_cancel]

end A215628

/-! ## A215628.P8896908872781248810

`A022818(A133263(n+9)+8)`
-/

namespace A215628.P8896908872781248810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022818 (A133263 (n + 9) + 8).toNat

end

end A215628.P8896908872781248810

namespace A215628

/-- `A022818(A133263(n+9)+8)` -/
def P8896908872781248810.Spec : Prop :=
  ∀ n, P8896908872781248810.a n = A215628 (n + 1)

end A215628

/-!
# A215629: n-th derivative of x^(x^((x^x)^x)) at x=1.

The programs for A215629, there is no canonical definition to state claims against.
-/

/-! ## A215629.P17679553965249503163

`A215703(eq[15, A025581(n)])`
-/

namespace A215629.P17679553965249503163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  15

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215703 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A215629.P17679553965249503163

/-!
# A215630: Triangle read by rows: T(n,k) = n^2 - n*k + k^2, 1 <= k <= n.

The programs for A215630, the canonical program `A215630.P11031320249152060517` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215630 has offset 1).

The definition of A215630 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)²-(row(n)+1)*(col(n)+1)+(col(n)+1)²` (program `A215630.P11031320249152060517`, by `A215630.P11031320249152060517.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215630.P11031320249152060517

`(row(n)+1)²-(row(n)+1)*(col(n)+1)+(col(n)+1)²`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215630

/-- `(row(n)+1)²-(row(n)+1)*(col(n)+1)+(col(n)+1)²` -/
def P11031320249152060517.Spec : Prop :=
  ∀ n, P11031320249152060517.a n = A215630 (n + 1)

theorem P11031320249152060517.correct : P11031320249152060517.Spec := by
  intro n
  simp only [A215630, Nat.add_sub_cancel]

end A215630

/-! ## A215630.P18235847479404982539

`∑[Δ[n²]-round(sqrt(2*n))²]`
-/

namespace A215630.P18235847479404982539
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A215630.P18235847479404982539

namespace A215630

/-- `∑[Δ[n²]-round(sqrt(2*n))²]` -/
def P18235847479404982539.Spec : Prop :=
  ∀ n, P18235847479404982539.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P2770348678445933386

`(row(n)+1)²-∑[row(n)-2*col(n)]`
-/

namespace A215630.P2770348678445933386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A215630.P2770348678445933386

namespace A215630

/-- `(row(n)+1)²-∑[row(n)-2*col(n)]` -/
def P2770348678445933386.Spec : Prop :=
  ∀ n, P2770348678445933386.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P1250594585294968828

`Δ[n²]-(row(n)+1-col(n))*col(n)`
-/

namespace A215630.P1250594585294968828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ)

end

end A215630.P1250594585294968828

namespace A215630

/-- `Δ[n²]-(row(n)+1-col(n))*col(n)` -/
def P1250594585294968828.Spec : Prop :=
  ∀ n, P1250594585294968828.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P2665620223713970539

`T(col(n), T(n-1,k))+T(n-1,k)+2*row(n)-col(n)` with `a(0)=1`
-/

namespace A215630.P2665620223713970539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) (SequenceMachineLib.triUp a n) + SequenceMachineLib.triUp a n + (2 * SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

end

end A215630.P2665620223713970539

namespace A215630

/-- `T(col(n), T(n-1,k))+T(n-1,k)+2*row(n)-col(n)` -/
def P2665620223713970539.Spec : Prop :=
  ∀ n, P2665620223713970539.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P6304580853456616780

`(row(n)-col(n))²+(row(n)+1)*(col(n)+1)`
-/

namespace A215630.P6304580853456616780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) ^ 2 + ((SequenceMachineLib.triRow n + 1) * (SequenceMachineLib.triCol n + 1) : ℤ)

end

end A215630.P6304580853456616780

namespace A215630

/-- `(row(n)-col(n))²+(row(n)+1)*(col(n)+1)` -/
def P6304580853456616780.Spec : Prop :=
  ∀ n, P6304580853456616780.a n = A215630 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P6304580853456616780.correct : P6304580853456616780.Spec := by
  intro n
  simp only [A215630, Nat.add_sub_cancel, A215630.P6304580853456616780.a, A215630.P11031320249152060517.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A215630

/-! ## A215630.P16424619909849547862

`2*(n+1)-(col(n)*(row(n)+1-col(n))+1)`
-/

namespace A215630.P16424619909849547862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 1)

end

end A215630.P16424619909849547862

namespace A215630

/-- `2*(n+1)-(col(n)*(row(n)+1-col(n))+1)` -/
def P16424619909849547862.Spec : Prop :=
  ∀ n, P16424619909849547862.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P549310063514248243

`A073254(comp[∑[n]])`
-/

namespace A215630.P549310063514248243
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073254 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A215630.P549310063514248243

namespace A215630

/-- `A073254(comp[∑[n]])` -/
def P549310063514248243.Spec : Prop :=
  ∀ n, P549310063514248243.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P5926163598212012995

`A144216(n+1)+1+n`
-/

namespace A215630.P5926163598212012995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144216 (n + 1) + 1 + (n : ℤ)

end

end A215630.P5926163598212012995

namespace A215630

/-- `A144216(n+1)+1+n` -/
def P5926163598212012995.Spec : Prop :=
  ∀ n, P5926163598212012995.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P5313294649493756538

`2*(n+1)-A128139(n)`
-/

namespace A215630.P5313294649493756538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A128139 n

end

end A215630.P5313294649493756538

namespace A215630

/-- `2*(n+1)-A128139(n)` -/
def P5313294649493756538.Spec : Prop :=
  ∀ n, P5313294649493756538.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P4856360943873401899

`(n+1)²-∑[A168038(n)]`
-/

namespace A215630.P4856360943873401899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A215630.P4856360943873401899

namespace A215630

/-- `(n+1)²-∑[A168038(n)]` -/
def P4856360943873401899.Spec : Prop :=
  ∀ n, P4856360943873401899.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P14127626833177668209

`A176270(n)+A061885(n)`
-/

namespace A215630.P14127626833177668209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176270 n + A061885 n

end

end A215630.P14127626833177668209

namespace A215630

/-- `A176270(n)+A061885(n)` -/
def P14127626833177668209.Spec : Prop :=
  ∀ n, P14127626833177668209.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P2214382656291513546

`A349039(n)+A101447(n)`
-/

namespace A215630.P2214382656291513546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349039 n + A101447 n

end

end A215630.P2214382656291513546

namespace A215630

/-- `A349039(n)+A101447(n)` -/
def P2214382656291513546.Spec : Prop :=
  ∀ n, P2214382656291513546.a n = A215630 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2214382656291513546.correct : P2214382656291513546.Spec := by
  intro n
  simp only [A215630, Nat.add_sub_cancel, A215630.P2214382656291513546.a, A215630.P11031320249152060517.a, A101447, A101447.P4489853314784773764.a, A349039, A349039.P8937323776347289677.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215630

/-! ## A215630.P11483504441731815217

`A051162(n)+A073254(n)+1`
-/

namespace A215630.P11483504441731815217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n + (A073254 n + 1)

end

end A215630.P11483504441731815217

namespace A215630

/-- `A051162(n)+A073254(n)+1` -/
def P11483504441731815217.Spec : Prop :=
  ∀ n, P11483504441731815217.a n = A215630 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11483504441731815217.correct : P11483504441731815217.Spec := by
  intro n
  simp only [A215630, Nat.add_sub_cancel, A215630.P11483504441731815217.a, A215630.P11031320249152060517.a, A051162, A051162.P4484969187050632534.a, A073254, A073254.P5875854829665146571.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215630

/-! ## A215630.P6790289329321224402

`A081493(n+1)+A055630(n)`
-/

namespace A215630.P6790289329321224402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081493 (n + 1) + A055630 n

end

end A215630.P6790289329321224402

namespace A215630

/-- `A081493(n+1)+A055630(n)` -/
def P6790289329321224402.Spec : Prop :=
  ∀ n, P6790289329321224402.a n = A215630 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6790289329321224402.correct : P6790289329321224402.Spec := by
  intro n
  simp only [A215630, Nat.add_sub_cancel, A215630.P6790289329321224402.a, A215630.P11031320249152060517.a, A055630, A055630.P583959239606093080.a, A081493, A081493.P4701708159405145004.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215630

/-! ## A215630.P11773815512117341918

`A094727(n+1)+A073254(n)`
-/

namespace A215630.P11773815512117341918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 (n + 1) + A073254 n

end

end A215630.P11773815512117341918

namespace A215630

/-- `A094727(n+1)+A073254(n)` -/
def P11773815512117341918.Spec : Prop :=
  ∀ n, P11773815512117341918.a n = A215630 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11773815512117341918.correct : P11773815512117341918.Spec := by
  intro n
  simp only [A215630, Nat.add_sub_cancel, A215630.P11773815512117341918.a, A215630.P11031320249152060517.a, A073254, A073254.P5875854829665146571.a, A094727, A094727.P1041695477673985807.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215630

/-! ## A215630.P15284859589167003993

`A185910(n+1)+A091435(n)`
-/

namespace A215630.P15284859589167003993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185910 (n + 1) + A091435 n

end

end A215630.P15284859589167003993

namespace A215630

/-- `A185910(n+1)+A091435(n)` -/
def P15284859589167003993.Spec : Prop :=
  ∀ n, P15284859589167003993.a n = A215630 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15284859589167003993.correct : P15284859589167003993.Spec := by
  intro n
  simp only [A215630, Nat.add_sub_cancel, A215630.P15284859589167003993.a, A215630.P11031320249152060517.a, A091435, A091435.P4633070448187892032.a, A185910, A185910.P7848250070020019282.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215630

/-! ## A215630.P18136959380388721625

`A004201(n+1)-A004247(n)`
-/

namespace A215630.P18136959380388721625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004201 (n + 1) - A004247 n

end

end A215630.P18136959380388721625

namespace A215630

/-- `A004201(n+1)-A004247(n)` -/
def P18136959380388721625.Spec : Prop :=
  ∀ n, P18136959380388721625.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P5502117750370429942

`A064801(n+1)-A059036(n)`
-/

namespace A215630.P5502117750370429942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064801 (n + 1) - A059036 n

end

end A215630.P5502117750370429942

namespace A215630

/-- `A064801(n+1)-A059036(n)` -/
def P5502117750370429942.Spec : Prop :=
  ∀ n, P5502117750370429942.a n = A215630 (n + 1)

end A215630

/-! ## A215630.P10845713301920176762

`A180858(n+1)-A114327(n)`
-/

namespace A215630.P10845713301920176762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180858 (n + 1) - A114327 n

end

end A215630.P10845713301920176762

namespace A215630

/-- `A180858(n+1)-A114327(n)` -/
def P10845713301920176762.Spec : Prop :=
  ∀ n, P10845713301920176762.a n = A215630 (n + 1)

end A215630

/-!
# A215631: Triangle read by rows: T(n,k) = n^2 + n*k + k^2, 1 <= k <= n.

The programs for A215631, the canonical program `A215631.P11491881607154867775` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215631 has offset 1).

The definition of A215631 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)²+(row(n)+1)*(col(n)+1)+(col(n)+1)²` (program `A215631.P11491881607154867775`, by `A215631.P11491881607154867775.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215631.P11491881607154867775

`(row(n)+1)²+(row(n)+1)*(col(n)+1)+(col(n)+1)²`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215631

/-- `(row(n)+1)²+(row(n)+1)*(col(n)+1)+(col(n)+1)²` -/
def P11491881607154867775.Spec : Prop :=
  ∀ n, (P11491881607154867775.a n : ℤ) = A215631 (n + 1)

theorem P11491881607154867775.correct : P11491881607154867775.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel]

end A215631

/-! ## A215631.P264118808615959363

`2*A070216(C(row(n)+1, 2)+col(n)+1)-A215630(C(row(n)+1, 2)+col(n)+1)`
-/

namespace A215631.P264118808615959363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A070216 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) - A215630 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1)

end

end A215631.P264118808615959363

namespace A215631

/-- `2*A070216(C(row(n)+1, 2)+col(n)+1)-A215630(C(row(n)+1, 2)+col(n)+1)` -/
def P264118808615959363.Spec : Prop :=
  ∀ n, P264118808615959363.a n = A215631 (n + 1)

end A215631

/-! ## A215631.P9657291595463316030

`(col(n)+1)²+(col(n)+1)*(row(n)+1)+(row(n)+1)²`
-/

namespace A215631.P9657291595463316030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1) ^ 2 + (SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triRow n + 1) + (SequenceMachineLib.triRow n + 1) ^ 2

end

end A215631.P9657291595463316030

namespace A215631

/-- `(col(n)+1)²+(col(n)+1)*(row(n)+1)+(row(n)+1)²` -/
def P9657291595463316030.Spec : Prop :=
  ∀ n, (P9657291595463316030.a n : ℤ) = A215631 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9657291595463316030.correct : P9657291595463316030.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel, A215631.P9657291595463316030.a, A215631.P11491881607154867775.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A215631

/-! ## A215631.P8090108044634659181

`A070216(n+1)+(row(n)+1)*(col(n)+1)`
-/

namespace A215631.P8090108044634659181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070216 (n + 1) + ((SequenceMachineLib.triRow n + 1) * (SequenceMachineLib.triCol n + 1) : ℤ)

end

end A215631.P8090108044634659181

namespace A215631

/-- `A070216(n+1)+(row(n)+1)*(col(n)+1)` -/
def P8090108044634659181.Spec : Prop :=
  ∀ n, P8090108044634659181.a n = A215631 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8090108044634659181.correct : P8090108044634659181.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel, A215631.P8090108044634659181.a, A215631.P11491881607154867775.a, A070216, A070216.P6220204723387715079.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215631

/-! ## A215631.P5498716493491452934

`A144562(n+1)+A073254(n)`
-/

namespace A215631.P5498716493491452934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) + A073254 n

end

end A215631.P5498716493491452934

namespace A215631

/-- `A144562(n+1)+A073254(n)` -/
def P5498716493491452934.Spec : Prop :=
  ∀ n, P5498716493491452934.a n = A215631 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5498716493491452934.correct : P5498716493491452934.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel, A215631.P5498716493491452934.a, A215631.P11491881607154867775.a, A073254, A073254.P5875854829665146571.a, A144562, A144562.P16025350127225318845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215631

/-! ## A215631.P4082723598037485001

`A075362(n+1)+A070216(n+1)`
-/

namespace A215631.P4082723598037485001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075362 (n + 1) + A070216 (n + 1)

end

end A215631.P4082723598037485001

namespace A215631

/-- `A075362(n+1)+A070216(n+1)` -/
def P4082723598037485001.Spec : Prop :=
  ∀ n, P4082723598037485001.a n = A215631 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4082723598037485001.correct : P4082723598037485001.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel, A215631.P4082723598037485001.a, A215631.P11491881607154867775.a, A070216, A070216.P6220204723387715079.a, A075362, A075362.P14519753816398962141.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215631

/-! ## A215631.P10238980067780868376

`A182491(n+1)+A108872(n+1)`
-/

namespace A215631.P10238980067780868376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182491 (n + 1) + A108872 (n + 1)

end

end A215631.P10238980067780868376

namespace A215631

/-- `A182491(n+1)+A108872(n+1)` -/
def P10238980067780868376.Spec : Prop :=
  ∀ n, P10238980067780868376.a n = A215631 (n + 1)

end A215631

/-! ## A215631.P79185438737368442

`A401672(n+1)-A108872(n+1)`
-/

namespace A215631.P79185438737368442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401672 (n + 1) - A108872 (n + 1)

end

end A215631.P79185438737368442

namespace A215631

/-- `A401672(n+1)-A108872(n+1)` -/
def P79185438737368442.Spec : Prop :=
  ∀ n, P79185438737368442.a n = A215631 (n + 1)

end A215631

/-! ## A215631.P15203997174058876640

`A219069(n+1)/A215630(n+1)`
-/

namespace A215631.P15203997174058876640
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219069 (n + 1) : ℚ) / (A215630 (n + 1) : ℚ)

end

end A215631.P15203997174058876640

namespace A215631

/-- `A219069(n+1)/A215630(n+1)` -/
def P15203997174058876640.Spec : Prop :=
  ∀ n, P15203997174058876640.a n = (A215631 (n + 1) : ℚ)

end A215631

/-! ## A215631.P10337397460858619919

`A108872(n+1)²-A075362(n+1)`
-/

namespace A215631.P10337397460858619919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108872 (n + 1) ^ 2 - A075362 (n + 1)

end

end A215631.P10337397460858619919

namespace A215631

/-- `A108872(n+1)²-A075362(n+1)` -/
def P10337397460858619919.Spec : Prop :=
  ∀ n, P10337397460858619919.a n = A215631 (n + 1)

end A215631

/-! ## A215631.P15421544984222555580

`(A051162(n)+2)²-A075362(n+1)`
-/

namespace A215631.P15421544984222555580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051162 n + 2) ^ 2 - A075362 (n + 1)

end

end A215631.P15421544984222555580

namespace A215631

/-- `(A051162(n)+2)²-A075362(n+1)` -/
def P15421544984222555580.Spec : Prop :=
  ∀ n, P15421544984222555580.a n = A215631 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15421544984222555580.correct : P15421544984222555580.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel, A215631.P15421544984222555580.a, A215631.P11491881607154867775.a, A051162, A051162.P4484969187050632534.a, A075362, A075362.P14519753816398962141.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215631

/-! ## A215631.P5675802078011370277

`A215630(n+1)+2*A075362(n+1)`
-/

namespace A215631.P5675802078011370277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215630 (n + 1) + 2 * A075362 (n + 1)

end

end A215631.P5675802078011370277

namespace A215631

/-- `A215630(n+1)+2*A075362(n+1)` -/
def P5675802078011370277.Spec : Prop :=
  ∀ n, P5675802078011370277.a n = A215631 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5675802078011370277.correct : P5675802078011370277.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel, A215631.P5675802078011370277.a, A215631.P11491881607154867775.a, A075362, A075362.P14519753816398962141.a, A215630, A215630.P11031320249152060517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215631

/-! ## A215631.P9927178889674552297

`2*A070216(n+1)-A215630(n+1)`
-/

namespace A215631.P9927178889674552297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A070216 (n + 1) - A215630 (n + 1)

end

end A215631.P9927178889674552297

namespace A215631

/-- `2*A070216(n+1)-A215630(n+1)` -/
def P9927178889674552297.Spec : Prop :=
  ∀ n, P9927178889674552297.a n = A215631 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9927178889674552297.correct : P9927178889674552297.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel, A215631.P9927178889674552297.a, A215631.P11491881607154867775.a, A070216, A070216.P6220204723387715079.a, A215630, A215630.P11031320249152060517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215631

/-! ## A215631.P8205710097927232369

`(A094727(n+1)+1)²-A075362(n+1)`
-/

namespace A215631.P8205710097927232369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A094727 (n + 1) + 1) ^ 2 - A075362 (n + 1)

end

end A215631.P8205710097927232369

namespace A215631

/-- `(A094727(n+1)+1)²-A075362(n+1)` -/
def P8205710097927232369.Spec : Prop :=
  ∀ n, P8205710097927232369.a n = A215631 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8205710097927232369.correct : P8205710097927232369.Spec := by
  intro n
  simp only [A215631, Nat.add_sub_cancel, A215631.P8205710097927232369.a, A215631.P11491881607154867775.a, A075362, A075362.P14519753816398962141.a, A094727, A094727.P1041695477673985807.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215631

/-! ## A215631.P12533878252484031997

`A108872(n+1)²-(A223544(n+1)+1)`
-/

namespace A215631.P12533878252484031997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108872 (n + 1) ^ 2 - (A223544 (n + 1) + 1)

end

end A215631.P12533878252484031997

namespace A215631

/-- `A108872(n+1)²-(A223544(n+1)+1)` -/
def P12533878252484031997.Spec : Prop :=
  ∀ n, P12533878252484031997.a n = A215631 (n + 1)

end A215631

/-! ## A215631.P12252778147112941554

`(A070216(n+1)+A108872(n+1)²)/2`
-/

namespace A215631.P12252778147112941554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070216 (n + 1) + A108872 (n + 1) ^ 2 : ℚ) / 2

end

end A215631.P12252778147112941554

namespace A215631

/-- `(A070216(n+1)+A108872(n+1)²)/2` -/
def P12252778147112941554.Spec : Prop :=
  ∀ n, P12252778147112941554.a n = (A215631 (n + 1) : ℚ)

end A215631

/-! ## A215631.P5715359655245656994

`A094727(A014132(n+1))²-A075362(n+1)`
-/

namespace A215631.P5715359655245656994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 (A014132 (n + 1)).toNat ^ 2 - A075362 (n + 1)

end

end A215631.P5715359655245656994

namespace A215631

/-- `A094727(A014132(n+1))²-A075362(n+1)` -/
def P5715359655245656994.Spec : Prop :=
  ∀ n, P5715359655245656994.a n = A215631 (n + 1)

end A215631

/-! ## A215631.P12530789937045528749

`A075362(n+1)+A133819(n+1)+A093995(n+1)`
-/

namespace A215631.P12530789937045528749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075362 (n + 1) + (A133819 (n + 1) + A093995 (n + 1))

end

end A215631.P12530789937045528749

namespace A215631

/-- `A075362(n+1)+A133819(n+1)+A093995(n+1)` -/
def P12530789937045528749.Spec : Prop :=
  ∀ n, P12530789937045528749.a n = A215631 (n + 1)

end A215631

/-! ## A215631.P14915178083018516421

`A070216(n+1)+A002024(n+1)*A002260(n+1)`
-/

namespace A215631.P14915178083018516421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070216 (n + 1) + A002024 (n + 1) * A002260 (n + 1)

end

end A215631.P14915178083018516421

namespace A215631

/-- `A070216(n+1)+A002024(n+1)*A002260(n+1)` -/
def P14915178083018516421.Spec : Prop :=
  ∀ n, P14915178083018516421.a n = A215631 (n + 1)

end A215631

/-! ## A215631.P4674928113841752217

`(A002260(n+1)+A002024(n+1))²-A075362(n+1)`
-/

namespace A215631.P4674928113841752217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) + A002024 (n + 1)) ^ 2 - A075362 (n + 1)

end

end A215631.P4674928113841752217

namespace A215631

/-- `(A002260(n+1)+A002024(n+1))²-A075362(n+1)` -/
def P4674928113841752217.Spec : Prop :=
  ∀ n, P4674928113841752217.a n = A215631 (n + 1)

end A215631

/-!
# A215634: a(n) = - 6*a(n-1) - 9*a(n-2) - 3*a(n-3) with a(0)=3, a(1)=-6, a(2)=18.

The programs for A215634, the canonical program `A215634.P5123955411711119068` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215634 has offset 0).

The definition of A215634 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-6*a(n-1)-9*a(n-2)-3*a(n-3)` (program `A215634.P5123955411711119068`, by `A215634.P5123955411711119068.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215634.P714327877521431247

`ogf((3+12x+9x^2)/(1+6x+9x^2+3x^3))`
-/

namespace A215634.P714327877521431247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 12, 9] [1, 6, 9, 3] n

end

end A215634.P714327877521431247

namespace A215634

/-- `ogf((3+12x+9x^2)/(1+6x+9x^2+3x^3))` -/
def P714327877521431247.Spec : Prop :=
  ∀ n, P714327877521431247.a n = A215634 n

/-- Found by the tactic `generating_function`. -/
theorem P714327877521431247.correct : P714327877521431247.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A215634, Nat.add_sub_cancel, A215634.P714327877521431247.a, A215634.P5123955411711119068.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A215634

/-! ## A215634.P5123955411711119068

`-6*a(n-1)-9*a(n-2)-3*a(n-3)` with `a(0)=3, a(1)=-6, a(2)=18`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215634

/-- `-6*a(n-1)-9*a(n-2)-3*a(n-3)` -/
def P5123955411711119068.Spec : Prop :=
  ∀ n, P5123955411711119068.a n = A215634 n

theorem P5123955411711119068.correct : P5123955411711119068.Spec := by
  intro n
  simp only [A215634]

end A215634

/-! ## A215634.P6487503925011111520

`3*(-1)^n*A124292(n+2)`
-/

namespace A215634.P6487503925011111520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (-1) ^ n * A124292 (n + 2)

end

end A215634.P6487503925011111520

namespace A215634

/-- `3*(-1)^n*A124292(n+2)` -/
def P6487503925011111520.Spec : Prop :=
  ∀ n, P6487503925011111520.a n = A215634 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6487503925011111520.correct : P6487503925011111520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215634] [A215634.P6487503925011111520.a, A215634.P5123955411711119068.a] [A124292, A124292.P3982799112335551492.a]

end A215634

/-! ## A215634.P13465445689966329899

`A124292(n+2)*A174971(n)`
-/

namespace A215634.P13465445689966329899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124292 (n + 2) * A174971 n

end

end A215634.P13465445689966329899

namespace A215634

/-- `A124292(n+2)*A174971(n)` -/
def P13465445689966329899.Spec : Prop :=
  ∀ n, P13465445689966329899.a n = A215634 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13465445689966329899.correct : P13465445689966329899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215634] [A215634.P13465445689966329899.a, A215634.P5123955411711119068.a] [A124292, A124292.P3982799112335551492.a, A174971, A174971.P17313138148612007809.a]

end A215634

/-! ## A215634.P1866212429659529423

`3*A124292(n+2)*A033999(n)`
-/

namespace A215634.P1866212429659529423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A124292 (n + 2) * A033999 n

end

end A215634.P1866212429659529423

namespace A215634

/-- `3*A124292(n+2)*A033999(n)` -/
def P1866212429659529423.Spec : Prop :=
  ∀ n, P1866212429659529423.a n = A215634 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1866212429659529423.correct : P1866212429659529423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215634] [A215634.P1866212429659529423.a, A215634.P5123955411711119068.a] [A033999, A033999.P17703899380244199787.a, A124292, A124292.P3982799112335551492.a]

end A215634

/-! ## A215634.P17385585189766494609

`3*(-1)^n*record[A124292(A324346(n))]`
-/

namespace A215634.P17385585189766494609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124292 (A324346 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (-1) ^ n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215634.P17385585189766494609

namespace A215634

/-- `3*(-1)^n*record[A124292(A324346(n))]` -/
def P17385585189766494609.Spec : Prop :=
  ∀ n, P17385585189766494609.a n = A215634 n

end A215634

/-! ## A215634.P317815074005506808

`(A206949(n)+A025192(n))*A174971(n)`
-/

namespace A215634.P317815074005506808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A206949 n + A025192 n) * A174971 n

end

end A215634.P317815074005506808

namespace A215634

/-- `(A206949(n)+A025192(n))*A174971(n)` -/
def P317815074005506808.Spec : Prop :=
  ∀ n, P317815074005506808.a n = A215634 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P317815074005506808.correct : P317815074005506808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215634] [A215634.P317815074005506808.a, A215634.P5123955411711119068.a] [A025192, A025192.P8781029619259186440.a, A174971, A174971.P17313138148612007809.a, A206949, A206949.P16508883200948130887.a]

end A215634

/-!
# A215635: a(n) = - 12*a(n-1) - 54*a(n-2) - 112*a(n-3) - 105*a(n-4) -36*a(n-5) - 2*a(n-6), with a(0)=3, a(1)=-6, a(2)=18, a(3)=-60, a(4)=210, a(5)=-756.

The programs for A215635, the canonical program `A215635.P5305869243514681872` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215635 has offset 0).

The definition of A215635 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215635.P5305869243514681872

`ogf((3+30x+108x^2+168x^3+105x^4+18x^5)/(1+12x+54x^2+112x^3+105x^4+36x^5+2x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215635

/-- `ogf((3+30x+108x^2+168x^3+105x^4+18x^5)/(1+12x+54x^2+112x^3+105x^4+36x^5+2x^6))` -/
def P5305869243514681872.Spec : Prop :=
  ∀ n, P5305869243514681872.a n = A215635 n

theorem P5305869243514681872.correct : P5305869243514681872.Spec := by
  intro n
  simp only [A215635]

end A215635

/-! ## A215635.P4869395272491518772

`((2/n-4)*a(n-1))%A179517(n+1)` with `a(0)=3`
-/

namespace A215635.P4869395272491518772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  Int.tmod (SequenceMachineLib.roundAway ((2 / (n : ℚ) - 4) * (a (n - 1) : ℚ))) (A179517 (n + 1))

end

end A215635.P4869395272491518772

namespace A215635

/-- `((2/n-4)*a(n-1))%A179517(n+1)` -/
def P4869395272491518772.Spec : Prop :=
  ∀ n, P4869395272491518772.a n = A215635 n

end A215635

/-! ## A215635.P2385406594393985096

`∑{#}[n*A063612(n), 3*C(n, #)²]*A033999(n)`
-/

namespace A215635.P2385406594393985096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A063612 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1).toNat, 3 * Nat.choose n k ^ 2 : ℕ) : ℤ) * A033999 n

end

end A215635.P2385406594393985096

namespace A215635

/-- `∑{#}[n*A063612(n), 3*C(n, #)²]*A033999(n)` -/
def P2385406594393985096.Spec : Prop :=
  ∀ n, P2385406594393985096.a n = A215635 n

end A215635

/-! ## A215635.P2242417812237074301

`A143940(A000124(n))*A168491(n)`
-/

namespace A215635.P2242417812237074301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143940 (A000124 n).toNat * A168491 n

end

end A215635.P2242417812237074301

namespace A215635

/-- `A143940(A000124(n))*A168491(n)` -/
def P2242417812237074301.Spec : Prop :=
  ∀ n, P2242417812237074301.a n = A215635 n

end A215635

/-! ## A215635.P3784552168591577978

`A000984(n)*A174971(A174988(n))`
-/

namespace A215635.P3784552168591577978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n * A174971 (A174988 n).toNat

end

end A215635.P3784552168591577978

namespace A215635

/-- `A000984(n)*A174971(A174988(n))` -/
def P3784552168591577978.Spec : Prop :=
  ∀ n, P3784552168591577978.a n = A215635 n

end A215635

/-!
# A215636: a(n) = - 12*a(n-1) - 54*a(n-2) - 112*a(n-3) - 105*a(n-4) - 36*a(n-5) - 2*a(n-6) with a(0)=a(1)=a(2)=0, a(3)=-3, a(4)=24, a(5)=-135.

The programs for A215636, the canonical program `A215636.P12205095618853658239` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215636 has offset 0).

The definition of A215636 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215636.P12205095618853658239

`ogf((-3x^3-12x^4-9x^5)/(1+12x+54x^2+112x^3+105x^4+36x^5+2x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215636

/-- `ogf((-3x^3-12x^4-9x^5)/(1+12x+54x^2+112x^3+105x^4+36x^5+2x^6))` -/
def P12205095618853658239.Spec : Prop :=
  ∀ n, P12205095618853658239.a n = A215636 n

theorem P12205095618853658239.correct : P12205095618853658239.Spec := by
  intro n
  simp only [A215636]

end A215636

/-! ## A215636.P10479859735975216118

`3*A038608(A037953(2*n))`
-/

namespace A215636.P10479859735975216118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A038608 (A037953 (2 * n)).toNat

end

end A215636.P10479859735975216118

namespace A215636

/-- `3*A038608(A037953(2*n))` -/
def P10479859735975216118.Spec : Prop :=
  ∀ n, P10479859735975216118.a n = A215636 n

end A215636

/-! ## A215636.P1968129956038201654

`A110665(n*A231182(2*n))`
-/

namespace A215636.P1968129956038201654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110665 ((n : ℤ) * A231182 (2 * n)).toNat

end

end A215636.P1968129956038201654

namespace A215636

/-- `A110665(n*A231182(2*n))` -/
def P1968129956038201654.Spec : Prop :=
  ∀ n, P1968129956038201654.a n = A215636 n

end A215636

/-!
# A215637: Number of solutions of square array of integers, choosing one prime from each row and column.

The programs for A215637, there is no canonical definition to state claims against.
-/

/-! ## A215637.P6567945076333940457

`A144328(n+1)+round(sqrt(A288562(n)))-1`
-/

namespace A215637.P6567945076333940457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144328 (n + 1) + (SequenceMachineLib.roundAway (Real.sqrt (A288562 n : ℝ)) - 1)

end

end A215637.P6567945076333940457

/-!
# A215638: E.g.f.: Series_Reversion( x/(cos(x) + sin(x)) ).

The programs for A215638, there is no canonical definition to state claims against.
-/

/-! ## A215638.P15812186454177388700

`(n+1)*A215639(n)`
-/

namespace A215638.P15812186454177388700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A215639 n

end

end A215638.P15812186454177388700

/-! ## A215638.P7687076791807932329

`A215639(n)*A220645(∑[n])`
-/

namespace A215638.P7687076791807932329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215639 n * A220645 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A215638.P7687076791807932329

/-! ## A215638.P11761308353957442242

`A215639(n)*A336326(∑[n])`
-/

namespace A215638.P11761308353957442242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215639 n * A336326 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A215638.P11761308353957442242

/-! ## A215638.P11251436132353819815

`A215639(n)*A290632(A000124(n))`
-/

namespace A215638.P11251436132353819815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215639 n * A290632 (A000124 n).toNat

end

end A215638.P11251436132353819815

/-!
# A215639: E.g.f. satisfies: A(x) = cos(x*A(x)) + sin(x*A(x)).

The programs for A215639, there is no canonical definition to state claims against.
-/

/-! ## A215639.P5146197307841073193

`A215638(n+1)/(n+1)`
-/

namespace A215639.P5146197307841073193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215638 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A215639.P5146197307841073193

/-! ## A215639.P11422969907885004066

`(n+1)^-1*A215638(A000027(n+1))`
-/

namespace A215639.P11422969907885004066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (-1 : ℤ) * (A215638 (A000027 (n + 1)).toNat : ℚ)

end

end A215639.P11422969907885004066

/-! ## A215639.P10721503530133842026

`(n+1)^-1*A215638(A187829(n+1))`
-/

namespace A215639.P10721503530133842026
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (-1 : ℤ) * (A215638 (A187829 (n + 1)).toNat : ℚ)

end

end A215639.P10721503530133842026

/-!
# A215640: Sum of divisors of colossally abundant numbers.

The programs for A215640, there is no canonical definition to state claims against.
-/

/-! ## A215640.P12496406413842314685

`A000203(A004490(n+1))`
-/

namespace A215640.P12496406413842314685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A004490 (n + 1)).toNat

end

end A215640.P12496406413842314685

/-! ## A215640.P8764766681374363585

`∑{d}[A002201(n+1), #]`
-/

namespace A215640.P8764766681374363585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002201 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A215640.P8764766681374363585

/-! ## A215640.P10288312230040819691

`∑{d}[A004490(n+1), #]`
-/

namespace A215640.P10288312230040819691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004490 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A215640.P10288312230040819691

/-! ## A215640.P14665735600079634792

`∑{d}[A224078(n+1), #]`
-/

namespace A215640.P14665735600079634792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A215640.P14665735600079634792

/-! ## A215640.P15904290049465578343

`∑{d}[A263572(n+2), #]`
-/

namespace A215640.P15904290049465578343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263572 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A215640.P15904290049465578343

/-!
# A215642: Primes p such that there is no D such that p+D, p-D, p+2*D, p-2*D are all primes.

The programs for A215642, there is no canonical definition to state claims against.
-/

/-! ## A215642.P6392427473209004196

`p?[fp[A093700(n+1)]]`
-/

namespace A215642.P6392427473209004196
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093700 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A215642.P6392427473209004196

/-! ## A215642.P7397279422615211133

`eq[A003415(n), A219866(A207031(n+1))]`
-/

namespace A215642.P7397279422615211133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219866 (A207031 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A215642.P7397279422615211133

/-! ## A215642.P4123158733593705237

`eq[A003415(n), A331039(A359901(n+1))]`
-/

namespace A215642.P4123158733593705237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331039 (A359901 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A215642.P4123158733593705237

/-! ## A215642.P9696764663096542293

`A008578(lt[3, A389657(3*n+2)])`
-/

namespace A215642.P9696764663096542293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389657 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A215642.P9696764663096542293

/-! ## A215642.P1110146712034126924

`eq[A003415(n), A325625(A325597(n+1))]`
-/

namespace A215642.P1110146712034126924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325625 (A325597 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A215642.P1110146712034126924

/-!
# A215643: n-th derivative of x^((x^(x^x))^x) at x=1.

The programs for A215643, there is no canonical definition to state claims against.
-/

/-! ## A215643.P3657362355140378055

`A215703(eq[14, A025581(n)])`
-/

namespace A215643.P3657362355140378055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215703 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A215643.P3657362355140378055

/-!
# A215644: Full spectrum threshold for maximal determinant {+1, -1} matrices: largest order of submatrix for which the full spectrum of absolute determinant values occurs.

The programs for A215644, there is no canonical definition to state claims against.
-/

/-! ## A215644.P11259406130949437533

`A000120(A018700(n+1)*A117433(n))`
-/

namespace A215644.P11259406130949437533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A018700 (n + 1) * A117433 n).toNat

end

end A215644.P11259406130949437533

/-! ## A215644.P8275833779813177679

`A182134(A328692(n)+A074206(3*n))`
-/

namespace A215644.P8275833779813177679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182134 (A328692 n + A074206 (3 * n)).toNat

end

end A215644.P8275833779813177679

/-! ## A215644.P13759809430691570492

`A178487(A332511(n+1))+n-∑[val(n+1, 2)]`
-/

namespace A215644.P13759809430691570492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178487 (A332511 (n + 1)).toNat + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A215644.P13759809430691570492

/-! ## A215644.P10192655121625466747

`A262676(n)+A000120(A034386(n))`
-/

namespace A215644.P10192655121625466747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262676 n + A000120 (A034386 n).toNat

end

end A215644.P10192655121625466747

/-!
# A215646: a(n) = n * (11*n^2 + 6*n + 1) / 6.

The programs for A215646, the canonical program `A215646.P9053808352572474404` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215646 has offset 0).

The definition of A215646 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(11*n²+6*n+1)/6` (program `A215646.P16176681040544614995`, by `A215646.P16176681040544614995.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215646.P16176681040544614995

`n*(11*n²+6*n+1)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A215646.P16176681040544614995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (11 * n ^ 2 + 6 * n + 1) : ℚ) / 6

end

end A215646.P16176681040544614995

namespace A215646

/-- `n*(11*n²+6*n+1)/6` -/
def P16176681040544614995.Spec : Prop :=
  ∀ n, P16176681040544614995.a n = (A215646 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16176681040544614995.correct : P16176681040544614995.Spec := by
  intro n
  simp only [A215646, Nat.add_sub_cancel, A215646.P16176681040544614995.a, A215646.P9053808352572474404.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A215646

/-! ## A215646.P12383055312963751669

`∑[C(5*n, 2)/5]+n^3`
-/

namespace A215646.P12383055312963751669
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (5 * n) 2 : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 3 : ℚ)

end

end A215646.P12383055312963751669

namespace A215646

/-- `∑[C(5*n, 2)/5]+n^3` -/
def P12383055312963751669.Spec : Prop :=
  ∀ n, P12383055312963751669.a n = (A215646 n : ℚ)

end A215646

/-! ## A215646.P6133772436118955131

`(2*n+1)*n²-∑[C(n, 2)]`
-/

namespace A215646.P6133772436118955131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * n ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A215646.P6133772436118955131

namespace A215646

/-- `(2*n+1)*n²-∑[C(n, 2)]` -/
def P6133772436118955131.Spec : Prop :=
  ∀ n, P6133772436118955131.a n = A215646 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6133772436118955131.correct : P6133772436118955131.Spec := by
  sequence_tactic Tactics.keepers_merged [A215646] [A215646.P6133772436118955131.f1, A215646.P6133772436118955131.a, A215646.P9053808352572474404.a] []

end A215646

/-! ## A215646.P9053808352572474404

`(2*n+1)*n²-C(n+1, 3)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215646

/-- `(2*n+1)*n²-C(n+1, 3)` -/
def P9053808352572474404.Spec : Prop :=
  ∀ n, P9053808352572474404.a n = A215646 n

theorem P9053808352572474404.correct : P9053808352572474404.Spec := by
  intro n
  simp only [A215646]

end A215646

/-! ## A215646.P14749908019050011861

`C(2*n+1, 3)+(n+1)*∑[n]`
-/

namespace A215646.P14749908019050011861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) 3 + (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A215646.P14749908019050011861

namespace A215646

/-- `C(2*n+1, 3)+(n+1)*∑[n]` -/
def P14749908019050011861.Spec : Prop :=
  ∀ n, (P14749908019050011861.a n : ℤ) = A215646 n

end A215646

/-! ## A215646.P10238185550237412757

`A132112(n)-n²`
-/

namespace A215646.P10238185550237412757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132112 n - (n ^ 2 : ℤ)

end

end A215646.P10238185550237412757

namespace A215646

/-- `A132112(n)-n²` -/
def P10238185550237412757.Spec : Prop :=
  ∀ n, P10238185550237412757.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10238185550237412757.correct : P10238185550237412757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P10238185550237412757.a, A215646.P9053808352572474404.a] [A132112, A132112.P1760662066795334359.a]

end A215646

/-! ## A215646.P11577520507681247442

`∑[A180223(n)]+n`
-/

namespace A215646.P11577520507681247442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180223 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A215646.P11577520507681247442

namespace A215646

/-- `∑[A180223(n)]+n` -/
def P11577520507681247442.Spec : Prop :=
  ∀ n, P11577520507681247442.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11577520507681247442.correct : P11577520507681247442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P11577520507681247442.f1, A215646.P11577520507681247442.a, A215646.P9053808352572474404.a] [A180223, A180223.P16620297182991990532.a]

end A215646

/-! ## A215646.P3836332899129216112

`A011195(n)-n²²`
-/

namespace A215646.P3836332899129216112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011195 n - ((n ^ 2) ^ 2 : ℤ)

end

end A215646.P3836332899129216112

namespace A215646

/-- `A011195(n)-n²²` -/
def P3836332899129216112.Spec : Prop :=
  ∀ n, P3836332899129216112.a n = A215646 n

/-- Found by the tactic `unfold_references`. -/
theorem P3836332899129216112.correct : P3836332899129216112.Spec := by
  intro n
  simp only [A215646, Nat.add_sub_cancel, A215646.P3836332899129216112.a, A215646.P9053808352572474404.a, A011195, A011195.P7777600683628308277.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A215646

/-! ## A215646.P1904336956366110143

`A004467(n)+n²+n`
-/

namespace A215646.P1904336956366110143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004467 n + (n ^ 2 + n : ℤ)

end

end A215646.P1904336956366110143

namespace A215646

/-- `A004467(n)+n²+n` -/
def P1904336956366110143.Spec : Prop :=
  ∀ n, P1904336956366110143.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1904336956366110143.correct : P1904336956366110143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P1904336956366110143.a, A215646.P9053808352572474404.a] [A004467, A004467.P4989319355349146346.a]

end A215646

/-! ## A215646.P456270138106563195

`∑[A005897(n)-(∑[n+3]-2)]`
-/

namespace A215646.P456270138106563195
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005897 n - (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A215646.P456270138106563195

namespace A215646

/-- `∑[A005897(n)-(∑[n+3]-2)]` -/
def P456270138106563195.Spec : Prop :=
  ∀ n, P456270138106563195.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P456270138106563195.correct : P456270138106563195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P456270138106563195.f2, A215646.P456270138106563195.f1, A215646.P456270138106563195.a, A215646.P9053808352572474404.a] [A005897, A005897.P17448091336519590882.a]

end A215646

/-! ## A215646.P1745816230922929990

`abs(A100149(n+1)-Δ[n²]^3)`
-/

namespace A215646.P1745816230922929990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A100149 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 3|

end

end A215646.P1745816230922929990

namespace A215646

/-- `abs(A100149(n+1)-Δ[n²]^3)` -/
def P1745816230922929990.Spec : Prop :=
  ∀ n, P1745816230922929990.a n = A215646 n

end A215646

/-! ## A215646.P4512322728528492465

`abs(∑[8*n]-∑[A211013(n)]-n)`
-/

namespace A215646.P4512322728528492465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211013 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)|

end

end A215646.P4512322728528492465

namespace A215646

/-- `abs(∑[8*n]-∑[A211013(n)]-n)` -/
def P4512322728528492465.Spec : Prop :=
  ∀ n, P4512322728528492465.a n = A215646 n

end A215646

/-! ## A215646.P17498320132105199515

`abs((2*n+1)²-A100156(n+1))`
-/

namespace A215646.P17498320132105199515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((2 * n + 1) ^ 2 : ℤ) - A100156 (n + 1)|

end

end A215646.P17498320132105199515

namespace A215646

/-- `abs((2*n+1)²-A100156(n+1))` -/
def P17498320132105199515.Spec : Prop :=
  ∀ n, P17498320132105199515.a n = A215646 n

end A215646

/-! ## A215646.P6243857099208899694

`A006002(n)+A000447(n)`
-/

namespace A215646.P6243857099208899694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 n + A000447 n

end

end A215646.P6243857099208899694

namespace A215646

/-- `A006002(n)+A000447(n)` -/
def P6243857099208899694.Spec : Prop :=
  ∀ n, P6243857099208899694.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6243857099208899694.correct : P6243857099208899694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P6243857099208899694.a, A215646.P9053808352572474404.a] [A000447, A000447.P17250821094733215500.a, A006002, A006002.P5274110491547706922.a]

end A215646

/-! ## A215646.P2012108892497490911

`A006331(n)+A004126(n)`
-/

namespace A215646.P2012108892497490911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 n + A004126 n

end

end A215646.P2012108892497490911

namespace A215646

/-- `A006331(n)+A004126(n)` -/
def P2012108892497490911.Spec : Prop :=
  ∀ n, P2012108892497490911.a n = A215646 n

end A215646

/-! ## A215646.P2855030292507146882

`A011379(n)+A004068(n)`
-/

namespace A215646.P2855030292507146882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011379 n + A004068 n

end

end A215646.P2855030292507146882

namespace A215646

/-- `A011379(n)+A004068(n)` -/
def P2855030292507146882.Spec : Prop :=
  ∀ n, P2855030292507146882.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2855030292507146882.correct : P2855030292507146882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P2855030292507146882.a, A215646.P9053808352572474404.a] [A004068, A004068.P10357954129654491446.a, A011379, A011379.P13170028565952122956.a]

end A215646

/-! ## A215646.P4587866729592890604

`A050441(n)+A000096(n)`
-/

namespace A215646.P4587866729592890604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050441 n + A000096 n

end

end A215646.P4587866729592890604

namespace A215646

/-- `A050441(n)+A000096(n)` -/
def P4587866729592890604.Spec : Prop :=
  ∀ n, P4587866729592890604.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4587866729592890604.correct : P4587866729592890604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P4587866729592890604.a, A215646.P9053808352572474404.a] [A000096, A000096.P6925830517264718723.a, A050441, A050441.P18240807059032482677.a]

end A215646

/-! ## A215646.P10390918029854980890

`A268684(n)+A006003(n)`
-/

namespace A215646.P10390918029854980890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268684 n + A006003 n

end

end A215646.P10390918029854980890

namespace A215646

/-- `A268684(n)+A006003(n)` -/
def P10390918029854980890.Spec : Prop :=
  ∀ n, P10390918029854980890.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10390918029854980890.correct : P10390918029854980890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P10390918029854980890.a, A215646.P9053808352572474404.a] [A006003, A006003.P11212673743670392388.a, A268684, A268684.P10617599458103783090.f1, A268684.P10617599458103783090.a]

end A215646

/-! ## A215646.P2242322034831634425

`A162148(n)+A152015(n)`
-/

namespace A215646.P2242322034831634425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162148 n + A152015 n

end

end A215646.P2242322034831634425

namespace A215646

/-- `A162148(n)+A152015(n)` -/
def P2242322034831634425.Spec : Prop :=
  ∀ n, P2242322034831634425.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2242322034831634425.correct : P2242322034831634425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P2242322034831634425.a, A215646.P9053808352572474404.a] [A152015, A152015.P10693124433547333661.a, A162148, A162148.P5430377255311413739.a]

end A215646

/-! ## A215646.P3148589609620894857

`A162147(n)+A160378(n)`
-/

namespace A215646.P3148589609620894857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162147 n + A160378 n

end

end A215646.P3148589609620894857

namespace A215646

/-- `A162147(n)+A160378(n)` -/
def P3148589609620894857.Spec : Prop :=
  ∀ n, P3148589609620894857.a n = A215646 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3148589609620894857.correct : P3148589609620894857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215646] [A215646.P3148589609620894857.a, A215646.P9053808352572474404.a] [A160378, A160378.P10733098556939573286.a, A162147, A162147.P15035152424134388892.a]

end A215646

/-!
# A215648: G.f. satisfies: A(x) = 1 + x*A(x)^2 + 3*x^2*A'(x)*A(x).

The programs for A215648, there is no canonical definition to state claims against.
-/

/-! ## A215648.P17079364477451018680

`A267827(n)/2^n`
-/

namespace A215648.P17079364477451018680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267827 n : ℚ) / (2 ^ n : ℚ)

end

end A215648.P17079364477451018680

/-! ## A215648.P14430636621148656091

`A291843(A077043(2*n+1)+A000007(n))/2^n`
-/

namespace A215648.P14430636621148656091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291843 (A077043 (2 * n + 1) + A000007 n).toNat : ℚ) / (2 ^ n : ℚ)

end

end A215648.P14430636621148656091

/-! ## A215648.P4499526250837522136

`A291843(A077043(2*n+1)%A008528(n))/2^n`
-/

namespace A215648.P4499526250837522136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291843 (Int.tmod (A077043 (2 * n + 1)) (A008528 n)).toNat : ℚ) / (2 ^ n : ℚ)

end

end A215648.P4499526250837522136

/-!
# A215649: Reversals of tribonacci numbers (sorted).

The programs for A215649, there is no canonical definition to state claims against.
-/

/-! ## A215649.P6385964613731530900

`A220419(or(6, A199231(n+1)))`
-/

namespace A215649.P6385964613731530900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220419 (Int.lor 6 (A199231 (n + 1))).toNat

end

end A215649.P6385964613731530900

/-! ## A215649.P16214927788814496799

`A102118(lt[A102118(n), A017911(n)])`
-/

namespace A215649.P16214927788814496799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102118 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017911 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102118 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A215649.P16214927788814496799

/-!
# A215652: Exponential Riordan array [exp(x*exp(-x)),x].

The programs for A215652, the canonical program `A215652.P8169846766172841681` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215652 has offset 0).

The definition of A215652 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215652.P8169846766172841681

`C(row(n), col(n))*A003725(row(n)-col(n))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A215652

/-- `C(row(n), col(n))*A003725(row(n)-col(n))` -/
def P8169846766172841681.Spec : Prop :=
  ∀ n, P8169846766172841681.a n = A215652 n

theorem P8169846766172841681.correct : P8169846766172841681.Spec := by
  intro n
  simp only [A215652]

end A215652

/-! ## A215652.P14147390537900572601

`A007318(n)*A003725(row(n)-col(n))`
-/

namespace A215652.P14147390537900572601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A003725 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A215652.P14147390537900572601

namespace A215652

/-- `A007318(n)*A003725(row(n)-col(n))` -/
def P14147390537900572601.Spec : Prop :=
  ∀ n, P14147390537900572601.a n = A215652 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14147390537900572601.correct : P14147390537900572601.Spec := by
  sequence_tactic Tactics.offset_window_closers [A215652] [A215652.P14147390537900572601.a, A215652.P8169846766172841681.a] []

end A215652

/-! ## A215652.P12621147984594924431

`A007318(n)*A003725(A025581(n))`
-/

namespace A215652.P12621147984594924431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A003725 (A025581 n).toNat

end

end A215652.P12621147984594924431

namespace A215652

/-- `A007318(n)*A003725(A025581(n))` -/
def P12621147984594924431.Spec : Prop :=
  ∀ n, P12621147984594924431.a n = A215652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12621147984594924431.correct : P12621147984594924431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215652] [A215652.P12621147984594924431.a, A215652.P8169846766172841681.a] [A003725, A003725.P9136105309684254053.f1, A003725.P9136105309684254053.a, A007318, A007318.P11755526479805562006.a, A025581, A025581.P16112744757063613497.a]

end A215652

/-! ## A215652.P14144916647965985205

`A130595(n)*A292952(A025581(n))`
-/

namespace A215652.P14144916647965985205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n * A292952 (A025581 n).toNat

end

end A215652.P14144916647965985205

namespace A215652

/-- `A130595(n)*A292952(A025581(n))` -/
def P14144916647965985205.Spec : Prop :=
  ∀ n, P14144916647965985205.a n = A215652 n

end A215652

/-! ## A215652.P1356667096170954700

`abs(A108086(n))*A003725(A025581(n))`
-/

namespace A215652.P1356667096170954700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n| * A003725 (A025581 n).toNat

end

end A215652.P1356667096170954700

namespace A215652

/-- `abs(A108086(n))*A003725(A025581(n))` -/
def P1356667096170954700.Spec : Prop :=
  ∀ n, P1356667096170954700.a n = A215652 n

end A215652

/-! ## A215652.P577402356318913118

`(A014473(n)+1)*A003725(A025581(n))`
-/

namespace A215652.P577402356318913118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A003725 (A025581 n).toNat

end

end A215652.P577402356318913118

namespace A215652

/-- `(A014473(n)+1)*A003725(A025581(n))` -/
def P577402356318913118.Spec : Prop :=
  ∀ n, P577402356318913118.a n = A215652 n

end A215652

/-! ## A215652.P8651990067843714922

`A003725(A025581(n))/2*A028326(n)`
-/

namespace A215652.P8651990067843714922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003725 (A025581 n).toNat : ℚ) / 2 * (A028326 n : ℚ)

end

end A215652.P8651990067843714922

namespace A215652

/-- `A003725(A025581(n))/2*A028326(n)` -/
def P8651990067843714922.Spec : Prop :=
  ∀ n, P8651990067843714922.a n = (A215652 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8651990067843714922.correct : P8651990067843714922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215652] [A215652.P8651990067843714922.a, A215652.P8169846766172841681.a] [A003725, A003725.P9136105309684254053.f1, A003725.P9136105309684254053.a, A025581, A025581.P16112744757063613497.a, A028326, A028326.P7676793339942299677.a]

end A215652

/-! ## A215652.P14008445566012948816

`ceil(A124927(n)/2)*A003725(A025581(n))`
-/

namespace A215652.P14008445566012948816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A124927 n : ℚ) / 2⌉ * A003725 (A025581 n).toNat

end

end A215652.P14008445566012948816

namespace A215652

/-- `ceil(A124927(n)/2)*A003725(A025581(n))` -/
def P14008445566012948816.Spec : Prop :=
  ∀ n, P14008445566012948816.a n = A215652 n

end A215652

/-! ## A215652.P16148722331606206280

`A003725(A025581(n))*A004526(A028326(n))`
-/

namespace A215652.P16148722331606206280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003725 (A025581 n).toNat * A004526 (A028326 n).toNat

end

end A215652.P16148722331606206280

namespace A215652

/-- `A003725(A025581(n))*A004526(A028326(n))` -/
def P16148722331606206280.Spec : Prop :=
  ∀ n, P16148722331606206280.a n = A215652 n

end A215652

/-!
# A215653: a(n) = smallest positive m such that m^2 = 1+k*n with positive k.

The programs for A215653, there is no canonical definition to state claims against.
-/

/-! ## A215653.P5917596679781332700

`sqrt(A061369(n+1))`
-/

namespace A215653.P5917596679781332700
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A061369 (n + 1) : ℝ)

end

end A215653.P5917596679781332700

/-! ## A215653.P1065096936174039548

`sqrt(1+(n+1)*A076942(n+1))`
-/

namespace A215653.P1065096936174039548
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (1 + (n + 1 : ℤ) * A076942 (n + 1) : ℝ)

end

end A215653.P1065096936174039548

/-! ## A215653.P10467105643018870450

`A070667(n+1)+C(2, n²)`
-/

namespace A215653.P10467105643018870450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 (n + 1) + (Nat.choose 2 (n ^ 2) : ℤ)

end

end A215653.P10467105643018870450

/-! ## A215653.P11783771507713952366

`round(sqrt((n+1)*A076942(n+1)))`
-/

namespace A215653.P11783771507713952366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((n + 1 : ℤ) * A076942 (n + 1) : ℝ))

end

end A215653.P11783771507713952366

/-! ## A215653.P7468362981151873465

`A070667((n+1)*C(2, n+1)+n+1)`
-/

namespace A215653.P7468362981151873465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 ((n + 1) * Nat.choose 2 (n + 1) + n + 1)

end

end A215653.P7468362981151873465

/-! ## A215653.P3407776469624561327

`A130706(n)+A070667(n+1)`
-/

namespace A215653.P3407776469624561327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n + A070667 (n + 1)

end

end A215653.P3407776469624561327

/-! ## A215653.P8850066905215356705

`gcd(6, A000040(n+1))*A070667(n+1)`
-/

namespace A215653.P8850066905215356705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 6 (A000040 (n + 1)) : ℤ) * A070667 (n + 1)

end

end A215653.P8850066905215356705

/-! ## A215653.P16588988179487605916

`A254667(A070667(n+1))+A254667(n)-n`
-/

namespace A215653.P16588988179487605916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 (A070667 (n + 1)).toNat + (A254667 n - (n : ℤ))

end

end A215653.P16588988179487605916

/-! ## A215653.P2794263535865980101

`A070667(n+1)+A000122(A280873(n))`
-/

namespace A215653.P2794263535865980101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070667 (n + 1) + A000122 (A280873 n).toNat

end

end A215653.P2794263535865980101

/-!
# A215654: G.f. satisfies: A(x) = (1 + x*A(x)^2) * (1 + x*A(x)^3).

The programs for A215654, the canonical program `A215654.P2334417379226655338` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215654 has offset 0).

The definition of A215654 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215654.P2334417379226655338

`1/(2*n+1)*∑{#}[n, C(2*n+#, #)*C(2*n+#+1, n-#)]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215654

/-- `1/(2*n+1)*∑{#}[n, C(2*n+#, #)*C(2*n+#+1, n-#)]` -/
def P2334417379226655338.Spec : Prop :=
  ∀ n, P2334417379226655338.a n = (A215654 n : ℚ)

end A215654

/-! ## A215654.P4603174490664048676

`A245049(∑[n+3])`
-/

namespace A215654.P4603174490664048676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245049 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A215654.P4603174490664048676

namespace A215654

/-- `A245049(∑[n+3])` -/
def P4603174490664048676.Spec : Prop :=
  ∀ n, P4603174490664048676.a n = A215654 n

end A215654

/-! ## A215654.P4189207750825005093

`record[gcd(A141432(n+2), A245049(n))]`
-/

namespace A215654.P4189207750825005093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A141432 (n + 2)) (A245049 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215654.P4189207750825005093

namespace A215654

/-- `record[gcd(A141432(n+2), A245049(n))]` -/
def P4189207750825005093.Spec : Prop :=
  ∀ n, (P4189207750825005093.a n : ℤ) = A215654 n

end A215654

/-! ## A215654.P10356881450877964801

`record[A245049(A027379(A008624(n)))]`
-/

namespace A215654.P10356881450877964801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245049 (A027379 (A008624 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215654.P10356881450877964801

namespace A215654

/-- `record[A245049(A027379(A008624(n)))]` -/
def P10356881450877964801.Spec : Prop :=
  ∀ n, P10356881450877964801.a n = A215654 n

end A215654

/-! ## A215654.P3886551045912430356

`record[A245049(A055998(A057979(n)))]`
-/

namespace A215654.P3886551045912430356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245049 (A055998 (A057979 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215654.P3886551045912430356

namespace A215654

/-- `record[A245049(A055998(A057979(n)))]` -/
def P3886551045912430356.Spec : Prop :=
  ∀ n, P3886551045912430356.a n = A215654 n

end A215654

/-! ## A215654.P153714571622533686

`record[A245049(A055998(A273943(n)))]`
-/

namespace A215654.P153714571622533686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245049 (A055998 (A273943 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215654.P153714571622533686

namespace A215654

/-- `record[A245049(A055998(A273943(n)))]` -/
def P153714571622533686.Spec : Prop :=
  ∀ n, P153714571622533686.a n = A215654 n

end A215654

/-! ## A215654.P5440646678795548843

`record[A245049(A027379(A055396(n+1)))]`
-/

namespace A215654.P5440646678795548843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245049 (A027379 (A055396 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215654.P5440646678795548843

namespace A215654

/-- `record[A245049(A027379(A055396(n+1)))]` -/
def P5440646678795548843.Spec : Prop :=
  ∀ n, P5440646678795548843.a n = A215654 n

end A215654

/-! ## A215654.P18199490074825632909

`record[A245049(A055998(A211316(n+2)))]`
-/

namespace A215654.P18199490074825632909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245049 (A055998 (A211316 (n + 2)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215654.P18199490074825632909

namespace A215654

/-- `record[A245049(A055998(A211316(n+2)))]` -/
def P18199490074825632909.Spec : Prop :=
  ∀ n, P18199490074825632909.a n = A215654 n

end A215654

/-!
# A215655: Irregular triangle read by rows: reading the n-th row describes all the numbers seen in the triangle up to the end of the n-th row.

The programs for A215655, the canonical program `A215655.P274844341247519406` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215655 has offset 1).

The definition of A215655 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 110 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A215655.P274844341247519406

`2*A057555(xor(1, n)+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A215655

/-- `2*A057555(xor(1, n)+1)` -/
def P274844341247519406.Spec : Prop :=
  ∀ n, P274844341247519406.a n = A215655 (n + 1)

theorem P274844341247519406.correct : P274844341247519406.Spec := by
  intro n
  simp only [A215655, Nat.add_sub_cancel]

end A215655

/-! ## A215655.P12536551084825592824

`2*A088226(comp[n²]+1)`
-/

namespace A215655.P12536551084825592824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088226 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A215655.P12536551084825592824

namespace A215655

/-- `2*A088226(comp[n²]+1)` -/
def P12536551084825592824.Spec : Prop :=
  ∀ n, P12536551084825592824.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P638956195689261331

`2*(A057554(xor(1, n)+1)+1)`
-/

namespace A215655.P638956195689261331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A057554 (Nat.xor 1 n + 1) + 1)

end

end A215655.P638956195689261331

namespace A215655

/-- `2*(A057554(xor(1, n)+1)+1)` -/
def P638956195689261331.Spec : Prop :=
  ∀ n, P638956195689261331.a n = A215655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P638956195689261331.correct : P638956195689261331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215655] [A215655.P638956195689261331.a, A215655.P274844341247519406.a] [A057554, A057554.P2016188426634242539.a, A057555, A057555.P16292502493182197962.a, A036561, A036561.P15934191307956815672.a]

end A215655

/-! ## A215655.P15606694307391035449

`2*A057555(and(2, gcd(2, n))+n)`
-/

namespace A215655.P15606694307391035449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A057555 (Nat.land 2 (Nat.gcd 2 n) + n)

end

end A215655.P15606694307391035449

namespace A215655

/-- `2*A057555(and(2, gcd(2, n))+n)` -/
def P15606694307391035449.Spec : Prop :=
  ∀ n, P15606694307391035449.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P13244475105767664455

`2*A057555((-1)^n+n+1)`
-/

namespace A215655.P13244475105767664455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A057555 ((-1) ^ n + (n + 1 : ℤ)).toNat

end

end A215655.P13244475105767664455

namespace A215655

/-- `2*A057555((-1)^n+n+1)` -/
def P13244475105767664455.Spec : Prop :=
  ∀ n, P13244475105767664455.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P14722695734249375410

`A319929(round(sqrt(n+1))²+1+n)`
-/

namespace A215655.P14722695734249375410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319929 (SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)) ^ 2 + 1 + (n : ℤ)).toNat

end

end A215655.P14722695734249375410

namespace A215655

/-- `A319929(round(sqrt(n+1))²+1+n)` -/
def P14722695734249375410.Spec : Prop :=
  ∀ n, P14722695734249375410.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P16096132252242552670

`A005843(A057555(xor(1, n)+1))`
-/

namespace A215655.P16096132252242552670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A057555 (Nat.xor 1 n + 1)).toNat

end

end A215655.P16096132252242552670

namespace A215655

/-- `A005843(A057555(xor(1, n)+1))` -/
def P16096132252242552670.Spec : Prop :=
  ∀ n, P16096132252242552670.a n = A215655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16096132252242552670.correct : P16096132252242552670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215655] [A215655.P16096132252242552670.a, A215655.P274844341247519406.a] [A005843, A005843.P3167286115683555970.a, A057555, A057555.P16292502493182197962.a, A057554, A057554.P2016188426634242539.a, A036561, A036561.P15934191307956815672.a]

end A215655

/-! ## A215655.P16256893067964845903

`filter[A319929(n+1), A144608(#)]`
-/

namespace A215655.P16256893067964845903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144608 (f1 j).toNat = 1) n)

end

end A215655.P16256893067964845903

namespace A215655

/-- `filter[A319929(n+1), A144608(#)]` -/
def P16256893067964845903.Spec : Prop :=
  ∀ n, P16256893067964845903.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P6697417268861689101

`A004275(A057555(xor(1, n)+1)+1)`
-/

namespace A215655.P6697417268861689101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A057555 (Nat.xor 1 n + 1) + 1).toNat

end

end A215655.P6697417268861689101

namespace A215655

/-- `A004275(A057555(xor(1, n)+1)+1)` -/
def P6697417268861689101.Spec : Prop :=
  ∀ n, P6697417268861689101.a n = A215655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6697417268861689101.correct : P6697417268861689101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215655] [A215655.P6697417268861689101.a, A215655.P274844341247519406.a] [A004275, A004275.P15310428355396401406.a, A057555, A057555.P16292502493182197962.a, A057554, A057554.P2016188426634242539.a, A036561, A036561.P15934191307956815672.a]

end A215655

/-! ## A215655.P4678517452291734465

`2*A057554(lt[2, A074294(n+1)])`
-/

namespace A215655.P4678517452291734465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074294 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A057554 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A215655.P4678517452291734465

namespace A215655

/-- `2*A057554(lt[2, A074294(n+1)])` -/
def P4678517452291734465.Spec : Prop :=
  ∀ n, P4678517452291734465.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P10821541200870403447

`2*A181118(n+1)`
-/

namespace A215655.P10821541200870403447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A181118 (n + 1)

end

end A215655.P10821541200870403447

namespace A215655

/-- `2*A181118(n+1)` -/
def P10821541200870403447.Spec : Prop :=
  ∀ n, P10821541200870403447.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P13035976498586683822

`A181118(A000027(n+1))+A181118(n+1)`
-/

namespace A215655.P13035976498586683822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181118 (A000027 (n + 1)).toNat + A181118 (n + 1)

end

end A215655.P13035976498586683822

namespace A215655

/-- `A181118(A000027(n+1))+A181118(n+1)` -/
def P13035976498586683822.Spec : Prop :=
  ∀ n, P13035976498586683822.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P1750856097183491388

`A005408(A181118(n+1)+n)-A005408(n)`
-/

namespace A215655.P1750856097183491388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A181118 (n + 1) + (n : ℤ)).toNat - A005408 n

end

end A215655.P1750856097183491388

namespace A215655

/-- `A005408(A181118(n+1)+n)-A005408(n)` -/
def P1750856097183491388.Spec : Prop :=
  ∀ n, P1750856097183491388.a n = A215655 (n + 1)

end A215655

/-! ## A215655.P7856809958986836835

`2*sqrt(A269845(n+1))`
-/

namespace A215655.P7856809958986836835
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (A269845 (n + 1) : ℝ)

end

end A215655.P7856809958986836835

namespace A215655

/-- `2*sqrt(A269845(n+1))` -/
def P7856809958986836835.Spec : Prop :=
  ∀ n, P7856809958986836835.a n = (A215655 (n + 1) : ℝ)

end A215655

/-! ## A215655.P10212312852452548283

`A000267(A269845(n+1))`
-/

namespace A215655.P10212312852452548283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A269845 (n + 1)).toNat

end

end A215655.P10212312852452548283

namespace A215655

/-- `A000267(A269845(n+1))` -/
def P10212312852452548283.Spec : Prop :=
  ∀ n, P10212312852452548283.a n = A215655 (n + 1)

end A215655

/-!
# A215659: Values of k such that k*(k - 1) is a primorial number.

The programs for A215659, there is no canonical definition to state claims against.
-/

/-! ## A215659.P4661605971931830101

`C(a(n-3)^(n-2)+4, 4)` with `a(0)=2, a(1)=3, a(2)=6`
-/

namespace A215659.P4661605971931830101
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 6] fun n a =>
  Nat.choose (SequenceMachineLib.roundAway ((a (n - 3) : ℚ) ^ ((n : ℤ) - 2 : ℤ) + 4)).toNat 4

end

end A215659.P4661605971931830101

/-!
# A215661: G.f. satisfies A(x) = (1 + 2*x*A(x)) * (1 + x*A(x)^2).

The programs for A215661, the canonical program `A215661.P16156806806661648954` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215661 has offset 0).

The definition of A215661 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215661.P16156806806661648954

`∑{#}[n, 2^(n-#)*C(n+#+1, #)*C(n+#+1, n-#)/(n+#+1)]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215661

/-- `∑{#}[n, 2^(n-#)*C(n+#+1, #)*C(n+#+1, n-#)/(n+#+1)]` -/
def P16156806806661648954.Spec : Prop :=
  ∀ n, P16156806806661648954.a n = (A215661 n : ℚ)

end A215661

/-!
# A215663: Floor(R(10^n)) - pi(10^n), where pi(x) is the number of primes <= x, R(x) = Sum_{ k>=1 } ((mu(k)/k) * li(x^(1/k))) and li(x) is the Cauchy principal value of the integral from 0 to x of dt/log(t).

The programs for A215663, there is no canonical definition to state claims against.
-/

/-! ## A215663.P7357934608671641391

`A057794(n+1)-A000035(A000108(n))`
-/

namespace A215663.P7357934608671641391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057794 (n + 1) - A000035 (A000108 n).toNat

end

end A215663.P7357934608671641391

/-! ## A215663.P7270004882794354068

`A057794(n+1)-A010054(A001783(n+1))`
-/

namespace A215663.P7270004882794354068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057794 (n + 1) - A010054 (A001783 (n + 1)).toNat

end

end A215663.P7270004882794354068

/-! ## A215663.P17616990286651944718

`∑[-A228114(n+1)]-A000035(A000108(n))`
-/

namespace A215663.P17616990286651944718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A228114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000035 (A000108 n).toNat

end

end A215663.P17616990286651944718

/-! ## A215663.P17469156112343803323

`A057794(n+1)-A355449(A059991(n+1)²)`
-/

namespace A215663.P17469156112343803323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057794 (n + 1) - A355449 (A059991 (n + 1) ^ 2).toNat

end

end A215663.P17469156112343803323

/-! ## A215663.P5211764166097702787

`A057794(n+1)-A355449(A059991(2*(n+1)))`
-/

namespace A215663.P5211764166097702787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057794 (n + 1) - A355449 (A059991 (2 * (n + 1))).toNat

end

end A215663.P5211764166097702787

/-!
# A215664: a(n) = 3*a(n-2) - a(n-3), with a(0)=3, a(1)=0, and a(2)=6.

The programs for A215664, the canonical program `A215664.P3254738772426812652` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215664 has offset 0).

The definition of A215664 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-2)-a(n-3)` (program `A215664.P3254738772426812652`, by `A215664.P3254738772426812652.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215664.P15687109445050055774

`ogf((3-3x^2)/(1-3x^2+x^3))`
-/

namespace A215664.P15687109445050055774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, -3] [1, 0, -3, 1] n

end

end A215664.P15687109445050055774

namespace A215664

/-- `ogf((3-3x^2)/(1-3x^2+x^3))` -/
def P15687109445050055774.Spec : Prop :=
  ∀ n, P15687109445050055774.a n = A215664 n

/-- Found by the tactic `generating_function`. -/
theorem P15687109445050055774.correct : P15687109445050055774.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A215664, Nat.add_sub_cancel, A215664.P15687109445050055774.a, A215664.P3254738772426812652.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A215664

/-! ## A215664.P3254738772426812652

`3*a(n-2)-a(n-3)` with `a(0)=3, a(1)=0, a(2)=6`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215664

/-- `3*a(n-2)-a(n-3)` -/
def P3254738772426812652.Spec : Prop :=
  ∀ n, P3254738772426812652.a n = A215664 n

theorem P3254738772426812652.correct : P3254738772426812652.Spec := by
  intro n
  simp only [A215664]

end A215664

/-! ## A215664.P17249455255107072402

`a(n-2)+a(n-2)+a(n-2)-a(n-3)` with `a(0)=3, a(1)=0, a(2)=6`
-/

namespace A215664.P17249455255107072402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 0, 6] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) - a (n - 3)))

end

end A215664.P17249455255107072402

namespace A215664

/-- `a(n-2)+a(n-2)+a(n-2)-a(n-3)` -/
def P17249455255107072402.Spec : Prop :=
  ∀ n, P17249455255107072402.a n = A215664 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17249455255107072402.correct : P17249455255107072402.Spec := by
  intro n
  simp only [A215664, Nat.add_sub_cancel, A215664.P17249455255107072402.a, A215664.P3254738772426812652.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A215664

/-! ## A215664.P3746493985813754632

`a(n-2)-(a(n-3)-a(n-2)-a(n-2))` with `a(0)=3, a(1)=0, a(2)=6`
-/

namespace A215664.P3746493985813754632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 0, 6] fun n a =>
  a (n - 2) - (a (n - 3) - a (n - 2) - a (n - 2))

end

end A215664.P3746493985813754632

namespace A215664

/-- `a(n-2)-(a(n-3)-a(n-2)-a(n-2))` -/
def P3746493985813754632.Spec : Prop :=
  ∀ n, P3746493985813754632.a n = A215664 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3746493985813754632.correct : P3746493985813754632.Spec := by
  intro n
  simp only [A215664, Nat.add_sub_cancel, A215664.P3746493985813754632.a, A215664.P3254738772426812652.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A215664

/-! ## A215664.P11197744001384024883

`A174971(n)*A188048(n)`
-/

namespace A215664.P11197744001384024883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174971 n * A188048 n

end

end A215664.P11197744001384024883

namespace A215664

/-- `A174971(n)*A188048(n)` -/
def P11197744001384024883.Spec : Prop :=
  ∀ n, P11197744001384024883.a n = A215664 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11197744001384024883.correct : P11197744001384024883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215664] [A215664.P11197744001384024883.a, A215664.P3254738772426812652.a] [A174971, A174971.P17313138148612007809.a, A188048, A188048.P15387653882527825682.a]

end A215664

/-! ## A215664.P9684785730002093347

`3*A033999(n)*A188048(n)`
-/

namespace A215664.P9684785730002093347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A033999 n * A188048 n

end

end A215664.P9684785730002093347

namespace A215664

/-- `3*A033999(n)*A188048(n)` -/
def P9684785730002093347.Spec : Prop :=
  ∀ n, P9684785730002093347.a n = A215664 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9684785730002093347.correct : P9684785730002093347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215664] [A215664.P9684785730002093347.a, A215664.P3254738772426812652.a] [A033999, A033999.P17703899380244199787.a, A188048, A188048.P15387653882527825682.a]

end A215664

/-! ## A215664.P9743533561560395006

`A174971(n)*A187497(A008585(n)+1)`
-/

namespace A215664.P9743533561560395006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174971 n * A187497 (A008585 n + 1).toNat

end

end A215664.P9743533561560395006

namespace A215664

/-- `A174971(n)*A187497(A008585(n)+1)` -/
def P9743533561560395006.Spec : Prop :=
  ∀ n, P9743533561560395006.a n = A215664 n

end A215664

/-! ## A215664.P14875019086025984883

`A214699(n+1)+A215665(n)+A214699(n)`
-/

namespace A215664.P14875019086025984883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214699 (n + 1) + (A215665 n + A214699 n)

end

end A215664.P14875019086025984883

namespace A215664

/-- `A214699(n+1)+A215665(n)+A214699(n)` -/
def P14875019086025984883.Spec : Prop :=
  ∀ n, P14875019086025984883.a n = A215664 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14875019086025984883.correct : P14875019086025984883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215664] [A215664.P14875019086025984883.a, A215664.P3254738772426812652.a] [A214699, A214699.P478417982296533683.a, A215665, A215665.P14855416513782622071.a]

end A215664

/-! ## A215664.P7163967632657862789

`Δ[-A215665(n)]`
-/

namespace A215664.P7163967632657862789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A215665 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215664.P7163967632657862789

namespace A215664

/-- `Δ[-A215665(n)]` -/
def P7163967632657862789.Spec : Prop :=
  ∀ n, P7163967632657862789.a n = A215664 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7163967632657862789.correct : P7163967632657862789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215664] [A215664.P7163967632657862789.f1, A215664.P7163967632657862789.a, A215664.P3254738772426812652.a] [A215665, A215665.P14855416513782622071.a]

end A215664

/-! ## A215664.P3903331243032298364

`A215665(n)-A215665(n+1)`
-/

namespace A215664.P3903331243032298364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215665 n - A215665 (n + 1)

end

end A215664.P3903331243032298364

namespace A215664

/-- `A215665(n)-A215665(n+1)` -/
def P3903331243032298364.Spec : Prop :=
  ∀ n, P3903331243032298364.a n = A215664 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3903331243032298364.correct : P3903331243032298364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215664] [A215664.P3903331243032298364.a, A215664.P3254738772426812652.a] [A215665, A215665.P14855416513782622071.a]

end A215664

/-! ## A215664.P1886792402511228564

`∑[A215666(n)]+3`
-/

namespace A215664.P1886792402511228564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215666 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A215664.P1886792402511228564

namespace A215664

/-- `∑[A215666(n)]+3` -/
def P1886792402511228564.Spec : Prop :=
  ∀ n, P1886792402511228564.a n = A215664 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1886792402511228564.correct : P1886792402511228564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215664] [A215664.P1886792402511228564.f1, A215664.P1886792402511228564.a, A215664.P3254738772426812652.a] [A215666, A215666.P14627053754709279945.a]

end A215664

/-!
# A215665: a(n) = 3*a(n-2) - a(n-3), with a(0)=0, a(1)=a(2)=-3.

The programs for A215665, the canonical program `A215665.P14855416513782622071` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215665 has offset 0).

The definition of A215665 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-2)-a(n-3)` (program `A215665.P14855416513782622071`, by `A215665.P14855416513782622071.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215665.P12885968153155241326

`ogf((-3x-3x^2)/(1-3x^2+x^3))`
-/

namespace A215665.P12885968153155241326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -3, -3] [1, 0, -3, 1] n

end

end A215665.P12885968153155241326

namespace A215665

/-- `ogf((-3x-3x^2)/(1-3x^2+x^3))` -/
def P12885968153155241326.Spec : Prop :=
  ∀ n, P12885968153155241326.a n = A215665 n

/-- Found by the tactic `generating_function`. -/
theorem P12885968153155241326.correct : P12885968153155241326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A215665, Nat.add_sub_cancel, A215665.P12885968153155241326.a, A215665.P14855416513782622071.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A215665

/-! ## A215665.P14855416513782622071

`3*a(n-2)-a(n-3)` with `a(0)=0, a(1)=-3, a(2)=-3`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215665

/-- `3*a(n-2)-a(n-3)` -/
def P14855416513782622071.Spec : Prop :=
  ∀ n, P14855416513782622071.a n = A215665 n

theorem P14855416513782622071.correct : P14855416513782622071.Spec := by
  intro n
  simp only [A215665]

end A215665

/-! ## A215665.P14695197320878032865

`A215664(n)-∑[A215664(n)]`
-/

namespace A215665.P14695197320878032865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A215665.P14695197320878032865

namespace A215665

/-- `A215664(n)-∑[A215664(n)]` -/
def P14695197320878032865.Spec : Prop :=
  ∀ n, P14695197320878032865.a n = A215665 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14695197320878032865.correct : P14695197320878032865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215665] [A215665.P14695197320878032865.f1, A215665.P14695197320878032865.a, A215665.P14855416513782622071.a] [A215664, A215664.P3254738772426812652.a]

end A215665

/-! ## A215665.P15762052764001356172

`Δ[A187495(A016777(n))]*A174971(n)`
-/

namespace A215665.P15762052764001356172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187495 (A016777 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A174971 n

end

end A215665.P15762052764001356172

namespace A215665

/-- `Δ[A187495(A016777(n))]*A174971(n)` -/
def P15762052764001356172.Spec : Prop :=
  ∀ n, P15762052764001356172.a n = A215665 n

end A215665

/-! ## A215665.P933362059390872426

`A215664(n)-(A214699(n+1)+A214699(n))`
-/

namespace A215665.P933362059390872426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 n - (A214699 (n + 1) + A214699 n)

end

end A215665.P933362059390872426

namespace A215665

/-- `A215664(n)-(A214699(n+1)+A214699(n))` -/
def P933362059390872426.Spec : Prop :=
  ∀ n, P933362059390872426.a n = A215665 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P933362059390872426.correct : P933362059390872426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215665] [A215665.P933362059390872426.a, A215665.P14855416513782622071.a] [A214699, A214699.P478417982296533683.a, A215664, A215664.P3254738772426812652.a]

end A215665

/-! ## A215665.P7837958277358618126

`∑[-A215664(A259361(n²))]+3`
-/

namespace A215665.P7837958277358618126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A215664 (A259361 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A215665.P7837958277358618126

namespace A215665

/-- `∑[-A215664(A259361(n²))]+3` -/
def P7837958277358618126.Spec : Prop :=
  ∀ n, P7837958277358618126.a n = A215665 n

end A215665

/-! ## A215665.P1975323873173023420

`∑[-A215664(A259361(n²))%A048654(n)]`
-/

namespace A215665.P1975323873173023420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (-A215664 (A259361 (n ^ 2)).toNat) (A048654 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A215665.P1975323873173023420

namespace A215665

/-- `∑[-A215664(A259361(n²))%A048654(n)]` -/
def P1975323873173023420.Spec : Prop :=
  ∀ n, P1975323873173023420.a n = A215665 n

end A215665

/-!
# A215666: a(n) = 3*a(n-2) - a(n-3), with a(0)=0, a(1)=-3, and a(2)=6.

The programs for A215666, the canonical program `A215666.P14627053754709279945` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215666 has offset 0).

The definition of A215666 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-2)-a(n-3)` (program `A215666.P14627053754709279945`, by `A215666.P14627053754709279945.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215666.P1828890644246297315

`ogf((-3x+6x^2)/(1-3x^2+x^3))`
-/

namespace A215666.P1828890644246297315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -3, 6] [1, 0, -3, 1] n

end

end A215666.P1828890644246297315

namespace A215666

/-- `ogf((-3x+6x^2)/(1-3x^2+x^3))` -/
def P1828890644246297315.Spec : Prop :=
  ∀ n, P1828890644246297315.a n = A215666 n

/-- Found by the tactic `generating_function`. -/
theorem P1828890644246297315.correct : P1828890644246297315.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A215666, Nat.add_sub_cancel, A215666.P1828890644246297315.a, A215666.P14627053754709279945.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A215666

/-! ## A215666.P14627053754709279945

`3*a(n-2)-a(n-3)` with `a(0)=0, a(1)=-3, a(2)=6`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215666

/-- `3*a(n-2)-a(n-3)` -/
def P14627053754709279945.Spec : Prop :=
  ∀ n, P14627053754709279945.a n = A215666 n

theorem P14627053754709279945.correct : P14627053754709279945.Spec := by
  intro n
  simp only [A215666]

end A215666

/-! ## A215666.P17960765252687737344

`Δ[A215664(A004273(n)-n)]`
-/

namespace A215666.P17960765252687737344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 (A004273 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215666.P17960765252687737344

namespace A215666

/-- `Δ[A215664(A004273(n)-n)]` -/
def P17960765252687737344.Spec : Prop :=
  ∀ n, P17960765252687737344.a n = A215666 n

end A215666

/-! ## A215666.P6545399105571402495

`Δ[A215664(A004277(n)-(n+1))]`
-/

namespace A215666.P6545399105571402495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 (A004277 n - (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215666.P6545399105571402495

namespace A215666

/-- `Δ[A215664(A004277(n)-(n+1))]` -/
def P6545399105571402495.Spec : Prop :=
  ∀ n, P6545399105571402495.a n = A215666 n

end A215666

/-! ## A215666.P9617841696075233856

`Δ[A215665(n+1)]-A215665(n)`
-/

namespace A215666.P9617841696075233856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215665 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A215665 n

end

end A215666.P9617841696075233856

namespace A215666

/-- `Δ[A215665(n+1)]-A215665(n)` -/
def P9617841696075233856.Spec : Prop :=
  ∀ n, P9617841696075233856.a n = A215666 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9617841696075233856.correct : P9617841696075233856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215666] [A215666.P9617841696075233856.f1, A215666.P9617841696075233856.a, A215666.P14627053754709279945.a] [A215665, A215665.P14855416513782622071.a]

end A215666

/-! ## A215666.P12641376315492357770

`Δ[A215664(A004524(A004273(n)))]`
-/

namespace A215666.P12641376315492357770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 (A004524 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215666.P12641376315492357770

namespace A215666

/-- `Δ[A215664(A004524(A004273(n)))]` -/
def P12641376315492357770.Spec : Prop :=
  ∀ n, P12641376315492357770.a n = A215666 n

end A215666

/-! ## A215666.P1981225962727224467

`A215664(n)-A215664(A004273(n)-n)`
-/

namespace A215666.P1981225962727224467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 n - A215664 (A004273 n - (n : ℤ)).toNat

end

end A215666.P1981225962727224467

namespace A215666

/-- `A215664(n)-A215664(A004273(n)-n)` -/
def P1981225962727224467.Spec : Prop :=
  ∀ n, P1981225962727224467.a n = A215666 n

end A215666

/-! ## A215666.P12034177579699471138

`A215664(n)-A215664(log2(A011782(n)))`
-/

namespace A215666.P12034177579699471138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 n - A215664 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A215666.P12034177579699471138

namespace A215666

/-- `A215664(n)-A215664(log2(A011782(n)))` -/
def P12034177579699471138.Spec : Prop :=
  ∀ n, P12034177579699471138.a n = A215666 n

end A215666

/-! ## A215666.P2724642770492843795

`Δ[A215664(log2(A011782(n)))]`
-/

namespace A215666.P2724642770492843795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215666.P2724642770492843795

namespace A215666

/-- `Δ[A215664(log2(A011782(n)))]` -/
def P2724642770492843795.Spec : Prop :=
  ∀ n, P2724642770492843795.a n = A215666 n

end A215666

/-! ## A215666.P6776408909795877949

`∑{#}[n, C(n, #)*A215919(#)]`
-/

namespace A215666.P6776408909795877949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A215919 k

end

end A215666.P6776408909795877949

namespace A215666

/-- `∑{#}[n, C(n, #)*A215919(#)]` -/
def P6776408909795877949.Spec : Prop :=
  ∀ n, P6776408909795877949.a n = A215666 n

end A215666

/-! ## A215666.P9574577069465400012

`Δ[A215664(A004247(A000124(n)))]`
-/

namespace A215666.P9574577069465400012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 (A004247 (A000124 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215666.P9574577069465400012

namespace A215666

/-- `Δ[A215664(A004247(A000124(n)))]` -/
def P9574577069465400012.Spec : Prop :=
  ∀ n, P9574577069465400012.a n = A215666 n

end A215666

/-! ## A215666.P10906961873984053293

`A215664(n)-A215664(A259361(n²))`
-/

namespace A215666.P10906961873984053293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 n - A215664 (A259361 (n ^ 2)).toNat

end

end A215666.P10906961873984053293

namespace A215666

/-- `A215664(n)-A215664(A259361(n²))` -/
def P10906961873984053293.Spec : Prop :=
  ∀ n, P10906961873984053293.a n = A215666 n

end A215666

/-! ## A215666.P10724534381843065483

`Δ[A215664(A259361(n²))]`
-/

namespace A215666.P10724534381843065483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215664 (A259361 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215666.P10724534381843065483

namespace A215666

/-- `Δ[A215664(A259361(n²))]` -/
def P10724534381843065483.Spec : Prop :=
  ∀ n, P10724534381843065483.a n = A215666 n

end A215666

/-!
# A215667: 22n+1 is prime.

The programs for A215667, the canonical program `A215667.P1287202979309322342` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215667 has offset 1).

The definition of A215667 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215667.P1287202979309322342

`(A141849(n+1)-1)/22`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A215667

/-- `(A141849(n+1)-1)/22` -/
def P1287202979309322342.Spec : Prop :=
  ∀ n, P1287202979309322342.a n = (A215667 (n + 1) : ℚ)

end A215667

/-! ## A215667.P9972006519243384412

`A102656(1+n)/2`
-/

namespace A215667.P9972006519243384412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102656 (1 + n) : ℚ) / 2

end

end A215667.P9972006519243384412

namespace A215667

/-- `A102656(1+n)/2` -/
def P9972006519243384412.Spec : Prop :=
  ∀ n, P9972006519243384412.a n = (A215667 (n + 1) : ℚ)

end A215667

/-! ## A215667.P1541515923256091212

`A102731(1+n)/2+1`
-/

namespace A215667.P1541515923256091212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102731 (1 + n) : ℚ) / 2 + 1

end

end A215667.P1541515923256091212

namespace A215667

/-- `A102731(1+n)/2+1` -/
def P1541515923256091212.Spec : Prop :=
  ∀ n, P1541515923256091212.a n = (A215667 (n + 1) : ℚ)

end A215667

/-! ## A215667.P17792310952287971591

`round(p?[a(n-1)+11]/11)/2` with `a(0)=10, a(1)=1`
-/

namespace A215667.P17792310952287971591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [10, 1] fun n f1 =>
  f1 (n - 1) + 11

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 11) : ℚ) / 2

end

end A215667.P17792310952287971591

namespace A215667

/-- `round(p?[a(n-1)+11]/11)/2` -/
def P17792310952287971591.Spec : Prop :=
  ∀ n, P17792310952287971591.a n = (A215667 (n + 1) : ℚ)

end A215667

/-! ## A215667.P17779321123843449260

`(ceil(p?[a(n-1)+11]/11)-1)/2` with `a(0)=6, a(1)=1`
-/

namespace A215667.P17779321123843449260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 1] fun n f1 =>
  f1 (n - 1) + 11

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 11⌉ - 1 : ℚ) / 2

end

end A215667.P17779321123843449260

namespace A215667

/-- `(ceil(p?[a(n-1)+11]/11)-1)/2` -/
def P17779321123843449260.Spec : Prop :=
  ∀ n, P17779321123843449260.a n = (A215667 (n + 1) : ℚ)

end A215667

/-! ## A215667.P17697755624479417666

`A175126(A102656(n+1))`
-/

namespace A215667.P17697755624479417666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 (A102656 (n + 1)).toNat

end

end A215667.P17697755624479417666

namespace A215667

/-- `A175126(A102656(n+1))` -/
def P17697755624479417666.Spec : Prop :=
  ∀ n, P17697755624479417666.a n = A215667 (n + 1)

end A215667

/-! ## A215667.P15867454012612025413

`A008619(A102731(n+1))`
-/

namespace A215667.P15867454012612025413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A102731 (n + 1)).toNat

end

end A215667.P15867454012612025413

namespace A215667

/-- `A008619(A102731(n+1))` -/
def P15867454012612025413.Spec : Prop :=
  ∀ n, P15867454012612025413.a n = A215667 (n + 1)

end A215667

/-! ## A215667.P11516462603378829755

`A001281(A102656(n+1))`
-/

namespace A215667.P11516462603378829755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A102656 (n + 1)).toNat

end

end A215667.P11516462603378829755

namespace A215667

/-- `A001281(A102656(n+1))` -/
def P11516462603378829755.Spec : Prop :=
  ∀ n, P11516462603378829755.a n = A215667 (n + 1)

end A215667

/-! ## A215667.P5045008748374733073

`A000463(A102731(n+1)+1)`
-/

namespace A215667.P5045008748374733073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A102731 (n + 1) + 1).toNat

end

end A215667.P5045008748374733073

namespace A215667

/-- `A000463(A102731(n+1)+1)` -/
def P5045008748374733073.Spec : Prop :=
  ∀ n, P5045008748374733073.a n = A215667 (n + 1)

end A215667

/-! ## A215667.P11583496248875478426

`eq[1, A101264(11*n)]`
-/

namespace A215667.P11583496248875478426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (11 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A215667.P11583496248875478426

namespace A215667

/-- `eq[1, A101264(11*n)]` -/
def P11583496248875478426.Spec : Prop :=
  ∀ n, (P11583496248875478426.a n : ℤ) = A215667 (n + 1)

end A215667

/-! ## A215667.P8232205359216129590

`eq[1, A001222(22*n+1)]`
-/

namespace A215667.P8232205359216129590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (22 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A215667.P8232205359216129590

namespace A215667

/-- `eq[1, A001222(22*n+1)]` -/
def P8232205359216129590.Spec : Prop :=
  ∀ n, (P8232205359216129590.a n : ℤ) = A215667 (n + 1)

end A215667

/-! ## A215667.P1882773793705607466

`eq[2, A000005(22*n+1)]`
-/

namespace A215667.P1882773793705607466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (22 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A215667.P1882773793705607466

namespace A215667

/-- `eq[2, A000005(22*n+1)]` -/
def P1882773793705607466.Spec : Prop :=
  ∀ n, (P1882773793705607466.a n : ℤ) = A215667 (n + 1)

end A215667

/-! ## A215667.P15181149221565536027

`eq[22*n, A000010(22*n+1)]`
-/

namespace A215667.P15181149221565536027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  22 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (22 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A215667.P15181149221565536027

namespace A215667

/-- `eq[22*n, A000010(22*n+1)]` -/
def P15181149221565536027.Spec : Prop :=
  ∀ n, (P15181149221565536027.a n : ℤ) = A215667 (n + 1)

end A215667

/-! ## A215667.P14218734094550458208

`eq[1, A054024(11*n+1)]/2`
-/

namespace A215667.P14218734094550458208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054024 (11 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A215667.P14218734094550458208

namespace A215667

/-- `eq[1, A054024(11*n+1)]/2` -/
def P14218734094550458208.Spec : Prop :=
  ∀ n, P14218734094550458208.a n = (A215667 (n + 1) : ℚ)

end A215667

/-! ## A215667.P255143377443682602

`eq[2, A278223(A017533(n)-n)]`
-/

namespace A215667.P255143377443682602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278223 (A017533 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A215667.P255143377443682602

namespace A215667

/-- `eq[2, A278223(A017533(n)-n)]` -/
def P255143377443682602.Spec : Prop :=
  ∀ n, (P255143377443682602.a n : ℤ) = A215667 (n + 1)

end A215667

/-! ## A215667.P622537432336872156

`eq[1, A054024(A000027(n+1)+22*n-n)]`
-/

namespace A215667.P622537432336872156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054024 (A000027 (n + 1) + (22 * n : ℤ) - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A215667.P622537432336872156

namespace A215667

/-- `eq[1, A054024(A000027(n+1)+22*n-n)]` -/
def P622537432336872156.Spec : Prop :=
  ∀ n, (P622537432336872156.a n : ℤ) = A215667 (n + 1)

end A215667

/-! ## A215667.P13574655461548994850

`lt[A318676(20*n+2*n+1), A318677(n+1)]`
-/

namespace A215667.P13574655461548994850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318676 (20 * n + (2 * n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318677 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A215667.P13574655461548994850

namespace A215667

/-- `lt[A318676(20*n+2*n+1), A318677(n+1)]` -/
def P13574655461548994850.Spec : Prop :=
  ∀ n, (P13574655461548994850.a n : ℤ) = A215667 (n + 1)

end A215667

/-! ## A215667.P10146741873389637744

`eq[1, A129950(A017401(2*n))²]`
-/

namespace A215667.P10146741873389637744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129950 (A017401 (2 * n)).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A215667.P10146741873389637744

namespace A215667

/-- `eq[1, A129950(A017401(2*n))²]` -/
def P10146741873389637744.Spec : Prop :=
  ∀ n, (P10146741873389637744.a n : ℤ) = A215667 (n + 1)

end A215667

/-! ## A215667.P10895218257945287921

`A344420((A141849(n+1)+1)/2)`
-/

namespace A215667.P10895218257945287921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344420 (SequenceMachineLib.roundAway ((A141849 (n + 1) + 1 : ℚ) / 2)).toNat

end

end A215667.P10895218257945287921

namespace A215667

/-- `A344420((A141849(n+1)+1)/2)` -/
def P10895218257945287921.Spec : Prop :=
  ∀ n, P10895218257945287921.a n = A215667 (n + 1)

end A215667

/-! ## A215667.P7606097914178618092

`lt[n+1, A014963(22*n+1)]`
-/

namespace A215667.P7606097914178618092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (22 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A215667.P7606097914178618092

namespace A215667

/-- `lt[n+1, A014963(22*n+1)]` -/
def P7606097914178618092.Spec : Prop :=
  ∀ n, (P7606097914178618092.a n : ℤ) = A215667 (n + 1)

end A215667

/-!
# A215672: Fermat pseudoprimes to base 2 with three prime factors.

The programs for A215672, there is no canonical definition to state claims against.
-/

/-! ## A215672.P8940955537475500092

`filter[A001567(n+1), A066829(#)]`
-/

namespace A215672.P8940955537475500092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A215672.P8940955537475500092

/-! ## A215672.P7543936947411803420

`filter[A080747(n+1), A066829(#)]`
-/

namespace A215672.P7543936947411803420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080747 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A215672.P7543936947411803420

/-! ## A215672.P14148462184979031277

`filter[A001567(n+1), A354926(#)]`
-/

namespace A215672.P14148462184979031277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A215672.P14148462184979031277

/-! ## A215672.P2836208136353744095

`filter[A001567(n+1), A358753(#)]`
-/

namespace A215672.P2836208136353744095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A215672.P2836208136353744095

/-!
# A215673: a(1) = 1, a(2n) = a(n)+1, a(2n+1) = a(n)+a(n+1)+1.

The programs for A215673, the canonical program `A215673.P18187937060440988894` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215673 has offset 1).

The definition of A215673 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A215673.P18187937060440988894

`a(floor(n/2))+gcd(n%2, a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215673

/-- `a(floor(n/2))+gcd(n%2, a(n-1))` -/
def P18187937060440988894.Spec : Prop :=
  ∀ n, (P18187937060440988894.a n : ℤ) = A215673 (n + 1)

theorem P18187937060440988894.correct : P18187937060440988894.Spec := by
  intro n
  simp only [A215673, Nat.add_sub_cancel]

end A215673

/-! ## A215673.P3155573729087357253

`A215675(A092754(1+n))`
-/

namespace A215673.P3155573729087357253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215675 (A092754 (1 + n)).toNat

end

end A215673.P3155573729087357253

namespace A215673

/-- `A215675(A092754(1+n))` -/
def P3155573729087357253.Spec : Prop :=
  ∀ n, P3155573729087357253.a n = A215673 (n + 1)

end A215673

/-! ## A215673.P12671317160523018692

`A215674(A191110(n+1))`
-/

namespace A215673.P12671317160523018692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215674 (A191110 (n + 1)).toNat

end

end A215673.P12671317160523018692

namespace A215673

/-- `A215674(A191110(n+1))` -/
def P12671317160523018692.Spec : Prop :=
  ∀ n, P12671317160523018692.a n = A215673 (n + 1)

end A215673

/-!
# A215675: a(1) = 1, a(n) = 2 if 1<n<=3, a(2n+1) = a(n)+1, a(2n+2) = a(n)+a(n+1)+1 otherwise.

The programs for A215675, the canonical program `A215675.P2158629537896342480` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215675 has offset 1).

The definition of A215675 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A215675.P2158629537896342480

`a(lcm(2, n)/2-1)+a(A152271(n)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A215675

/-- `a(lcm(2, n)/2-1)+a(A152271(n)-1)` -/
def P2158629537896342480.Spec : Prop :=
  ∀ n, (P2158629537896342480.a n : ℤ) = A215675 (n + 1)

theorem P2158629537896342480.correct : P2158629537896342480.Spec := by
  intro n
  simp only [A215675, Nat.add_sub_cancel]

end A215675

/-! ## A215675.P16821143428359915544

`A215673(n+2)-A002487(n+2)`
-/

namespace A215675.P16821143428359915544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215673 (n + 2) - A002487 (n + 2)

end

end A215675.P16821143428359915544

namespace A215675

/-- `A215673(n+2)-A002487(n+2)` -/
def P16821143428359915544.Spec : Prop :=
  ∀ n, P16821143428359915544.a n = A215675 (n + 1)

end A215675

/-! ## A215675.P10546361693883178244

`A215676(A137951(n)+1)`
-/

namespace A215675.P10546361693883178244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215676 (A137951 n + 1).toNat

end

end A215675.P10546361693883178244

namespace A215675

/-- `A215676(A137951(n)+1)` -/
def P10546361693883178244.Spec : Prop :=
  ∀ n, P10546361693883178244.a n = A215675 (n + 1)

end A215675

/-! ## A215675.P350351406441411090

`A215676(A137951(n+1))`
-/

namespace A215675.P350351406441411090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215676 (A137951 (n + 1)).toNat

end

end A215675.P350351406441411090

namespace A215675

/-- `A215676(A137951(n+1))` -/
def P350351406441411090.Spec : Prop :=
  ∀ n, P350351406441411090.a n = A215675 (n + 1)

end A215675

/-!
# A215677: 2n-th derivative of sech(x)^cosh(x) at x=0.

The programs for A215677, there is no canonical definition to state claims against.
-/

/-! ## A215677.P11707804065944928293

`A033999(n)*A186248(n)`
-/

namespace A215677.P11707804065944928293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A186248 n

end

end A215677.P11707804065944928293

/-! ## A215677.P904986311932528589

`∑[A280560(n)]*A186248(n)`
-/

namespace A215677.P904986311932528589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A186248 n

end

end A215677.P904986311932528589

/-! ## A215677.P3041337681929933684

`A057077(2*n)*A186248(n)`
-/

namespace A215677.P3041337681929933684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (2 * n) * A186248 n

end

end A215677.P3041337681929933684

/-! ## A215677.P10334417908684001278

`(A004442(n)-n)*A186248(n)`
-/

namespace A215677.P10334417908684001278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004442 n - (n : ℤ)) * A186248 n

end

end A215677.P10334417908684001278

/-! ## A215677.P9772464067559881403

`A186248(n)/A033999(A007094(n))`
-/

namespace A215677.P9772464067559881403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186248 n : ℚ) / (A033999 (A007094 n).toNat : ℚ)

end

end A215677.P9772464067559881403

/-!
# A215678: n-th derivative of sec(x)^sinh(x) at x=0.

The programs for A215678, there is no canonical definition to state claims against.
-/

/-! ## A215678.P11987836115746029310

`gcd(A008683(A000302(n)), A215583(n))`
-/

namespace A215678.P11987836115746029310
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008683 (A000302 n).toNat) (A215583 n)

end

end A215678.P11987836115746029310

/-!
# A215679: n-th derivative of sech(x)^sinh(x) at x=0.

The programs for A215679, there is no canonical definition to state claims against.
-/

/-! ## A215679.P6728045355231092413

`A033999(n)*A215519(n)`
-/

namespace A215679.P6728045355231092413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A215519 n

end

end A215679.P6728045355231092413

/-! ## A215679.P8119955805232480639

`A057077(2*n)*A215519(n)`
-/

namespace A215679.P8119955805232480639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (2 * n) * A215519 n

end

end A215679.P8119955805232480639

/-! ## A215679.P14851660708564076219

`A215519(n)/A033999(n+4)`
-/

namespace A215679.P14851660708564076219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215519 n : ℚ) / (A033999 (n + 4) : ℚ)

end

end A215679.P14851660708564076219

/-! ## A215679.P12750569271239520651

`(A004442(n)-n)*A215519(n)`
-/

namespace A215679.P12750569271239520651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004442 n - (n : ℤ)) * A215519 n

end

end A215679.P12750569271239520651

/-! ## A215679.P654799057828724793

`A209615(n²+1)*A215519(n)`
-/

namespace A215679.P654799057828724793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209615 (n ^ 2 + 1) * A215519 n

end

end A215679.P654799057828724793

/-! ## A215679.P10561107981505943143

`A034947(n²+5)*A215519(n)`
-/

namespace A215679.P10561107981505943143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034947 (n ^ 2 + 5) * A215519 n

end

end A215679.P10561107981505943143

/-! ## A215679.P3152367010868087668

`A215519(n)/A209615(A005408(n))`
-/

namespace A215679.P3152367010868087668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215519 n : ℚ) / (A209615 (A005408 n).toNat : ℚ)

end

end A215679.P3152367010868087668

/-! ## A215679.P6249154616692134367

`A215519(n)/A209615(A017113(n))`
-/

namespace A215679.P6249154616692134367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215519 n : ℚ) / (A209615 (A017113 n).toNat : ℚ)

end

end A215679.P6249154616692134367

/-!
# A215680: n-th derivative of sec(x)^tan(x) at x=0.

The programs for A215680, there is no canonical definition to state claims against.
-/

/-! ## A215680.P9842637083202356397

`abs(A215586(n))`
-/

namespace A215680.P9842637083202356397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A215586 n|

end

end A215680.P9842637083202356397

/-! ## A215680.P9761310429578577593

`A033999(n)*A215586(n)`
-/

namespace A215680.P9761310429578577593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A215586 n

end

end A215680.P9761310429578577593

/-! ## A215680.P9587694351641335382

`gcd(A000038(n), A215586(n))`
-/

namespace A215680.P9587694351641335382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A215586 n)

end

end A215680.P9587694351641335382

/-! ## A215680.P2559259932654070566

`lcm(A003842(n), A215586(n))`
-/

namespace A215680.P2559259932654070566
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A003842 n) (A215586 n)

end

end A215680.P2559259932654070566

/-! ## A215680.P12626543775221422768

`lcm(-A215586(n), A055642(n))`
-/

namespace A215680.P12626543775221422768
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (-A215586 n) (A055642 n)

end

end A215680.P12626543775221422768

/-! ## A215680.P6763843880512228466

`A009001(2*n)*A215586(n)`
-/

namespace A215680.P6763843880512228466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009001 (2 * n) * A215586 n

end

end A215680.P6763843880512228466

/-! ## A215680.P17235245993808159783

`A215586(n)/A009001(A005843(n))`
-/

namespace A215680.P17235245993808159783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215586 n : ℚ) / (A009001 (A005843 n).toNat : ℚ)

end

end A215680.P17235245993808159783

/-! ## A215680.P15299437367212905935

`A215586(n)/A009001(A008588(n))`
-/

namespace A215680.P15299437367212905935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215586 n : ℚ) / (A009001 (A008588 n).toNat : ℚ)

end

end A215680.P15299437367212905935

/-! ## A215680.P17189451449952626437

`A215586(n)/A009001(A008600(n))`
-/

namespace A215680.P17189451449952626437
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215586 n : ℚ) / (A009001 (A008600 n).toNat : ℚ)

end

end A215680.P17189451449952626437

/-!
# A215681: n-th derivative of sech(x)^tan(x) at x=0.

The programs for A215681, there is no canonical definition to state claims against.
-/

/-! ## A215681.P13616061474143438270

`A033999(n)*A215587(n)`
-/

namespace A215681.P13616061474143438270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A215587 n

end

end A215681.P13616061474143438270

/-! ## A215681.P10502184041337621328

`-(A215587(n)/A033999(n+1))`
-/

namespace A215681.P10502184041337621328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A215587 n : ℚ) / (A033999 (n + 1) : ℚ))

end

end A215681.P10502184041337621328

/-! ## A215681.P8432475899427913033

`A014985(n+1)%2*A215587(n)`
-/

namespace A215681.P8432475899427913033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014985 (n + 1)) 2 * A215587 n

end

end A215681.P8432475899427913033

/-! ## A215681.P13664217917492055530

`A215587(n)/A033999(A005811(n))`
-/

namespace A215681.P13664217917492055530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215587 n : ℚ) / (A033999 (A005811 n).toNat : ℚ)

end

end A215681.P13664217917492055530

/-! ## A215681.P583607765519278806

`A215587(n)/A033999(A341522(n))`
-/

namespace A215681.P583607765519278806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215587 n : ℚ) / (A033999 (A341522 n).toNat : ℚ)

end

end A215681.P583607765519278806

/-!
# A215682: n-th derivative of sec(x)^tanh(x) at x=0.

The programs for A215682, there is no canonical definition to state claims against.
-/

/-! ## A215682.P2133535825837987268

`(-1)^n*A215585(n)`
-/

namespace A215682.P2133535825837987268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A215585 n

end

end A215682.P2133535825837987268

/-! ## A215682.P14397249421987108464

`-(A215585(n)/A033999(n+1))`
-/

namespace A215682.P14397249421987108464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A215585 n : ℚ) / (A033999 (n + 1) : ℚ))

end

end A215682.P14397249421987108464

/-! ## A215682.P6553242176297264628

`A215585(n)/A010815(A000326(n))`
-/

namespace A215682.P6553242176297264628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215585 n : ℚ) / (A010815 (A000326 n).toNat : ℚ)

end

end A215682.P6553242176297264628

/-!
# A215683: n-th derivative of sech(x)^tanh(x) at x=0.

The programs for A215683, there is no canonical definition to state claims against.
-/

/-! ## A215683.P6414913693171012325

`(-1)^n*A215588(n)`
-/

namespace A215683.P6414913693171012325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A215588 n

end

end A215683.P6414913693171012325

/-! ## A215683.P14599776147134432637

`A215588(n)/A009001(A005843(n))`
-/

namespace A215683.P14599776147134432637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215588 n : ℚ) / (A009001 (A005843 n).toNat : ℚ)

end

end A215683.P14599776147134432637

/-! ## A215683.P16162208490738409543

`A215588(n)/A009001(A008588(n))`
-/

namespace A215683.P16162208490738409543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215588 n : ℚ) / (A009001 (A008588 n).toNat : ℚ)

end

end A215683.P16162208490738409543

/-! ## A215683.P14898436939981881455

`A215588(n)/A009001(A008600(n))`
-/

namespace A215683.P14898436939981881455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215588 n : ℚ) / (A009001 (A008600 n).toNat : ℚ)

end

end A215683.P14898436939981881455

/-!
# A215684: Let p=prime=a(n); then a(n+1) = smallest prime q>p such that 2p+q and 2q+p are both primes.

The programs for A215684, there is no canonical definition to state claims against.
-/

/-! ## A215684.P1183500616068360402

`p?[record[A335500(n+1)+2]]`
-/

namespace A215684.P1183500616068360402
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335500 (n + 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A215684.P1183500616068360402

/-! ## A215684.P13465533918740340426

`record[p?[A202308(A318758(n+1))]]`
-/

namespace A215684.P13465533918740340426
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202308 (A318758 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215684.P13465533918740340426

/-! ## A215684.P4858918754947096983

`record[A354764(A323651(n+1)+2)]`
-/

namespace A215684.P4858918754947096983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354764 (A323651 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215684.P4858918754947096983

/-!
# A215686: Number of solid standard Young tableaux of shape [[3*n,n],[n]].

The programs for A215686, there is no canonical definition to state claims against.
-/

/-! ## A215686.P5030168252001367074

`A176129(∑[n+4]+2)`
-/

namespace A215686.P5030168252001367074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176129 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A215686.P5030168252001367074

/-! ## A215686.P4737023748947410200

`record[A176129(abs(A046691(n)))]`
-/

namespace A215686.P4737023748947410200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176129 |A046691 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215686.P4737023748947410200

/-!
# A215687: Number of solid standard Young tableaux of shape [[2*n,2],[2]].

The programs for A215687, the canonical program `A215687.P2701531299889794238` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215687 has offset 0).

The definition of A215687 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A215687.P4702129094190054271

`ogf((16x+94x^2-20x^3+6x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A215687.P4702129094190054271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 16, 94, -20, 6] [1, -5, 10, -10, 5, -1] n

end

end A215687.P4702129094190054271

namespace A215687

/-- `ogf((16x+94x^2-20x^3+6x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4702129094190054271.Spec : Prop :=
  ∀ n, P4702129094190054271.a n = A215687 n

/-- Found by the tactic `generating_function`. -/
theorem P4702129094190054271.correct : P4702129094190054271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A215687, Nat.add_sub_cancel, A215687.P4702129094190054271.a, A215687.P2701531299889794238.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A215687

/-! ## A215687.P2701531299889794238

`n*(2*n-1)*(2*n²+7*n+7)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215687

/-- `n*(2*n-1)*(2*n²+7*n+7)` -/
def P2701531299889794238.Spec : Prop :=
  ∀ n, P2701531299889794238.a n = A215687 n

theorem P2701531299889794238.correct : P2701531299889794238.Spec := by
  intro n
  simp only [A215687]

end A215687

/-! ## A215687.P14626250881271232084

`n*(2*n-1)*A000217(2*n+3)+n*(2*n-1)`
-/

namespace A215687.P14626250881271232084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((2 * n : ℤ) - 1) * A000217 (2 * n + 3) + (n : ℤ) * ((2 * n : ℤ) - 1)

end

end A215687.P14626250881271232084

namespace A215687

/-- `n*(2*n-1)*A000217(2*n+3)+n*(2*n-1)` -/
def P14626250881271232084.Spec : Prop :=
  ∀ n, P14626250881271232084.a n = A215687 n

/-- Found by the tactic `unfold_references`. -/
theorem P14626250881271232084.correct : P14626250881271232084.Spec := by
  intro n
  simp only [A215687, Nat.add_sub_cancel, A215687.P14626250881271232084.a, A215687.P2701531299889794238.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A215687

/-! ## A215687.P17041439946950676147

`A014106(n)²-A130861(n+1)`
-/

namespace A215687.P17041439946950676147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014106 n ^ 2 - A130861 (n + 1)

end

end A215687.P17041439946950676147

namespace A215687

/-- `A014106(n)²-A130861(n+1)` -/
def P17041439946950676147.Spec : Prop :=
  ∀ n, P17041439946950676147.a n = A215687 n

/-- Found by the tactic `unfold_references`. -/
theorem P17041439946950676147.correct : P17041439946950676147.Spec := by
  intro n
  simp only [A215687, Nat.add_sub_cancel, A215687.P17041439946950676147.a, A215687.P2701531299889794238.a, A014106, A014106.P1375640882817375549.a, A130861, A130861.P192506127688999638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215687

/-! ## A215687.P11473043536189546073

`A000384(n)+A000384(n+2)*A000384(n)`
-/

namespace A215687.P11473043536189546073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 n + A000384 (n + 2) * A000384 n

end

end A215687.P11473043536189546073

namespace A215687

/-- `A000384(n)+A000384(n+2)*A000384(n)` -/
def P11473043536189546073.Spec : Prop :=
  ∀ n, P11473043536189546073.a n = A215687 n

/-- Found by the tactic `unfold_references`. -/
theorem P11473043536189546073.correct : P11473043536189546073.Spec := by
  intro n
  simp only [A215687, Nat.add_sub_cancel, A215687.P11473043536189546073.a, A215687.P2701531299889794238.a, A000384, A000384.P5392390561999168282.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215687

/-! ## A215687.P877806455475048170

`A002939(n)*A130883(n+2)/2`
-/

namespace A215687.P877806455475048170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002939 n * A130883 (n + 2) : ℚ) / 2

end

end A215687.P877806455475048170

namespace A215687

/-- `A002939(n)*A130883(n+2)/2` -/
def P877806455475048170.Spec : Prop :=
  ∀ n, P877806455475048170.a n = (A215687 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P877806455475048170.correct : P877806455475048170.Spec := by
  intro n
  simp only [A215687, Nat.add_sub_cancel, A215687.P877806455475048170.a, A215687.P2701531299889794238.a, A002939, A002939.P11095602872349887610.a, A130883, A130883.P336739246276696576.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A215687

/-!
# A215688: Number of solid standard Young tableaux of shape [[3*n,3],[3]].

The programs for A215688, there is no canonical definition to state claims against.
-/

/-! ## A215688.P2398186386743561128

`A176129(A167614(n+2))`
-/

namespace A215688.P2398186386743561128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176129 (A167614 (n + 2)).toNat

end

end A215688.P2398186386743561128

/-!
# A215691: n-th derivative of (x^x)^(x^(x^x)) at x=1.

The programs for A215691, there is no canonical definition to state claims against.
-/

/-! ## A215691.P15651345717259213993

`A215703(eq[12, A025581(n)])`
-/

namespace A215691.P15651345717259213993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215703 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A215691.P15651345717259213993

/-!
# A215694: a(n) = 5*a(n-1) - 6*a(n-2) + a(n-3) with a(0)=1, a(1)=2, a(2)=7.

The programs for A215694, the canonical program `A215694.P938024941559760624` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215694 has offset 0).

The definition of A215694 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)-6*a(n-2)+a(n-3)` (program `A215694.P938024941559760624`, by `A215694.P938024941559760624.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215694.P2473264399120298716

`ogf((1-3x+3x^2)/(1-5x+6x^2-x^3))`
-/

namespace A215694.P2473264399120298716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3] [1, -5, 6, -1] n

end

end A215694.P2473264399120298716

namespace A215694

/-- `ogf((1-3x+3x^2)/(1-5x+6x^2-x^3))` -/
def P2473264399120298716.Spec : Prop :=
  ∀ n, P2473264399120298716.a n = A215694 n

/-- Found by the tactic `generating_function`. -/
theorem P2473264399120298716.correct : P2473264399120298716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A215694, Nat.add_sub_cancel, A215694.P2473264399120298716.a, A215694.P938024941559760624.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A215694

/-! ## A215694.P938024941559760624

`5*a(n-1)-6*a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=7`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215694

/-- `5*a(n-1)-6*a(n-2)+a(n-3)` -/
def P938024941559760624.Spec : Prop :=
  ∀ n, P938024941559760624.a n = A215694 n

theorem P938024941559760624.correct : P938024941559760624.Spec := by
  intro n
  simp only [A215694]

end A215694

/-! ## A215694.P13431851775370464146

`abs(Δ[A215695(n)])`
-/

namespace A215694.P13431851775370464146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A215694.P13431851775370464146

namespace A215694

/-- `abs(Δ[A215695(n)])` -/
def P13431851775370464146.Spec : Prop :=
  ∀ n, P13431851775370464146.a n = A215694 n

end A215694

/-! ## A215694.P7815344218526120204

`Δ[record[A214683(n)]]`
-/

namespace A215694.P7815344218526120204
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214683 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215694.P7815344218526120204

namespace A215694

/-- `Δ[record[A214683(n)]]` -/
def P7815344218526120204.Spec : Prop :=
  ∀ n, P7815344218526120204.a n = A215694 n

end A215694

/-! ## A215694.P4529948917347959928

`Δ[A214683(A004273(n))]`
-/

namespace A215694.P4529948917347959928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214683 (A004273 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A215694.P4529948917347959928

namespace A215694

/-- `Δ[A214683(A004273(n))]` -/
def P4529948917347959928.Spec : Prop :=
  ∀ n, P4529948917347959928.a n = A215694 n

end A215694

/-! ## A215694.P12377586678373198935

`A060557(n)-Δ[A080937(n)]`
-/

namespace A215694.P12377586678373198935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060557 n - (f1 (n + 1) - f1 n)

end

end A215694.P12377586678373198935

namespace A215694

/-- `A060557(n)-Δ[A080937(n)]` -/
def P12377586678373198935.Spec : Prop :=
  ∀ n, P12377586678373198935.a n = A215694 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12377586678373198935.correct : P12377586678373198935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215694] [A215694.P12377586678373198935.f1, A215694.P12377586678373198935.a, A215694.P938024941559760624.a] [A060557, A060557.P15859946953129485583.a, A080937, A080937.P5242318450844835685.a]

end A215694

/-! ## A215694.P3196467458767179534

`A215695(n)-A215695(n+1)`
-/

namespace A215694.P3196467458767179534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215695 n - A215695 (n + 1)

end

end A215694.P3196467458767179534

namespace A215694

/-- `A215695(n)-A215695(n+1)` -/
def P3196467458767179534.Spec : Prop :=
  ∀ n, P3196467458767179534.a n = A215694 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3196467458767179534.correct : P3196467458767179534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215694] [A215694.P3196467458767179534.a, A215694.P938024941559760624.a] [A215695, A215695.P9601884467694227572.a]

end A215694

/-! ## A215694.P17348117940953674921

`A060557(n)-A006053(2*n)`
-/

namespace A215694.P17348117940953674921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060557 n - A006053 (2 * n)

end

end A215694.P17348117940953674921

namespace A215694

/-- `A060557(n)-A006053(2*n)` -/
def P17348117940953674921.Spec : Prop :=
  ∀ n, P17348117940953674921.a n = A215694 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17348117940953674921.correct : P17348117940953674921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215694] [A215694.P17348117940953674921.a, A215694.P938024941559760624.a] [A006053, A006053.P997465434380662312.a, A060557, A060557.P15859946953129485583.a]

end A215694

/-! ## A215694.P14799611304525192686

`A080937(n)+A052547(2*n+1)`
-/

namespace A215694.P14799611304525192686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n + A052547 (2 * n + 1)

end

end A215694.P14799611304525192686

namespace A215694

/-- `A080937(n)+A052547(2*n+1)` -/
def P14799611304525192686.Spec : Prop :=
  ∀ n, P14799611304525192686.a n = A215694 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14799611304525192686.correct : P14799611304525192686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215694] [A215694.P14799611304525192686.a, A215694.P938024941559760624.a] [A052547, A052547.P12121530465901065862.a, A080937, A080937.P5242318450844835685.a]

end A215694

/-! ## A215694.P2898556245308617758

`A096976(2*n+1)+A052975(n)`
-/

namespace A215694.P2898556245308617758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n + 1) + A052975 n

end

end A215694.P2898556245308617758

namespace A215694

/-- `A096976(2*n+1)+A052975(n)` -/
def P2898556245308617758.Spec : Prop :=
  ∀ n, P2898556245308617758.a n = A215694 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2898556245308617758.correct : P2898556245308617758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215694] [A215694.P2898556245308617758.a, A215694.P938024941559760624.a] [A052975, A052975.P135535521190982982.a, A096976, A096976.P10097530098525484331.a]

end A215694

/-! ## A215694.P14884777391480939687

`A096976(2*n+3)+A080937(n)`
-/

namespace A215694.P14884777391480939687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n + 3) + A080937 n

end

end A215694.P14884777391480939687

namespace A215694

/-- `A096976(2*n+3)+A080937(n)` -/
def P14884777391480939687.Spec : Prop :=
  ∀ n, P14884777391480939687.a n = A215694 n

end A215694

/-! ## A215694.P2871486741535447586

`A214683(2*n+1)-record[A214683(n)]`
-/

namespace A215694.P2871486741535447586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214683 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214683 (2 * n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215694.P2871486741535447586

namespace A215694

/-- `A214683(2*n+1)-record[A214683(n)]` -/
def P2871486741535447586.Spec : Prop :=
  ∀ n, P2871486741535447586.a n = A215694 n

end A215694

/-! ## A215694.P1964052903980017301

`A096976(2*n+1)+A028495(2*n)`
-/

namespace A215694.P1964052903980017301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n + 1) + A028495 (2 * n)

end

end A215694.P1964052903980017301

namespace A215694

/-- `A096976(2*n+1)+A028495(2*n)` -/
def P1964052903980017301.Spec : Prop :=
  ∀ n, P1964052903980017301.a n = A215694 n

end A215694

/-! ## A215694.P12914818037294990718

`A096976(2*n)+A052547(2*n+1)`
-/

namespace A215694.P12914818037294990718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n) + A052547 (2 * n + 1)

end

end A215694.P12914818037294990718

namespace A215694

/-- `A096976(2*n)+A052547(2*n+1)` -/
def P12914818037294990718.Spec : Prop :=
  ∀ n, P12914818037294990718.a n = A215694 n

end A215694

/-! ## A215694.P2235642547376700373

`A028495(2*n+1)-A006053(2*n)`
-/

namespace A215694.P2235642547376700373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 (2 * n + 1) - A006053 (2 * n)

end

end A215694.P2235642547376700373

namespace A215694

/-- `A028495(2*n+1)-A006053(2*n)` -/
def P2235642547376700373.Spec : Prop :=
  ∀ n, P2235642547376700373.a n = A215694 n

end A215694

/-! ## A215694.P11725784160452741048

`2*A028495(2*n)-A080937(n+1)`
-/

namespace A215694.P11725784160452741048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028495 (2 * n) - A080937 (n + 1)

end

end A215694.P11725784160452741048

namespace A215694

/-- `2*A028495(2*n)-A080937(n+1)` -/
def P11725784160452741048.Spec : Prop :=
  ∀ n, P11725784160452741048.a n = A215694 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11725784160452741048.correct : P11725784160452741048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215694] [A215694.P11725784160452741048.a, A215694.P938024941559760624.a] [A028495, A028495.P14445890505411110476.a, A080937, A080937.P5242318450844835685.a]

end A215694

/-! ## A215694.P7060028189598419139

`A096976(2*n+3)+A096976(2*n)`
-/

namespace A215694.P7060028189598419139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n + 3) + A096976 (2 * n)

end

end A215694.P7060028189598419139

namespace A215694

/-- `A096976(2*n+3)+A096976(2*n)` -/
def P7060028189598419139.Spec : Prop :=
  ∀ n, P7060028189598419139.a n = A215694 n

end A215694

/-! ## A215694.P10977894608618921985

`2*A028495(2*n)-A052547(2*n)`
-/

namespace A215694.P10977894608618921985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028495 (2 * n) - A052547 (2 * n)

end

end A215694.P10977894608618921985

namespace A215694

/-- `2*A028495(2*n)-A052547(2*n)` -/
def P10977894608618921985.Spec : Prop :=
  ∀ n, P10977894608618921985.a n = A215694 n

end A215694

/-! ## A215694.P6916581266558560906

`A052547(2*n)+2*A187065(4*n)`
-/

namespace A215694.P6916581266558560906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052547 (2 * n) + 2 * A187065 (4 * n)

end

end A215694.P6916581266558560906

namespace A215694

/-- `A052547(2*n)+2*A187065(4*n)` -/
def P6916581266558560906.Spec : Prop :=
  ∀ n, P6916581266558560906.a n = A215694 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6916581266558560906.correct : P6916581266558560906.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A215694] [A215694.P6916581266558560906.a, A215694.P938024941559760624.a] [A052547, A052547.P12121530465901065862.a, A187065, A187065.P16940486546584358981.a]

end A215694

/-! ## A215694.P13948401006879235949

`2*A028495(2*n)-A187066(4*n)`
-/

namespace A215694.P13948401006879235949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028495 (2 * n) - A187066 (4 * n)

end

end A215694.P13948401006879235949

namespace A215694

/-- `2*A028495(2*n)-A187066(4*n)` -/
def P13948401006879235949.Spec : Prop :=
  ∀ n, P13948401006879235949.a n = A215694 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13948401006879235949.correct : P13948401006879235949.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A215694] [A215694.P13948401006879235949.a, A215694.P938024941559760624.a] [A028495, A028495.P14445890505411110476.a, A187066, A187066.P17952871139170899381.a]

end A215694

/-!
# A215695: a(n) = 5*a(n-1) - 6*a(n-2) + a(n-3) with a(0)=1, a(1)=0, a(2)=-2.

The programs for A215695, the canonical program `A215695.P9601884467694227572` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215695 has offset 0).

The definition of A215695 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)-6*a(n-2)+a(n-3)` (program `A215695.P9601884467694227572`, by `A215695.P9601884467694227572.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A215695.P17517776836055378448

`ogf((1-5x+4x^2)/(1-5x+6x^2-x^3))`
-/

namespace A215695.P17517776836055378448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 4] [1, -5, 6, -1] n

end

end A215695.P17517776836055378448

namespace A215695

/-- `ogf((1-5x+4x^2)/(1-5x+6x^2-x^3))` -/
def P17517776836055378448.Spec : Prop :=
  ∀ n, P17517776836055378448.a n = A215695 n

/-- Found by the tactic `generating_function`. -/
theorem P17517776836055378448.correct : P17517776836055378448.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A215695, Nat.add_sub_cancel, A215695.P17517776836055378448.a, A215695.P9601884467694227572.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A215695

/-! ## A215695.P9601884467694227572

`5*a(n-1)-6*a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=-2`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A215695

/-- `5*a(n-1)-6*a(n-2)+a(n-3)` -/
def P9601884467694227572.Spec : Prop :=
  ∀ n, P9601884467694227572.a n = A215695 n

theorem P9601884467694227572.correct : P9601884467694227572.Spec := by
  intro n
  simp only [A215695]

end A215695

/-! ## A215695.P10490842294597469237

`-record[A214683(n)]`
-/

namespace A215695.P10490842294597469237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214683 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A215695.P10490842294597469237

namespace A215695

/-- `-record[A214683(n)]` -/
def P10490842294597469237.Spec : Prop :=
  ∀ n, P10490842294597469237.a n = A215695 n

end A215695

/-! ## A215695.P6838544441066719540

`a(n-1)-A215694(n-1)` with `a(0)=1`
-/

namespace A215695.P6838544441066719540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - A215694 (n - 1)

end

end A215695.P6838544441066719540

namespace A215695

/-- `a(n-1)-A215694(n-1)` -/
def P6838544441066719540.Spec : Prop :=
  ∀ n, P6838544441066719540.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6838544441066719540.correct : P6838544441066719540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P6838544441066719540.a, A215695.P9601884467694227572.a] [A215694, A215694.P938024941559760624.a]

end A215695

/-! ## A215695.P1069702058020125895

`2*A080937(n)-A052975(n)`
-/

namespace A215695.P1069702058020125895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080937 n - A052975 n

end

end A215695.P1069702058020125895

namespace A215695

/-- `2*A080937(n)-A052975(n)` -/
def P1069702058020125895.Spec : Prop :=
  ∀ n, P1069702058020125895.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1069702058020125895.correct : P1069702058020125895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P1069702058020125895.a, A215695.P9601884467694227572.a] [A052975, A052975.P135535521190982982.a, A080937, A080937.P5242318450844835685.a]

end A215695

/-! ## A215695.P6987873418646404415

`A080937(n)-A006053(2*n+1)`
-/

namespace A215695.P6987873418646404415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n - A006053 (2 * n + 1)

end

end A215695.P6987873418646404415

namespace A215695

/-- `A080937(n)-A006053(2*n+1)` -/
def P6987873418646404415.Spec : Prop :=
  ∀ n, P6987873418646404415.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6987873418646404415.correct : P6987873418646404415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P6987873418646404415.a, A215695.P9601884467694227572.a] [A006053, A006053.P997465434380662312.a, A080937, A080937.P5242318450844835685.a]

end A215695

/-! ## A215695.P1346820161360311395

`A096976(2*n)-A006053(2*n+1)`
-/

namespace A215695.P1346820161360311395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n) - A006053 (2 * n + 1)

end

end A215695.P1346820161360311395

namespace A215695

/-- `A096976(2*n)-A006053(2*n+1)` -/
def P1346820161360311395.Spec : Prop :=
  ∀ n, P1346820161360311395.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1346820161360311395.correct : P1346820161360311395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P1346820161360311395.a, A215695.P9601884467694227572.a] [A006053, A006053.P997465434380662312.a, A096976, A096976.P10097530098525484331.a]

end A215695

/-! ## A215695.P2683462259774182022

`2*A096976(2*n)-A028495(2*n)`
-/

namespace A215695.P2683462259774182022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A096976 (2 * n) - A028495 (2 * n)

end

end A215695.P2683462259774182022

namespace A215695

/-- `2*A096976(2*n)-A028495(2*n)` -/
def P2683462259774182022.Spec : Prop :=
  ∀ n, P2683462259774182022.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2683462259774182022.correct : P2683462259774182022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P2683462259774182022.a, A215695.P9601884467694227572.a] [A028495, A028495.P14445890505411110476.a, A096976, A096976.P10097530098525484331.a]

end A215695

/-! ## A215695.P12291750010366177773

`A080937(n)-A187065(A004767(n))`
-/

namespace A215695.P12291750010366177773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n - A187065 (A004767 n).toNat

end

end A215695.P12291750010366177773

namespace A215695

/-- `A080937(n)-A187065(A004767(n))` -/
def P12291750010366177773.Spec : Prop :=
  ∀ n, P12291750010366177773.a n = A215695 n

end A215695

/-! ## A215695.P7312609654414396882

`A080937(n)-A187067(A008586(n))`
-/

namespace A215695.P7312609654414396882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n - A187067 (A008586 n).toNat

end

end A215695.P7312609654414396882

namespace A215695

/-- `A080937(n)-A187067(A008586(n))` -/
def P7312609654414396882.Spec : Prop :=
  ∀ n, P7312609654414396882.a n = A215695 n

end A215695

/-! ## A215695.P12750532393735853715

`A080937(n)-A187066(A016813(n))`
-/

namespace A215695.P12750532393735853715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n - A187066 (A016813 n).toNat

end

end A215695.P12750532393735853715

namespace A215695

/-- `A080937(n)-A187066(A016813(n))` -/
def P12750532393735853715.Spec : Prop :=
  ∀ n, P12750532393735853715.a n = A215695 n

end A215695

/-! ## A215695.P4177902034568999437

`A080937(n)-A265755(A016825(n))`
-/

namespace A215695.P4177902034568999437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n - A265755 (A016825 n).toNat

end

end A215695.P4177902034568999437

namespace A215695

/-- `A080937(n)-A265755(A016825(n))` -/
def P4177902034568999437.Spec : Prop :=
  ∀ n, P4177902034568999437.a n = A215695 n

end A215695

/-! ## A215695.P6806584301938622810

`A028495(2*n)-A006053(2*n+1)-A006053(2*n+1)`
-/

namespace A215695.P6806584301938622810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 (2 * n) - A006053 (2 * n + 1) - A006053 (2 * n + 1)

end

end A215695.P6806584301938622810

namespace A215695

/-- `A028495(2*n)-A006053(2*n+1)-A006053(2*n+1)` -/
def P6806584301938622810.Spec : Prop :=
  ∀ n, P6806584301938622810.a n = A215695 n

end A215695

/-! ## A215695.P12104181004276172370

`2*A052975(n)-∑[A060557(n)]`
-/

namespace A215695.P12104181004276172370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052975 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A215695.P12104181004276172370

namespace A215695

/-- `2*A052975(n)-∑[A060557(n)]` -/
def P12104181004276172370.Spec : Prop :=
  ∀ n, P12104181004276172370.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12104181004276172370.correct : P12104181004276172370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P12104181004276172370.f1, A215695.P12104181004276172370.a, A215695.P9601884467694227572.a] [A052975, A052975.P135535521190982982.a, A060557, A060557.P15859946953129485583.a]

end A215695

/-! ## A215695.P13253667092947430482

`2*A052975(n)-A094789(n+1)`
-/

namespace A215695.P13253667092947430482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052975 n - A094789 (n + 1)

end

end A215695.P13253667092947430482

namespace A215695

/-- `2*A052975(n)-A094789(n+1)` -/
def P13253667092947430482.Spec : Prop :=
  ∀ n, P13253667092947430482.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13253667092947430482.correct : P13253667092947430482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P13253667092947430482.a, A215695.P9601884467694227572.a] [A052975, A052975.P135535521190982982.a, A094789, A094789.P7592324606686746429.a]

end A215695

/-! ## A215695.P6744129882659381357

`A215694(n)-A214683(2*n+1)`
-/

namespace A215695.P6744129882659381357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215694 n - A214683 (2 * n + 1)

end

end A215695.P6744129882659381357

namespace A215695

/-- `A215694(n)-A214683(2*n+1)` -/
def P6744129882659381357.Spec : Prop :=
  ∀ n, P6744129882659381357.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6744129882659381357.correct : P6744129882659381357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P6744129882659381357.a, A215695.P9601884467694227572.a] [A214683, A214683.P9086385025222599692.a, A215694, A215694.P938024941559760624.a]

end A215695

/-! ## A215695.P6136879289678017812

`A028495(2*n)-2*A187067(4*n)`
-/

namespace A215695.P6136879289678017812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 (2 * n) - 2 * A187067 (4 * n)

end

end A215695.P6136879289678017812

namespace A215695

/-- `A028495(2*n)-2*A187067(4*n)` -/
def P6136879289678017812.Spec : Prop :=
  ∀ n, P6136879289678017812.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6136879289678017812.correct : P6136879289678017812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P6136879289678017812.a, A215695.P9601884467694227572.a] [A028495, A028495.P14445890505411110476.a, A187067, A187067.P10483011489162020215.a]

end A215695

/-! ## A215695.P7723926556337575597

`A096976(2*n)-Δ[A096976(2*n+1)]`
-/

namespace A215695.P7723926556337575597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n) - (f1 (n + 1) - f1 n)

end

end A215695.P7723926556337575597

namespace A215695

/-- `A096976(2*n)-Δ[A096976(2*n+1)]` -/
def P7723926556337575597.Spec : Prop :=
  ∀ n, P7723926556337575597.a n = A215695 n

end A215695

/-! ## A215695.P10139748577380102569

`A028495(2*n)-2*A006053(2*n+1)`
-/

namespace A215695.P10139748577380102569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 (2 * n) - 2 * A006053 (2 * n + 1)

end

end A215695.P10139748577380102569

namespace A215695

/-- `A028495(2*n)-2*A006053(2*n+1)` -/
def P10139748577380102569.Spec : Prop :=
  ∀ n, P10139748577380102569.a n = A215695 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10139748577380102569.correct : P10139748577380102569.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A215695] [A215695.P10139748577380102569.a, A215695.P9601884467694227572.a] [A006053, A006053.P997465434380662312.a, A028495, A028495.P14445890505411110476.a]

end A215695

/-! ## A215695.P1007766123488241842

`A052975(n)+A080937(n)-A060557(n)`
-/

namespace A215695.P1007766123488241842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052975 n + (A080937 n - A060557 n)

end

end A215695.P1007766123488241842

namespace A215695

/-- `A052975(n)+A080937(n)-A060557(n)` -/
def P1007766123488241842.Spec : Prop :=
  ∀ n, P1007766123488241842.a n = A215695 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1007766123488241842.correct : P1007766123488241842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A215695] [A215695.P1007766123488241842.a, A215695.P9601884467694227572.a] [A052975, A052975.P135535521190982982.a, A060557, A060557.P15859946953129485583.a, A080937, A080937.P5242318450844835685.a]

end A215695

/-!
# A215697: Primes p = 2x + 1 such that x^2 + x + 41 is prime.

The programs for A215697, the canonical program `A215697.P10072606105543298048` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A215697 has offset 1).

The definition of A215697 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2063 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A215697.P10072606105543298048

`p?[2*A056561(n+1)+1]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A215697

/-- `p?[2*A056561(n+1)+1]` -/
def P10072606105543298048.Spec : Prop :=
  ∀ n, P10072606105543298048.a n = A215697 (n + 1)

theorem P10072606105543298048.correct : P10072606105543298048.Spec := by
  intro n
  simp only [A215697, Nat.add_sub_cancel]

end A215697

/-! ## A215697.P13185063680323230188

`p?[2*A002837(n+1)-1]`
-/

namespace A215697.P13185063680323230188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002837 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A215697.P13185063680323230188

namespace A215697

/-- `p?[2*A002837(n+1)-1]` -/
def P13185063680323230188.Spec : Prop :=
  ∀ n, P13185063680323230188.a n = A215697 (n + 1)

end A215697

/-! ## A215697.P17517528280136515812

`p?[A056561(n+2)+A056561(n+2)+1]`
-/

namespace A215697.P17517528280136515812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056561 (n + 2) + (A056561 (n + 2) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A215697.P17517528280136515812

namespace A215697

/-- `p?[A056561(n+2)+A056561(n+2)+1]` -/
def P17517528280136515812.Spec : Prop :=
  ∀ n, P17517528280136515812.a n = A215697 (n + 1)

end A215697

/-! ## A215697.P16523141718632953752

`p?[A002837(n+2)+A002837(n+2)-1]`
-/

namespace A215697.P16523141718632953752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (n + 2) + (A002837 (n + 2) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A215697.P16523141718632953752

namespace A215697

/-- `p?[A002837(n+2)+A002837(n+2)-1]` -/
def P16523141718632953752.Spec : Prop :=
  ∀ n, P16523141718632953752.a n = A215697 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16523141718632953752.correct : P16523141718632953752.Spec := by
  intro n
  simp only [A215697, Nat.add_sub_cancel, A215697.P16523141718632953752.f1, A215697.P16523141718632953752.a, A215697.P10072606105543298048.f1, A215697.P10072606105543298048.a, A002837, A002837.P7544619151716994816.f1, A002837.P7544619151716994816.a, A056561, A056561.P30624226981984552.a, A007634, A007634.P6553228669938596276.f1, A007634.P6553228669938596276.f2, A007634.P6553228669938596276.a, A102609, A102609.P5262779225458545555.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A215697

/-! ## A215697.P17542444594237174606

`p?[A005843(A056561(n+1))+1]`
-/

namespace A215697.P17542444594237174606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A056561 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A215697.P17542444594237174606

namespace A215697

/-- `p?[A005843(A056561(n+1))+1]` -/
def P17542444594237174606.Spec : Prop :=
  ∀ n, P17542444594237174606.a n = A215697 (n + 1)

end A215697

/-! ## A215697.P8135782031243842629

`p?[A001222(A202018(n))+2*n]`
-/

namespace A215697.P8135782031243842629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A202018 n).toNat + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A215697.P8135782031243842629

namespace A215697

/-- `p?[A001222(A202018(n))+2*n]` -/
def P8135782031243842629.Spec : Prop :=
  ∀ n, P8135782031243842629.a n = A215697 (n + 1)

end A215697

/-!
# A215698: Number of primes of the form 1 + b^256 for 1 < b < 10^n.

The programs for A215698, there is no canonical definition to state claims against.
-/

/-! ## A215698.P7496810781173946053

`floor(ϕ*(n+1))*A333804(n)`
-/

namespace A215698.P7496810781173946053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋ * A333804 n

end

end A215698.P7496810781173946053

/-!
# A215699: Number of primes of the form 1 + b^512 for 1 < b < 10^n.

The programs for A215699, there is no canonical definition to state claims against.
-/

/-! ## A215699.P12213868197725376153

`A224602(n+1)%A000040(A000698(n))`
-/

namespace A215699.P12213868197725376153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A224602 (n + 1)) (A000040 (A000698 n).toNat)

end

end A215699.P12213868197725376153

