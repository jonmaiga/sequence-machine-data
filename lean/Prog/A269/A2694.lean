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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C006
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B006.C000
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
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A269400: Number of ordered ways to write n as w^2 + x^2 + y^2 + z^2 with 6*w^2*x^2 + 12*x^2*y^2 + 52*y^2*z^2 + 27*z^2*w^2 a square, where w,x,y are nonnegative integers and z is a positive integer.

The programs for A269400, there is no canonical definition to state claims against.
-/

/-! ## A269400.P5414000021484231772

`A231813(xor(A014681(n), A232955(n+1)))`
-/

namespace A269400.P5414000021484231772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231813 (Int.xor (A014681 n) (A232955 (n + 1))).toNat

end

end A269400.P5414000021484231772

/-!
# A269401: Permutation of natural numbers: a(1) = 1, a(A179016(1+n)) = 2*a(n), a(A213713(n)) = 1 + 2*a(n), where A179016 is the infinite trunk of binary beanstalk and A213713 is its complement.

The programs for A269401, there is no canonical definition to state claims against.
-/

/-! ## A269401.P6894092163529376428

`A269391(A269398(n+1))`
-/

namespace A269401.P6894092163529376428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269391 (A269398 (n + 1)).toNat

end

end A269401.P6894092163529376428

/-! ## A269401.P8011693802088924101

`fo[A269402(n+1)-1]+1`
-/

namespace A269401.P8011693802088924101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269402 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A269401.P8011693802088924101

/-! ## A269401.P13560329420522237829

`A003188(lt[A296159(n+1), n])`
-/

namespace A269401.P13560329420522237829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296159 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A269401.P13560329420522237829

/-!
# A269402: Permutation of natural numbers: a(1) = 1, a(2n) = A179016(1+a(n)), a(2n+1) = A213713(a(n)).

The programs for A269402, there is no canonical definition to state claims against.
-/

/-! ## A269402.P4555485843143476324

`A269397(A269392(n+1))`
-/

namespace A269402.P4555485843143476324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269397 (A269392 (n + 1)).toNat

end

end A269402.P4555485843143476324

/-! ## A269402.P9490472946050626537

`fo[A269401(n+1)-1]+1`
-/

namespace A269402.P9490472946050626537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269401 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A269402.P9490472946050626537

/-!
# A269403: Expansion of x*(2 - x + 2*x^2 + x^3)/((1 - x)^3*(1 + x + x^2 + x^3)).

The programs for A269403, the canonical program `A269403.P14476150001914930723` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269403 has offset 0).

The definition of A269403 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2x-x^2+2x^3+x^4)/(1-2x+x^2-x^4+2x^5-x^6))` (program `A269403.P14476150001914930723`, by `A269403.P14476150001914930723.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269403.P14476150001914930723

`ogf((2x-x^2+2x^3+x^4)/(1-2x+x^2-x^4+2x^5-x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269403

/-- `ogf((2x-x^2+2x^3+x^4)/(1-2x+x^2-x^4+2x^5-x^6))` -/
def P14476150001914930723.Spec : Prop :=
  ∀ n, P14476150001914930723.a n = A269403 n

theorem P14476150001914930723.correct : P14476150001914930723.Spec := by
  intro n
  simp only [A269403]

end A269403

/-! ## A269403.P3616215563859346854

`(2*n²+2*n+2*sin(π*n/2)-(-1)^n+1)/4`
-/

namespace A269403.P3616215563859346854
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 * n ^ 2 + 2 * n : ℝ) + 2 * Real.sin (Real.pi * (n : ℝ) / 2) - ((-1) ^ n : ℝ) + 1) / 4

end

end A269403.P3616215563859346854

namespace A269403

/-- `(2*n²+2*n+2*sin(π*n/2)-(-1)^n+1)/4` -/
def P3616215563859346854.Spec : Prop :=
  ∀ n, P3616215563859346854.a n = (A269403 n : ℝ)

end A269403

/-! ## A269403.P12302437823632036260

`2*a(n-1)-a(n-2)+a(n-4)-2*a(n-5)+a(n-6)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=6, a(4)=10, a(5)=16`
-/

namespace A269403.P12302437823632036260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 6, 10, 16] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 4) - 2 * a (n - 5) + a (n - 6)

end

end A269403.P12302437823632036260

namespace A269403

/-- `2*a(n-1)-a(n-2)+a(n-4)-2*a(n-5)+a(n-6)` -/
def P12302437823632036260.Spec : Prop :=
  ∀ n, P12302437823632036260.a n = A269403 n

/-- Found by the tactic `generating_function`. -/
theorem P12302437823632036260.correct : P12302437823632036260.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269403, Nat.add_sub_cancel, A269403.P12302437823632036260.a, A269403.P14476150001914930723.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269403

/-! ## A269403.P10057808589002432354

`Δ[round(n/4)]+∑[n]`
-/

namespace A269403.P10057808589002432354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A269403.P10057808589002432354

namespace A269403

/-- `Δ[round(n/4)]+∑[n]` -/
def P10057808589002432354.Spec : Prop :=
  ∀ n, P10057808589002432354.a n = A269403 n

end A269403

/-! ## A269403.P1107130303426502739

`∑[xor(n, 3*∑[n]%2)]`
-/

namespace A269403.P1107130303426502739
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (3 * ((∑ j ∈ Finset.range (n + 1), f2 j) % 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P1107130303426502739

namespace A269403

/-- `∑[xor(n, 3*∑[n]%2)]` -/
def P1107130303426502739.Spec : Prop :=
  ∀ n, (P1107130303426502739.a n : ℤ) = A269403 n

end A269403

/-! ## A269403.P2891010730512874217

`∑[a(n-4)+4]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=3`
-/

namespace A269403.P2891010730512874217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 1, 3] fun n f1 =>
  f1 (n - 4) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P2891010730512874217

namespace A269403

/-- `∑[a(n-4)+4]` -/
def P2891010730512874217.Spec : Prop :=
  ∀ n, (P2891010730512874217.a n : ℤ) = A269403 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2891010730512874217.correct : P2891010730512874217.Spec := by
  sequence_tactic Tactics.keepers_merged [A269403] [A269403.P2891010730512874217.f1, A269403.P2891010730512874217.a, A269403.P14476150001914930723.a] []

end A269403

/-! ## A269403.P11996609930028107521

`∑[∑[floor(a(n-4))]]` with `a(0)=0, a(1)=2, a(2)=-1, a(3)=2, a(4)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A269403.P11996609930028107521
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, -1, 2, 1] fun n f2 =>
  f2 (n - 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P11996609930028107521

namespace A269403

/-- `∑[∑[floor(a(n-4))]]` -/
def P11996609930028107521.Spec : Prop :=
  ∀ n, P11996609930028107521.a n = A269403 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11996609930028107521.correct : P11996609930028107521.Spec := by
  sequence_tactic Tactics.keepers_merged [A269403] [A269403.P11996609930028107521.f2, A269403.P11996609930028107521.f1, A269403.P11996609930028107521.a, A269403.P14476150001914930723.a] []

end A269403

/-! ## A269403.P16773280839096602976

`∑[∑[2-gcd(n+2, n-2)]+n]`
-/

namespace A269403.P16773280839096602976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Int.gcd (n + 2 : ℤ) ((n : ℤ) - 2) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P16773280839096602976

namespace A269403

/-- `∑[∑[2-gcd(n+2, n-2)]+n]` -/
def P16773280839096602976.Spec : Prop :=
  ∀ n, P16773280839096602976.a n = A269403 n

end A269403

/-! ## A269403.P11516474979451712603

`∑[2-((-1)^a(n-2)-a(n-2))]` with `a(0)=0, a(1)=2`
-/

namespace A269403.P11516474979451712603
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  2 - ((-1 : ℝ) ^ (f1 (n - 2)) - f1 (n - 2))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P11516474979451712603

namespace A269403

/-- `∑[2-((-1)^a(n-2)-a(n-2))]` -/
def P11516474979451712603.Spec : Prop :=
  ∀ n, P11516474979451712603.a n = (A269403 n : ℝ)

end A269403

/-! ## A269403.P9806948875176674201

`∑[A080412(n)]`
-/

namespace A269403.P9806948875176674201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P9806948875176674201

namespace A269403

/-- `∑[A080412(n)]` -/
def P9806948875176674201.Spec : Prop :=
  ∀ n, P9806948875176674201.a n = A269403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9806948875176674201.correct : P9806948875176674201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269403] [A269403.P9806948875176674201.f1, A269403.P9806948875176674201.a, A269403.P14476150001914930723.a] [A080412, A080412.P2468231339628318467.a]

end A269403

/-! ## A269403.P5223020629864303069

`∑[A116966(n)-1]`
-/

namespace A269403.P5223020629864303069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P5223020629864303069

namespace A269403

/-- `∑[A116966(n)-1]` -/
def P5223020629864303069.Spec : Prop :=
  ∀ n, P5223020629864303069.a n = A269403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5223020629864303069.correct : P5223020629864303069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269403] [A269403.P5223020629864303069.f1, A269403.P5223020629864303069.a, A269403.P14476150001914930723.a] [A116966, A116966.P7903116622855519725.a]

end A269403

/-! ## A269403.P14671813066984864209

`∑[xor(1, xor(n, A014695(n)))]`
-/

namespace A269403.P14671813066984864209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.xor (n : ℤ) (A014695 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P14671813066984864209

namespace A269403

/-- `∑[xor(1, xor(n, A014695(n)))]` -/
def P14671813066984864209.Spec : Prop :=
  ∀ n, P14671813066984864209.a n = A269403 n

end A269403

/-! ## A269403.P2526505458771268369

`∑[2-A157810(n+1)+n]`
-/

namespace A269403.P2526505458771268369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A157810 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P2526505458771268369

namespace A269403

/-- `∑[2-A157810(n+1)+n]` -/
def P2526505458771268369.Spec : Prop :=
  ∀ n, P2526505458771268369.a n = A269403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2526505458771268369.correct : P2526505458771268369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269403] [A269403.P2526505458771268369.f1, A269403.P2526505458771268369.a, A269403.P14476150001914930723.a] [A157810, A157810.P12658727289543899723.a]

end A269403

/-! ## A269403.P16900958308853119652

`∑[A133256(n+2)-2]`
-/

namespace A269403.P16900958308853119652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133256 (n + 2) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P16900958308853119652

namespace A269403

/-- `∑[A133256(n+2)-2]` -/
def P16900958308853119652.Spec : Prop :=
  ∀ n, P16900958308853119652.a n = A269403 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16900958308853119652.correct : P16900958308853119652.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269403, Nat.add_sub_cancel, A269403.P16900958308853119652.f1, A269403.P16900958308853119652.a, A269403.P14476150001914930723.a, A133256, A133256.P2548530837229111970.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 2, -1, 2, 1] [1, -2, 1, 0, -1, 2, -1] [1] [1, -2, 1, 0, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269403

/-! ## A269403.P3346212230647097662

`∑[n-A102560(n+2)]`
-/

namespace A269403.P3346212230647097662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A102560 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P3346212230647097662

namespace A269403

/-- `∑[n-A102560(n+2)]` -/
def P3346212230647097662.Spec : Prop :=
  ∀ n, P3346212230647097662.a n = A269403 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3346212230647097662.correct : P3346212230647097662.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269403, Nat.add_sub_cancel, A269403.P3346212230647097662.f1, A269403.P3346212230647097662.a, A269403.P14476150001914930723.a, A102560, A102560.P3921218091727018225.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 2, -1, 2, 1] [1, -2, 1, 0, -1, 2, -1] [1] [1, -2, 1, 0, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, -1] [1, 0, 0, 0, -1] [1, -1] [1, -1, 0, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269403

/-! ## A269403.P12458866958495053425

`∑[A140081(n+2)+n-1]`
-/

namespace A269403.P12458866958495053425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140081 (n + 2) + ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269403.P12458866958495053425

namespace A269403

/-- `∑[A140081(n+2)+n-1]` -/
def P12458866958495053425.Spec : Prop :=
  ∀ n, P12458866958495053425.a n = A269403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12458866958495053425.correct : P12458866958495053425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269403] [A269403.P12458866958495053425.f1, A269403.P12458866958495053425.a, A269403.P14476150001914930723.a] [A140081, A140081.P14265476151605300908.a]

end A269403

/-! ## A269403.P5687387767600069076

`A114220(A047493(n+1))`
-/

namespace A269403.P5687387767600069076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114220 (A047493 (n + 1)).toNat

end

end A269403.P5687387767600069076

namespace A269403

/-- `A114220(A047493(n+1))` -/
def P5687387767600069076.Spec : Prop :=
  ∀ n, P5687387767600069076.a n = A269403 n

end A269403

/-! ## A269403.P156030362075037416

`fp[A114104(n+1)]`
-/

namespace A269403.P156030362075037416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114104 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A269403.P156030362075037416

namespace A269403

/-- `fp[A114104(n+1)]` -/
def P156030362075037416.Spec : Prop :=
  ∀ n, (P156030362075037416.a n : ℤ) = A269403 n

end A269403

/-! ## A269403.P5055461323189146589

`eq[A049840(n+1), A114104(n+1)]`
-/

namespace A269403.P5055461323189146589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049840 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114104 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A269403.P5055461323189146589

namespace A269403

/-- `eq[A049840(n+1), A114104(n+1)]` -/
def P5055461323189146589.Spec : Prop :=
  ∀ n, (P5055461323189146589.a n : ℤ) = A269403 n

end A269403

/-! ## A269403.P5608871551084783582

`eq[A051173(n+1), A114104(n+1)]`
-/

namespace A269403.P5608871551084783582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051173 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114104 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A269403.P5608871551084783582

namespace A269403

/-- `eq[A051173(n+1), A114104(n+1)]` -/
def P5608871551084783582.Spec : Prop :=
  ∀ n, (P5608871551084783582.a n : ℤ) = A269403 n

end A269403

/-!
# A269405: Number of length-n 0..4 arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269405, there is no canonical definition to state claims against.
-/

/-! ## A269405.P18372879386151789562

`A269409(∑[n+4]+3)`
-/

namespace A269405.P18372879386151789562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A269405.P18372879386151789562

/-!
# A269406: Number of length-n 0..5 arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269406, there is no canonical definition to state claims against.
-/

/-! ## A269406.P13536852801334694336

`A269409(A046691(n+3))`
-/

namespace A269406.P13536852801334694336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (A046691 (n + 3)).toNat

end

end A269406.P13536852801334694336

/-!
# A269407: Number of length-n 0..6 arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269407, there is no canonical definition to state claims against.
-/

/-! ## A269407.P18381317718617656144

`A269409(A052905(n+3))`
-/

namespace A269407.P18381317718617656144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (A052905 (n + 3)).toNat

end

end A269407.P18381317718617656144

/-!
# A269408: Number of length-n 0..7 arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269408, there is no canonical definition to state claims against.
-/

/-! ## A269408.P249438975120171357

`A269409(A055999(n+4))`
-/

namespace A269408.P249438975120171357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (A055999 (n + 4)).toNat

end

end A269408.P249438975120171357

/-!
# A269409: T(n,k)=Number of length-n 0..k arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269409, there is no canonical definition to state claims against.
-/

/-! ## A269409.P18140315320606895692

`A269640(n+1)+A033483(A208673(n))`
-/

namespace A269409.P18140315320606895692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (n + 1) + A033483 (A208673 n).toNat

end

end A269409.P18140315320606895692

/-! ## A269409.P13503822748114252857

`A269640(n+1)+A033483(A238010(n))`
-/

namespace A269409.P13503822748114252857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (n + 1) + A033483 (A238010 n).toNat

end

end A269409.P13503822748114252857

/-! ## A269409.P17317089213313583820

`A269640(n+1)+A185238(A098446(n))`
-/

namespace A269409.P17317089213313583820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (n + 1) + A185238 (A098446 n).toNat

end

end A269409.P17317089213313583820

/-! ## A269409.P14206623528411987595

`A269640(n+1)+A025465(A355007(n))`
-/

namespace A269409.P14206623528411987595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (n + 1) + A025465 (A355007 n).toNat

end

end A269409.P14206623528411987595

/-! ## A269409.P15511507980286625964

`A269640(n+1)+A184993(A341981(n))`
-/

namespace A269409.P15511507980286625964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (n + 1) + A184993 (A341981 (n + 101)).toNat

end

end A269409.P15511507980286625964

/-!
# A269410: Number of length-4 0..n arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269410, the canonical program `A269410.P8671570137950642268` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269410 has offset 1).

The definition of A269410 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269410.P8671570137950642268

`ogf((9+18x-3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269410

/-- `ogf((9+18x-3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8671570137950642268.Spec : Prop :=
  ∀ n, P8671570137950642268.a n = A269410 (n + 1)

theorem P8671570137950642268.correct : P8671570137950642268.Spec := by
  intro n
  simp only [A269410, Nat.add_sub_cancel]

end A269410

/-! ## A269410.P592837413280458345

`(n+1)^4+4*(n+1)^3+7/2*(n+1)²+1/2*(n+1)`
-/

namespace A269410.P592837413280458345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 + 4 * (n + 1) ^ 3 : ℚ) + (7 : ℚ) / 2 * ((n + 1) ^ 2 : ℚ) + (1 : ℚ) / 2 * (n + 1 : ℚ)

end

end A269410.P592837413280458345

namespace A269410

/-- `(n+1)^4+4*(n+1)^3+7/2*(n+1)²+1/2*(n+1)` -/
def P592837413280458345.Spec : Prop :=
  ∀ n, P592837413280458345.a n = (A269410 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P592837413280458345.correct : P592837413280458345.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269410, Nat.add_sub_cancel, A269410.P592837413280458345.a, A269410.P8671570137950642268.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269410

/-! ## A269410.P1031630999614099856

`record[(1-(2-n)²)²]-∑[n]`
-/

namespace A269410.P1031630999614099856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (2 - (n : ℤ)) ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A269410.P1031630999614099856

namespace A269410

/-- `record[(1-(2-n)²)²]-∑[n]` -/
def P1031630999614099856.Spec : Prop :=
  ∀ n, P1031630999614099856.a n = A269410 (n + 1)

end A269410

/-! ## A269410.P6001524763720741686

`(1-(n+2)²)²-C(n+1, 2)`
-/

namespace A269410.P6001524763720741686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((n + 2) ^ 2 : ℤ)) ^ 2 - (Nat.choose (n + 1) 2 : ℤ)

end

end A269410.P6001524763720741686

namespace A269410

/-- `(1-(n+2)²)²-C(n+1, 2)` -/
def P6001524763720741686.Spec : Prop :=
  ∀ n, P6001524763720741686.a n = A269410 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6001524763720741686.correct : P6001524763720741686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269410, Nat.add_sub_cancel, A269410.P6001524763720741686.a, A269410.P8671570137950642268.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A269410

/-! ## A269410.P5954669199303213591

`or(1, ∑[4*(n+2)])*∑[n+1]`
-/

namespace A269410.P5954669199303213591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A269410.P5954669199303213591

namespace A269410

/-- `or(1, ∑[4*(n+2)])*∑[n+1]` -/
def P5954669199303213591.Spec : Prop :=
  ∀ n, (P5954669199303213591.a n : ℤ) = A269410 (n + 1)

end A269410

/-! ## A269410.P2712309061805738253

`3*∑[∑[lcm(2*n+1, 2*n+3)]]`
-/

namespace A269410.P2712309061805738253
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n + 1) (2 * n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269410.P2712309061805738253

namespace A269410

/-- `3*∑[∑[lcm(2*n+1, 2*n+3)]]` -/
def P2712309061805738253.Spec : Prop :=
  ∀ n, (P2712309061805738253.a n : ℤ) = A269410 (n + 1)

end A269410

/-! ## A269410.P16462086116522050157

`3*∑[A268484(n)]`
-/

namespace A269410.P16462086116522050157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268484 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269410.P16462086116522050157

namespace A269410

/-- `3*∑[A268484(n)]` -/
def P16462086116522050157.Spec : Prop :=
  ∀ n, P16462086116522050157.a n = A269410 (n + 1)

end A269410

/-! ## A269410.P6296088254823436770

`A253724(n+2)%A269436(n+1)`
-/

namespace A269410.P6296088254823436770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253724 (n + 2)) (A269436 (n + 1))

end

end A269410.P6296088254823436770

namespace A269410

/-- `A253724(n+2)%A269436(n+1)` -/
def P6296088254823436770.Spec : Prop :=
  ∀ n, P6296088254823436770.a n = A269410 (n + 1)

end A269410

/-! ## A269410.P1359164330212797739

`(A028884(n+1)+(n+1)²)*A000217(n+1)`
-/

namespace A269410.P1359164330212797739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028884 (n + 1) + ((n + 1) ^ 2 : ℤ)) * A000217 (n + 1)

end

end A269410.P1359164330212797739

namespace A269410

/-- `(A028884(n+1)+(n+1)²)*A000217(n+1)` -/
def P1359164330212797739.Spec : Prop :=
  ∀ n, P1359164330212797739.a n = A269410 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1359164330212797739.correct : P1359164330212797739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269410] [A269410.P1359164330212797739.a, A269410.P8671570137950642268.a] [A000217, A000217.P10269402890581615239.a, A028884, A028884.P6863667227585996307.a]

end A269410

/-!
# A269411: Number of length-5 0..n arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269411, the canonical program `A269411.P18291242426977570213` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269411 has offset 1).

The definition of A269411 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269411.P18291242426977570213

`ogf((12+87x+30x^2-9x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269411

/-- `ogf((12+87x+30x^2-9x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P18291242426977570213.Spec : Prop :=
  ∀ n, P18291242426977570213.a n = A269411 (n + 1)

theorem P18291242426977570213.correct : P18291242426977570213.Spec := by
  intro n
  simp only [A269411, Nat.add_sub_cancel]

end A269411

/-! ## A269411.P13523469212578714802

`(n+1)^5+5*(n+1)^4+11/2*(n+1)^3+(n+1)²-1/2*(n+1)`
-/

namespace A269411.P13523469212578714802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 5 + 5 * (n + 1) ^ 4 : ℚ) + (11 : ℚ) / 2 * ((n + 1) ^ 3 : ℚ) + ((n + 1) ^ 2 : ℚ) - (1 : ℚ) / 2 * (n + 1 : ℚ)

end

end A269411.P13523469212578714802

namespace A269411

/-- `(n+1)^5+5*(n+1)^4+11/2*(n+1)^3+(n+1)²-1/2*(n+1)` -/
def P13523469212578714802.Spec : Prop :=
  ∀ n, P13523469212578714802.a n = (A269411 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13523469212578714802.correct : P13523469212578714802.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269411, Nat.add_sub_cancel, A269411.P13523469212578714802.a, A269411.P18291242426977570213.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269411

/-! ## A269411.P18270724813511090663

`A269409(A167499(n+3))`
-/

namespace A269411.P18270724813511090663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (A167499 (n + 3)).toNat

end

end A269411.P18270724813511090663

namespace A269411

/-- `A269409(A167499(n+3))` -/
def P18270724813511090663.Spec : Prop :=
  ∀ n, P18270724813511090663.a n = A269411 (n + 1)

end A269411

/-!
# A269412: Number of length-6 0..n arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269412, the canonical program `A269412.P6774917461903500049` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269412 has offset 1).

The definition of A269412 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269412.P6774917461903500049

`ogf((16+282x+450x^2-10x^3-18x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269412

/-- `ogf((16+282x+450x^2-10x^3-18x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P6774917461903500049.Spec : Prop :=
  ∀ n, P6774917461903500049.a n = A269412 (n + 1)

theorem P6774917461903500049.correct : P6774917461903500049.Spec := by
  intro n
  simp only [A269412, Nat.add_sub_cancel]

end A269412

/-! ## A269412.P14676467512615912601

`(n+1)^6+6*(n+1)^5+8*(n+1)^4+5/3*(n+1)^3-(n+1)²+1/3*(n+1)`
-/

namespace A269412.P14676467512615912601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 6 + 6 * (n + 1) ^ 5 + 8 * (n + 1) ^ 4 : ℚ) + (5 : ℚ) / 3 * ((n + 1) ^ 3 : ℚ) - ((n + 1) ^ 2 : ℚ) + (1 : ℚ) / 3 * (n + 1 : ℚ)

end

end A269412.P14676467512615912601

namespace A269412

/-- `(n+1)^6+6*(n+1)^5+8*(n+1)^4+5/3*(n+1)^3-(n+1)²+1/3*(n+1)` -/
def P14676467512615912601.Spec : Prop :=
  ∀ n, P14676467512615912601.a n = (A269412 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14676467512615912601.correct : P14676467512615912601.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269412, Nat.add_sub_cancel, A269412.P14676467512615912601.a, A269412.P6774917461903500049.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269412

/-! ## A269412.P15246963579609629508

`A269409(A167499(n+4)+1)`
-/

namespace A269412.P15246963579609629508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (A167499 (n + 4) + 1).toNat

end

end A269412.P15246963579609629508

namespace A269412

/-- `A269409(A167499(n+4)+1)` -/
def P15246963579609629508.Spec : Prop :=
  ∀ n, P15246963579609629508.a n = A269412 (n + 1)

end A269412

/-!
# A269413: Number of length-7 0..n arrays with no repeated value greater than or equal to the previous repeated value.

The programs for A269413, there is no canonical definition to state claims against.
-/

/-! ## A269413.P594448815779006125

`A269409(A167499(n+5)+2)`
-/

namespace A269413.P594448815779006125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (A167499 (n + 5) + 2).toNat

end

end A269413.P594448815779006125

/-!
# A269414: Prime numbers that are the sum of one or more consecutive triangular numbers.

The programs for A269414, there is no canonical definition to state claims against.
-/

/-! ## A269414.P4195888218575295085

`p?[A034706(n+1)]`
-/

namespace A269414.P4195888218575295085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A269414.P4195888218575295085

/-! ## A269414.P16145744235375150645

`∩[A034706(n+1), A040116(n+1)]`
-/

namespace A269414.P16145744235375150645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040116 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P16145744235375150645

/-! ## A269414.P608882438746566072

`∩[A034706(n+1), A045405(n+1)]`
-/

namespace A269414.P608882438746566072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045405 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P608882438746566072

/-! ## A269414.P6412341571928977565

`∩[A034706(n+1), A045428(n+1)]`
-/

namespace A269414.P6412341571928977565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045428 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P6412341571928977565

/-! ## A269414.P3572704429005378453

`∩[A034706(n+1), A045393(n+1)]`
-/

namespace A269414.P3572704429005378453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P3572704429005378453

/-! ## A269414.P8090536916383343951

`∩[A034706(n+1), A045402(n+1)]`
-/

namespace A269414.P8090536916383343951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P8090536916383343951

/-! ## A269414.P4241787970090416885

`∩[A000040(n+1), A034706(n+1)]`
-/

namespace A269414.P4241787970090416885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P4241787970090416885

/-! ## A269414.P18371015101706049239

`∩[A004139(n+1), A034706(n+1)]`
-/

namespace A269414.P18371015101706049239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P18371015101706049239

/-! ## A269414.P3293973009334087437

`∩[A034706(n+1), A045319(n+1)]`
-/

namespace A269414.P3293973009334087437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P3293973009334087437

/-! ## A269414.P12578611501631335966

`∩[A034706(n+1), A049585(n+1)]`
-/

namespace A269414.P12578611501631335966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269414.P12578611501631335966

/-!
# A269416: Expansion of 3*(2 - x)/((1 - x)*(1 + x)^2).

The programs for A269416, the canonical program `A269416.P693326480443807211` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269416 has offset 0).

The definition of A269416 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((6-3x)/(1+x-x^2-x^3))` (program `A269416.P693326480443807211`, by `A269416.P693326480443807211.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269416.P693326480443807211

`ogf((6-3x)/(1+x-x^2-x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269416

/-- `ogf((6-3x)/(1+x-x^2-x^3))` -/
def P693326480443807211.Spec : Prop :=
  ∀ n, P693326480443807211.a n = A269416 n

theorem P693326480443807211.correct : P693326480443807211.Spec := by
  intro n
  simp only [A269416]

end A269416

/-! ## A269416.P10366128756945429574

`3*((-1)^n*6*n+(-1)^n*7+1)/4`
-/

namespace A269416.P10366128756945429574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * ((-1) ^ n * 6 * (n : ℤ) + (-1) ^ n * 7 + 1) : ℚ) / 4

end

end A269416.P10366128756945429574

namespace A269416

/-- `3*((-1)^n*6*n+(-1)^n*7+1)/4` -/
def P10366128756945429574.Spec : Prop :=
  ∀ n, P10366128756945429574.a n = (A269416 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10366128756945429574.correct : P10366128756945429574.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269416, Nat.add_sub_cancel, A269416.P10366128756945429574.a, A269416.P693326480443807211.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269416

/-! ## A269416.P16477501567053400882

`3*(-1)^n*A007494(n+1)`
-/

namespace A269416.P16477501567053400882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (-1) ^ n * A007494 (n + 1)

end

end A269416.P16477501567053400882

namespace A269416

/-- `3*(-1)^n*A007494(n+1)` -/
def P16477501567053400882.Spec : Prop :=
  ∀ n, P16477501567053400882.a n = A269416 n

end A269416

/-! ## A269416.P16356794870493181664

`∑[ogf((6-3x)/(1+2x+x^2))]`
-/

namespace A269416.P16356794870493181664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -3] [1, 2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269416.P16356794870493181664

namespace A269416

/-- `∑[ogf((6-3x)/(1+2x+x^2))]` -/
def P16356794870493181664.Spec : Prop :=
  ∀ n, P16356794870493181664.a n = A269416 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16356794870493181664.correct : P16356794870493181664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269416, Nat.add_sub_cancel, A269416.P16356794870493181664.f1, A269416.P16356794870493181664.a, A269416.P693326480443807211.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [6, -3] [1, 1, -1, -1] [1] [1, 1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [6, -3] [1, 2, 1] [1] [1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269416

/-! ## A269416.P867821047586402129

`(-1)^n*∑[3*gcd(2, n)]`
-/

namespace A269416.P867821047586402129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A269416.P867821047586402129

namespace A269416

/-- `(-1)^n*∑[3*gcd(2, n)]` -/
def P867821047586402129.Spec : Prop :=
  ∀ n, P867821047586402129.a n = A269416 n

end A269416

/-! ## A269416.P4664357231631435738

`6-(a(n-1)+9*and(1, n))` with `a(0)=6`
-/

namespace A269416.P4664357231631435738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  6 - (a (n - 1) + (9 * Nat.land 1 n : ℤ))

end

end A269416.P4664357231631435738

namespace A269416

/-- `6-(a(n-1)+9*and(1, n))` -/
def P4664357231631435738.Spec : Prop :=
  ∀ n, P4664357231631435738.a n = A269416 n

end A269416

/-! ## A269416.P1814905974339233147

`6-9*and(1, n)-a(n-1)` with `a(0)=6`
-/

namespace A269416.P1814905974339233147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  6 - (9 * Nat.land 1 n : ℤ) - a (n - 1)

end

end A269416.P1814905974339233147

namespace A269416

/-- `6-9*and(1, n)-a(n-1)` -/
def P1814905974339233147.Spec : Prop :=
  ∀ n, P1814905974339233147.a n = A269416 n

end A269416

/-! ## A269416.P7227862908747912005

`3*(-1)^n*∑[2-and(1, n)]`
-/

namespace A269416.P7227862908747912005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269416.P7227862908747912005

namespace A269416

/-- `3*(-1)^n*∑[2-and(1, n)]` -/
def P7227862908747912005.Spec : Prop :=
  ∀ n, P7227862908747912005.a n = A269416 n

end A269416

/-! ## A269416.P232209634331299212

`A040033(n)-(a(n-1)+6)` with `a(0)=6`
-/

namespace A269416.P232209634331299212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A040033 n - (a (n - 1) + 6)

end

end A269416.P232209634331299212

namespace A269416

/-- `A040033(n)-(a(n-1)+6)` -/
def P232209634331299212.Spec : Prop :=
  ∀ n, P232209634331299212.a n = A269416 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P232209634331299212.correct : P232209634331299212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269416] [A269416.P232209634331299212.a, A269416.P693326480443807211.a] [A040033, A040033.P13177403189699056928.a]

end A269416

/-! ## A269416.P10922316771176049942

`A168233(n+1)*A174971(n)+3`
-/

namespace A269416.P10922316771176049942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168233 (n + 1) * A174971 n + 3

end

end A269416.P10922316771176049942

namespace A269416

/-- `A168233(n+1)*A174971(n)+3` -/
def P10922316771176049942.Spec : Prop :=
  ∀ n, P10922316771176049942.a n = A269416 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10922316771176049942.correct : P10922316771176049942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269416] [A269416.P10922316771176049942.a, A269416.P693326480443807211.a] [A168233, A168233.P11416951452911761425.a, A174971, A174971.P17313138148612007809.a]

end A269416

/-! ## A269416.P9334852296726244419

`A084060(n+1)+A084060(n+1)+A084056(n)`
-/

namespace A269416.P9334852296726244419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084060 (n + 1) + (A084060 (n + 1) + A084056 n)

end

end A269416.P9334852296726244419

namespace A269416

/-- `A084060(n+1)+A084060(n+1)+A084056(n)` -/
def P9334852296726244419.Spec : Prop :=
  ∀ n, P9334852296726244419.a n = A269416 n

end A269416

/-! ## A269416.P2717897365974393288

`A084060(n+1)-A084056(n+2)`
-/

namespace A269416.P2717897365974393288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084060 (n + 1) - A084056 (n + 2)

end

end A269416.P2717897365974393288

namespace A269416

/-- `A084060(n+1)-A084056(n+2)` -/
def P2717897365974393288.Spec : Prop :=
  ∀ n, P2717897365974393288.a n = A269416 n

end A269416

/-! ## A269416.P8077783716892250967

`3*A133131(2*n+3)`
-/

namespace A269416.P8077783716892250967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A133131 (2 * n + 3)

end

end A269416.P8077783716892250967

namespace A269416

/-- `3*A133131(2*n+3)` -/
def P8077783716892250967.Spec : Prop :=
  ∀ n, P8077783716892250967.a n = A269416 n

end A269416

/-! ## A269416.P5007623068355972971

`Δ[A131742(2*n+1)-Δ[A131742(2*n+1)]]`
-/

namespace A269416.P5007623068355972971
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131742 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131742 (2 * n + 1) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269416.P5007623068355972971

namespace A269416

/-- `Δ[A131742(2*n+1)-Δ[A131742(2*n+1)]]` -/
def P5007623068355972971.Spec : Prop :=
  ∀ n, P5007623068355972971.a n = A269416 n

end A269416

/-! ## A269416.P1266127417276334139

`Δ[A174390(3*n)]`
-/

namespace A269416.P1266127417276334139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174390 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269416.P1266127417276334139

namespace A269416

/-- `Δ[A174390(3*n)]` -/
def P1266127417276334139.Spec : Prop :=
  ∀ n, P1266127417276334139.a n = A269416 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1266127417276334139.correct : P1266127417276334139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269416] [A269416.P1266127417276334139.f1, A269416.P1266127417276334139.a, A269416.P693326480443807211.a] [A174390, A174390.P10967133255524097014.a]

end A269416

/-! ## A269416.P17564722392354566824

`A319674(3*(n+1))`
-/

namespace A269416.P17564722392354566824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319674 (3 * (n + 1))

end

end A269416.P17564722392354566824

namespace A269416

/-- `A319674(3*(n+1))` -/
def P17564722392354566824.Spec : Prop :=
  ∀ n, P17564722392354566824.a n = A269416 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17564722392354566824.correct : P17564722392354566824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269416] [A269416.P17564722392354566824.a, A269416.P693326480443807211.a] [A319674, A319674.P12093248680778255113.a]

end A269416

/-! ## A269416.P6114185555491848559

`3*A001057(3*(n+1))`
-/

namespace A269416.P6114185555491848559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001057 (3 * (n + 1))

end

end A269416.P6114185555491848559

namespace A269416

/-- `3*A001057(3*(n+1))` -/
def P6114185555491848559.Spec : Prop :=
  ∀ n, P6114185555491848559.a n = A269416 n

end A269416

/-! ## A269416.P11092696958328790442

`A097140(A017197(n+1))`
-/

namespace A269416.P11092696958328790442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097140 (A017197 (n + 1)).toNat

end

end A269416.P11092696958328790442

namespace A269416

/-- `A097140(A017197(n+1))` -/
def P11092696958328790442.Spec : Prop :=
  ∀ n, P11092696958328790442.a n = A269416 n

end A269416

/-! ## A269416.P4769143754344728008

`A001057(A014681(A047264(A047264(n+2))))`
-/

namespace A269416.P4769143754344728008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A014681 (A047264 (A047264 (n + 2)).toNat).toNat).toNat

end

end A269416.P4769143754344728008

namespace A269416

/-- `A001057(A014681(A047264(A047264(n+2))))` -/
def P4769143754344728008.Spec : Prop :=
  ∀ n, P4769143754344728008.a n = A269416 n

end A269416

/-!
# A269420: Record (maximal) gaps between primes of the form 8k + 3.

The programs for A269420, there is no canonical definition to state claims against.
-/

/-! ## A269420.P1274618130077171447

`A269422(n+1)-A269421(n+1)`
-/

namespace A269420.P1274618130077171447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269422 (n + 1) - A269421 (n + 1)

end

end A269420.P1274618130077171447

/-! ## A269420.P15977936190481741034

`record[Δ[p?[8*n+11]]]`
-/

namespace A269420.P15977936190481741034
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 11

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269420.P15977936190481741034

/-! ## A269420.P5776090461233907485

`record[Δ[A007520(n+1)]]`
-/

namespace A269420.P5776090461233907485
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269420.P5776090461233907485

/-! ## A269420.P17360633487917838513

`record[A007520(n+2)-A007520(n+1)]`
-/

namespace A269420.P17360633487917838513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 2) - A007520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269420.P17360633487917838513

/-! ## A269420.P16375182290118559923

`record[A186298(n+2)-A186298(n+1)]`
-/

namespace A269420.P16375182290118559923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186298 (n + 2) - A186298 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269420.P16375182290118559923

/-!
# A269421: Primes 8k + 3 preceding the maximal gaps in A269420.

The programs for A269421, there is no canonical definition to state claims against.
-/

/-! ## A269421.P13039765041910263816

`A269422(n+1)-A269420(n+1)`
-/

namespace A269421.P13039765041910263816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269422 (n + 1) - A269420 (n + 1)

end

end A269421.P13039765041910263816

/-! ## A269421.P7942210990273876579

`A269422(n+1)-record[Δ[A007520(n+1)]]`
-/

namespace A269421.P7942210990273876579
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269422 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269421.P7942210990273876579

/-! ## A269421.P9855852751801791906

`A269422(n+1)-record[Δ[A186298(n+1)]]`
-/

namespace A269421.P9855852751801791906
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186298 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269422 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269421.P9855852751801791906

/-! ## A269421.P7064773047543684194

`A269422(n+1)-record[A007520(n+2)-A007520(n+1)]`
-/

namespace A269421.P7064773047543684194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 2) - A007520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269422 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269421.P7064773047543684194

/-! ## A269421.P5159244457747237764

`A269422(n+1)-record[A186298(n+2)-A186298(n+1)]`
-/

namespace A269421.P5159244457747237764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186298 (n + 2) - A186298 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269422 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269421.P5159244457747237764

/-!
# A269422: Primes 8k + 3 at the end of the maximal gaps in A269420.

The programs for A269422, there is no canonical definition to state claims against.
-/

/-! ## A269422.P10873114161941891762

`A269421(n+1)+A269420(n+1)`
-/

namespace A269422.P10873114161941891762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269421 (n + 1) + A269420 (n + 1)

end

end A269422.P10873114161941891762

/-! ## A269422.P2509508715593051433

`A269421(n+1)+record[Δ[A007520(n+1)]]`
-/

namespace A269422.P2509508715593051433
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269421 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269422.P2509508715593051433

/-! ## A269422.P10838257779220028173

`A269421(n+1)+record[A007520(n+2)-A007520(n+1)]`
-/

namespace A269422.P10838257779220028173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 2) - A007520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269421 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269422.P10838257779220028173

/-! ## A269422.P8868343238416884312

`A269421(n+1)+record[A186298(n+2)-A186298(n+1)]`
-/

namespace A269422.P8868343238416884312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186298 (n + 2) - A186298 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269421 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269422.P8868343238416884312

/-!
# A269424: Record (maximal) gaps between primes of the form 8k + 1.

The programs for A269424, there is no canonical definition to state claims against.
-/

/-! ## A269424.P13064910651492110647

`A269426(n+1)-A269425(n+1)`
-/

namespace A269424.P13064910651492110647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269426 (n + 1) - A269425 (n + 1)

end

end A269424.P13064910651492110647

/-! ## A269424.P15559925539745621232

`record[A007519(n+2)-A007519(n+1)]`
-/

namespace A269424.P15559925539745621232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 2) - A007519 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269424.P15559925539745621232

/-! ## A269424.P12122760299663689411

`record[A186295(n+2)-A186295(n+1)]`
-/

namespace A269424.P12122760299663689411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186295 (n + 2) - A186295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269424.P12122760299663689411

/-! ## A269424.P1256110427323643173

`record[A045390(n+3)-A045390(n+2)]`
-/

namespace A269424.P1256110427323643173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 3) - A045390 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269424.P1256110427323643173

/-! ## A269424.P9060118515260751054

`record[A007519(n+2)-A157115(A016813(n))]`
-/

namespace A269424.P9060118515260751054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 2) - A157115 (A016813 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269424.P9060118515260751054

/-!
# A269425: Primes 8k + 1 preceding the maximal gaps in A269424.

The programs for A269425, there is no canonical definition to state claims against.
-/

/-! ## A269425.P7879251544926970221

`A269426(n+1)-A269424(n+1)`
-/

namespace A269425.P7879251544926970221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269426 (n + 1) - A269424 (n + 1)

end

end A269425.P7879251544926970221

/-! ## A269425.P4752347578867197849

`A269426(n+1)-record[Δ[A007519(n+1)]]`
-/

namespace A269425.P4752347578867197849
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269426 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269425.P4752347578867197849

/-! ## A269425.P14176103170856573440

`A269426(n+1)-record[A007519(n+2)-A007519(n+1)]`
-/

namespace A269425.P14176103170856573440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 2) - A007519 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269426 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269425.P14176103170856573440

/-! ## A269425.P3962044026683253402

`A269426(n+1)-record[A186295(n+2)-A186295(n+1)]`
-/

namespace A269425.P3962044026683253402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186295 (n + 2) - A186295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269426 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269425.P3962044026683253402

/-! ## A269425.P16189970943032128878

`A269426(n+1)-record[A045390(n+3)-A045390(n+2)]`
-/

namespace A269425.P16189970943032128878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 3) - A045390 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269426 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269425.P16189970943032128878

/-!
# A269426: Primes 8k + 1 at the end of the maximal gaps in A269424.

The programs for A269426, there is no canonical definition to state claims against.
-/

/-! ## A269426.P7140731354166338637

`A269425(n+1)+A269424(n+1)`
-/

namespace A269426.P7140731354166338637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269425 (n + 1) + A269424 (n + 1)

end

end A269426.P7140731354166338637

/-! ## A269426.P16460376528765441892

`A269425(n+1)+record[Δ[A007519(n+1)]]`
-/

namespace A269426.P16460376528765441892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269425 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269426.P16460376528765441892

/-! ## A269426.P2948320694005144992

`A269425(n+1)+record[A007519(n+2)-A007519(n+1)]`
-/

namespace A269426.P2948320694005144992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 2) - A007519 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269425 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269426.P2948320694005144992

/-! ## A269426.P10290637783692318026

`A269425(n+1)+record[A186295(n+2)-A186295(n+1)]`
-/

namespace A269426.P10290637783692318026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186295 (n + 2) - A186295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269425 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269426.P10290637783692318026

/-! ## A269426.P7100235994205890156

`A269425(n+1)+record[A045390(n+3)-A045390(n+2)]`
-/

namespace A269426.P7100235994205890156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 3) - A045390 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269425 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269426.P7100235994205890156

/-!
# A269427: a(1) = 1, a(n) counts m < n for which n == a(m) (mod m).

The programs for A269427, there is no canonical definition to state claims against.
-/

/-! ## A269427.P1893671567780839225

`A322156(C(A243346(n+1), A183935(n+1)))`
-/

namespace A269427.P1893671567780839225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322156 (Nat.choose (A243346 (n + 1)).toNat (A183935 (n + 1)).toNat)

end

end A269427.P1893671567780839225

/-! ## A269427.P14822361330947564983

`A327657(A090752(2*n+1)+A090706(n))-and(1, n)`
-/

namespace A269427.P14822361330947564983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327657 (A090752 (2 * n + 1) + A090706 n).toNat - (Nat.land 1 n : ℤ)

end

end A269427.P14822361330947564983

/-! ## A269427.P12155325668900665333

`∑{e}[A176621(n), A006530(#)]`
-/

namespace A269427.P12155325668900665333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A006530 (Nat.factorization (f1 n).natAbs p)

end

end A269427.P12155325668900665333

/-! ## A269427.P1994135816613780249

`∑{e}[A176621(n), A007947(#)]`
-/

namespace A269427.P1994135816613780249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A007947 (Nat.factorization (f1 n).natAbs p)

end

end A269427.P1994135816613780249

/-! ## A269427.P5581244112392848231

`∑{e}[A176621(n), A020639(#)]`
-/

namespace A269427.P5581244112392848231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A020639 (Nat.factorization (f1 n).natAbs p)

end

end A269427.P5581244112392848231

/-!
# A269428: Alternating sum of heptagonal pyramidal numbers.

The programs for A269428, the canonical program `A269428.P1353859424116015135` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269428 has offset 0).

The definition of A269428 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269428.P1353859424116015135

`ogf((-x+4x^2)/(1+3x+2x^2-2x^3-3x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269428

/-- `ogf((-x+4x^2)/(1+3x+2x^2-2x^3-3x^4-x^5))` -/
def P1353859424116015135.Spec : Prop :=
  ∀ n, P1353859424116015135.a n = A269428 n

theorem P1353859424116015135.correct : P1353859424116015135.Spec := by
  intro n
  simp only [A269428]

end A269428

/-! ## A269428.P3562931660101514607

`((20*n^3+42*n²+4*n-9)*(-1)^n+9)/48`
-/

namespace A269428.P3562931660101514607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((20 * n ^ 3 + 42 * n ^ 2 + 4 * n : ℤ) - 9) * (-1) ^ n + 9 : ℚ) / 48

end

end A269428.P3562931660101514607

namespace A269428

/-- `((20*n^3+42*n²+4*n-9)*(-1)^n+9)/48` -/
def P3562931660101514607.Spec : Prop :=
  ∀ n, P3562931660101514607.a n = (A269428 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3562931660101514607.correct : P3562931660101514607.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269428, Nat.add_sub_cancel, A269428.P3562931660101514607.a, A269428.P1353859424116015135.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269428

/-! ## A269428.P9538816502052093462

`∑[(n^3-C(n, 3))*(-1)^n]`
-/

namespace A269428.P9538816502052093462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 3 : ℤ) - (Nat.choose n 3 : ℤ)) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269428.P9538816502052093462

namespace A269428

/-- `∑[(n^3-C(n, 3))*(-1)^n]` -/
def P9538816502052093462.Spec : Prop :=
  ∀ n, P9538816502052093462.a n = A269428 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9538816502052093462.correct : P9538816502052093462.Spec := by
  sequence_tactic Tactics.keepers_merged [A269428] [A269428.P9538816502052093462.f1, A269428.P9538816502052093462.a, A269428.P1353859424116015135.a] []

end A269428

/-! ## A269428.P15888183124935833622

`∑[(n^3-C(n, 3))/(-1)^n]`
-/

namespace A269428.P15888183124935833622
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 3 : ℤ) - (Nat.choose n 3 : ℤ) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269428.P15888183124935833622

namespace A269428

/-- `∑[(n^3-C(n, 3))/(-1)^n]` -/
def P15888183124935833622.Spec : Prop :=
  ∀ n, P15888183124935833622.a n = (A269428 n : ℚ)

end A269428

/-! ## A269428.P16519214911461023216

`A266085(n)-a(n-1)` with `a(0)=0`
-/

namespace A269428.P16519214911461023216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A266085 n - a (n - 1)

end

end A269428.P16519214911461023216

namespace A269428

/-- `A266085(n)-a(n-1)` -/
def P16519214911461023216.Spec : Prop :=
  ∀ n, P16519214911461023216.a n = A269428 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16519214911461023216.correct : P16519214911461023216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269428] [A269428.P16519214911461023216.a, A269428.P1353859424116015135.a] [A266085, A266085.P16460548113928175687.a]

end A269428

/-! ## A269428.P15133141857732116601

`∑[(-1)^n*A002413(n)]`
-/

namespace A269428.P15133141857732116601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A002413 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269428.P15133141857732116601

namespace A269428

/-- `∑[(-1)^n*A002413(n)]` -/
def P15133141857732116601.Spec : Prop :=
  ∀ n, P15133141857732116601.a n = A269428 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15133141857732116601.correct : P15133141857732116601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269428] [A269428.P15133141857732116601.f1, A269428.P15133141857732116601.a, A269428.P1353859424116015135.a] [A002413, A002413.P712612398417191463.a]

end A269428

/-! ## A269428.P11711672302416858895

`2*A269429(n)-A269440(n)`
-/

namespace A269428.P11711672302416858895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A269429 n - A269440 n

end

end A269428.P11711672302416858895

namespace A269428

/-- `2*A269429(n)-A269440(n)` -/
def P11711672302416858895.Spec : Prop :=
  ∀ n, P11711672302416858895.a n = A269428 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11711672302416858895.correct : P11711672302416858895.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269428, Nat.add_sub_cancel, A269428.P11711672302416858895.a, A269428.P1353859424116015135.a, A269429, A269429.P14143261597416979881.a, A269440, A269440.P9236787606833693504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269428

/-! ## A269428.P8973228207098054802

`∑[∑[A000566(n)]*A033999(n)]`
-/

namespace A269428.P8973228207098054802
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269428.P8973228207098054802

namespace A269428

/-- `∑[∑[A000566(n)]*A033999(n)]` -/
def P8973228207098054802.Spec : Prop :=
  ∀ n, P8973228207098054802.a n = A269428 n

end A269428

/-! ## A269428.P1051902443246548379

`A266677(n)+A269440(n)-A269429(n)`
-/

namespace A269428.P1051902443246548379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266677 n + (A269440 n - A269429 n)

end

end A269428.P1051902443246548379

namespace A269428

/-- `A266677(n)+A269440(n)-A269429(n)` -/
def P1051902443246548379.Spec : Prop :=
  ∀ n, P1051902443246548379.a n = A269428 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1051902443246548379.correct : P1051902443246548379.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269428, Nat.add_sub_cancel, A269428.P1051902443246548379.a, A269428.P1353859424116015135.a, A266677, A266677.P7243484111088345353.a, A269429, A269429.P14143261597416979881.a, A269440, A269440.P9236787606833693504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 3] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269428

/-! ## A269428.P428166037486754104

`A266677(n)+A269441(n)-A269440(n)`
-/

namespace A269428.P428166037486754104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266677 n + (A269441 n - A269440 n)

end

end A269428.P428166037486754104

namespace A269428

/-- `A266677(n)+A269441(n)-A269440(n)` -/
def P428166037486754104.Spec : Prop :=
  ∀ n, P428166037486754104.a n = A269428 n

/-- Found by the tactic `common_recurrence`. -/
theorem P428166037486754104.correct : P428166037486754104.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269428, Nat.add_sub_cancel, A269428.P428166037486754104.a, A269428.P1353859424116015135.a, A266677, A266677.P7243484111088345353.a, A269440, A269440.P9236787606833693504.a, A269441, A269441.P1256493309367302329.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 3] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269428

/-! ## A269428.P1872137673189149859

`A269429(n)+A269440(n)-A269441(n)`
-/

namespace A269428.P1872137673189149859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269429 n + (A269440 n - A269441 n)

end

end A269428.P1872137673189149859

namespace A269428

/-- `A269429(n)+A269440(n)-A269441(n)` -/
def P1872137673189149859.Spec : Prop :=
  ∀ n, P1872137673189149859.a n = A269428 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1872137673189149859.correct : P1872137673189149859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269428, Nat.add_sub_cancel, A269428.P1872137673189149859.a, A269428.P1353859424116015135.a, A269429, A269429.P14143261597416979881.a, A269440, A269440.P9236787606833693504.a, A269441, A269441.P1256493309367302329.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269428

/-!
# A269429: Alternating sum of octagonal pyramidal numbers.

The programs for A269429, the canonical program `A269429.P14143261597416979881` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269429 has offset 0).

The definition of A269429 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269429.P14143261597416979881

`ogf((-x+5x^2)/(1+3x+2x^2-2x^3-3x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269429

/-- `ogf((-x+5x^2)/(1+3x+2x^2-2x^3-3x^4-x^5))` -/
def P14143261597416979881.Spec : Prop :=
  ∀ n, P14143261597416979881.a n = A269429 n

theorem P14143261597416979881.correct : P14143261597416979881.Spec := by
  intro n
  simp only [A269429]

end A269429

/-! ## A269429.P1628284324470888317

`((2*n^3+4*n²-1)*(-1)^n+1)/4`
-/

namespace A269429.P1628284324470888317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * n ^ 3 + 4 * n ^ 2 : ℤ) - 1) * (-1) ^ n + 1 : ℚ) / 4

end

end A269429.P1628284324470888317

namespace A269429

/-- `((2*n^3+4*n²-1)*(-1)^n+1)/4` -/
def P1628284324470888317.Spec : Prop :=
  ∀ n, P1628284324470888317.a n = (A269429 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1628284324470888317.correct : P1628284324470888317.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269429, Nat.add_sub_cancel, A269429.P1628284324470888317.a, A269429.P14143261597416979881.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269429

/-! ## A269429.P16065213521445406843

`∑[(-1)^n*∑[A000567(n)]]`
-/

namespace A269429.P16065213521445406843
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269429.P16065213521445406843

namespace A269429

/-- `∑[(-1)^n*∑[A000567(n)]]` -/
def P16065213521445406843.Spec : Prop :=
  ∀ n, P16065213521445406843.a n = A269429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16065213521445406843.correct : P16065213521445406843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269429] [A269429.P16065213521445406843.f2, A269429.P16065213521445406843.f1, A269429.P16065213521445406843.a, A269429.P14143261597416979881.a] [A000567, A000567.P17850767079432249295.a]

end A269429

/-! ## A269429.P1569235966174272534

`∑[C(2*n, 2)/2*A131738(n)]`
-/

namespace A269429.P1569235966174272534
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) 2 : ℚ) / 2 * (A131738 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269429.P1569235966174272534

namespace A269429

/-- `∑[C(2*n, 2)/2*A131738(n)]` -/
def P1569235966174272534.Spec : Prop :=
  ∀ n, P1569235966174272534.a n = (A269429 n : ℚ)

end A269429

/-! ## A269429.P6157609877378514300

`∑[(-1)^n*∑[n]*A004273(n)]`
-/

namespace A269429.P6157609877378514300
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269429.P6157609877378514300

namespace A269429

/-- `∑[(-1)^n*∑[n]*A004273(n)]` -/
def P6157609877378514300.Spec : Prop :=
  ∀ n, P6157609877378514300.a n = A269429 n

end A269429

/-! ## A269429.P14995142889142895817

`2*A269428(n)-A266677(n)`
-/

namespace A269429.P14995142889142895817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A269428 n - A266677 n

end

end A269429.P14995142889142895817

namespace A269429

/-- `2*A269428(n)-A266677(n)` -/
def P14995142889142895817.Spec : Prop :=
  ∀ n, P14995142889142895817.a n = A269429 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14995142889142895817.correct : P14995142889142895817.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269429, Nat.add_sub_cancel, A269429.P14995142889142895817.a, A269429.P14143261597416979881.a, A266677, A266677.P7243484111088345353.a, A269428, A269428.P1353859424116015135.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 3] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269429

/-! ## A269429.P2641602786733255326

`2*A269440(n)-A269441(n)`
-/

namespace A269429.P2641602786733255326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A269440 n - A269441 n

end

end A269429.P2641602786733255326

namespace A269429

/-- `2*A269440(n)-A269441(n)` -/
def P2641602786733255326.Spec : Prop :=
  ∀ n, P2641602786733255326.a n = A269429 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2641602786733255326.correct : P2641602786733255326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269429, Nat.add_sub_cancel, A269429.P2641602786733255326.a, A269429.P14143261597416979881.a, A269440, A269440.P9236787606833693504.a, A269441, A269441.P1256493309367302329.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269429

/-! ## A269429.P3041508879543699932

`ceil(∑[A007588(n)]/A274922(n))`
-/

namespace A269429.P3041508879543699932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A274922 n : ℚ)⌉

end

end A269429.P3041508879543699932

namespace A269429

/-- `ceil(∑[A007588(n)]/A274922(n))` -/
def P3041508879543699932.Spec : Prop :=
  ∀ n, P3041508879543699932.a n = A269429 n

end A269429

/-! ## A269429.P1318180562111106616

`∑[∑[A000567(n)]*A033999(n)]`
-/

namespace A269429.P1318180562111106616
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269429.P1318180562111106616

namespace A269429

/-- `∑[∑[A000567(n)]*A033999(n)]` -/
def P1318180562111106616.Spec : Prop :=
  ∀ n, P1318180562111106616.a n = A269429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1318180562111106616.correct : P1318180562111106616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269429] [A269429.P1318180562111106616.f2, A269429.P1318180562111106616.f1, A269429.P1318180562111106616.a, A269429.P14143261597416979881.a] [A000567, A000567.P17850767079432249295.a, A033999, A033999.P17703899380244199787.a]

end A269429

/-! ## A269429.P5296481914720875795

`∑[∑[A033999(n)*A059722(n)]]`
-/

namespace A269429.P5296481914720875795
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A059722 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269429.P5296481914720875795

namespace A269429

/-- `∑[∑[A033999(n)*A059722(n)]]` -/
def P5296481914720875795.Spec : Prop :=
  ∀ n, P5296481914720875795.a n = A269429 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5296481914720875795.correct : P5296481914720875795.Spec := by
  sequence_tactic Tactics.window7_closers_references [A269429] [A269429.P5296481914720875795.f2, A269429.P5296481914720875795.f1, A269429.P5296481914720875795.a, A269429.P14143261597416979881.a] [A033999, A033999.P17703899380244199787.a, A059722, A059722.P11059442351168334169.a]

end A269429

/-! ## A269429.P11117263493334948365

`∑[∑[A000567(n)]*A009001(2*n)]`
-/

namespace A269429.P11117263493334948365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A009001 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269429.P11117263493334948365

namespace A269429

/-- `∑[∑[A000567(n)]*A009001(2*n)]` -/
def P11117263493334948365.Spec : Prop :=
  ∀ n, P11117263493334948365.a n = A269429 n

end A269429

/-! ## A269429.P10305636443588045403

`A269428(n)+A269441(n)-A269440(n)`
-/

namespace A269429.P10305636443588045403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269428 n + (A269441 n - A269440 n)

end

end A269429.P10305636443588045403

namespace A269429

/-- `A269428(n)+A269441(n)-A269440(n)` -/
def P10305636443588045403.Spec : Prop :=
  ∀ n, P10305636443588045403.a n = A269429 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10305636443588045403.correct : P10305636443588045403.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269429, Nat.add_sub_cancel, A269429.P10305636443588045403.a, A269429.P14143261597416979881.a, A269428, A269428.P1353859424116015135.a, A269440, A269440.P9236787606833693504.a, A269441, A269441.P1256493309367302329.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269429

/-! ## A269429.P538554842857709754

`A266677(n)-(A269428(n)-A269440(n))`
-/

namespace A269429.P538554842857709754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266677 n - (A269428 n - A269440 n)

end

end A269429.P538554842857709754

namespace A269429

/-- `A266677(n)-(A269428(n)-A269440(n))` -/
def P538554842857709754.Spec : Prop :=
  ∀ n, P538554842857709754.a n = A269429 n

/-- Found by the tactic `common_recurrence`. -/
theorem P538554842857709754.correct : P538554842857709754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269429, Nat.add_sub_cancel, A269429.P538554842857709754.a, A269429.P14143261597416979881.a, A266677, A266677.P7243484111088345353.a, A269428, A269428.P1353859424116015135.a, A269440, A269440.P9236787606833693504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 3] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269429

/-! ## A269429.P9363478882420128311

`A266085(n+1)-A232599(n+1)`
-/

namespace A269429.P9363478882420128311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266085 (n + 1) - A232599 (n + 1)

end

end A269429.P9363478882420128311

namespace A269429

/-- `A266085(n+1)-A232599(n+1)` -/
def P9363478882420128311.Spec : Prop :=
  ∀ n, P9363478882420128311.a n = A269429 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9363478882420128311.correct : P9363478882420128311.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269429, Nat.add_sub_cancel, A269429.P9363478882420128311.a, A269429.P14143261597416979881.a, A232599, A232599.P13059997152045742786.a, A266085, A266085.P16460548113928175687.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, -1, 4] [1, 2, 0, -2, -1] [1, 1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, -1, 4, -1] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269429

/-! ## A269429.P1493890881100914307

`∑[∑[A000567(n)]*A056594(2*n)]`
-/

namespace A269429.P1493890881100914307
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A056594 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269429.P1493890881100914307

namespace A269429

/-- `∑[∑[A000567(n)]*A056594(2*n)]` -/
def P1493890881100914307.Spec : Prop :=
  ∀ n, P1493890881100914307.a n = A269429 n

end A269429

/-!
# A269431: Number of length-n 0..4 arrays with no repeated value greater than the previous repeated value.

The programs for A269431, the canonical program `A269431.P11426188918551965382` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269431 has offset 1).

The definition of A269431 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 152 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269431.P11426188918551965382

`ogf((5-75x+400x^2-810x^3+120x^4+810x^5+560x^6+155x^7+20x^8+x^9)/(1-20x+155x^2-560x^3+810x^4+136x^5-810x^6-560x^7-155x^8-20x^9-x^10))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269431

/-- `ogf((5-75x+400x^2-810x^3+120x^4+810x^5+560x^6+155x^7+20x^8+x^9)/(1-20x+155x^2-560x^3+810x^4+136x^5-810x^6-560x^7-155x^8-20x^9-x^10))` -/
def P11426188918551965382.Spec : Prop :=
  ∀ n, P11426188918551965382.a n = A269431 (n + 1)

theorem P11426188918551965382.correct : P11426188918551965382.Spec := by
  intro n
  simp only [A269431, Nat.add_sub_cancel]

end A269431

/-! ## A269431.P12487424731111052591

`A269435(A027379(n+2))`
-/

namespace A269431.P12487424731111052591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (A027379 (n + 2)).toNat

end

end A269431.P12487424731111052591

namespace A269431

/-- `A269435(A027379(n+2))` -/
def P12487424731111052591.Spec : Prop :=
  ∀ n, P12487424731111052591.a n = A269431 (n + 1)

end A269431

/-!
# A269432: Number of length-n 0..5 arrays with no repeated value greater than the previous repeated value.

The programs for A269432, there is no canonical definition to state claims against.
-/

/-! ## A269432.P14645359878759414948

`A269435(A046691(n+3))`
-/

namespace A269432.P14645359878759414948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (A046691 (n + 3)).toNat

end

end A269432.P14645359878759414948

/-!
# A269433: Number of length-n 0..6 arrays with no repeated value greater than the previous repeated value.

The programs for A269433, there is no canonical definition to state claims against.
-/

/-! ## A269433.P12533869685905133203

`A269435(A052905(n+3))`
-/

namespace A269433.P12533869685905133203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (A052905 (n + 3)).toNat

end

end A269433.P12533869685905133203

/-!
# A269434: Number of length-n 0..7 arrays with no repeated value greater than the previous repeated value.

The programs for A269434, there is no canonical definition to state claims against.
-/

/-! ## A269434.P1904244130333783897

`A269435(A055999(n+4))`
-/

namespace A269434.P1904244130333783897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (A055999 (n + 4)).toNat

end

end A269434.P1904244130333783897

/-!
# A269435: T(n,k)=Number of length-n 0..k arrays with no repeated value greater than the previous repeated value.

The programs for A269435, there is no canonical definition to state claims against.
-/

/-! ## A269435.P3422585367241569751

`A269619(n+1)+A185238(A098446(n))`
-/

namespace A269435.P3422585367241569751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (n + 1) + A185238 (A098446 n).toNat

end

end A269435.P3422585367241569751

/-! ## A269435.P11050162677663756231

`A337380(A000032(n))+A269619(n+1)`
-/

namespace A269435.P11050162677663756231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337380 (A000032 n).toNat + A269619 (n + 1)

end

end A269435.P11050162677663756231

/-! ## A269435.P4270762567893563965

`A335460(A005709(n))+A269619(n+1)`
-/

namespace A269435.P4270762567893563965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335460 (A005709 n).toNat + A269619 (n + 1)

end

end A269435.P4270762567893563965

/-! ## A269435.P12129436375161992773

`A277007(A288972(n))+A269619(n+1)`
-/

namespace A269435.P12129436375161992773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277007 (A288972 n).toNat + A269619 (n + 1)

end

end A269435.P12129436375161992773

/-! ## A269435.P15611467943170294215

`A269619(n+1)+A011719(A320606(n+1))`
-/

namespace A269435.P15611467943170294215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (n + 1) + A011719 (A320606 (n + 1)).toNat

end

end A269435.P15611467943170294215

/-!
# A269436: Number of length-4 0..n arrays with no repeated value greater than the previous repeated value.

The programs for A269436, the canonical program `A269436.P17826969998145824677` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269436 has offset 1).

The definition of A269436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269436.P17826969998145824677

`ogf((15+3x+10x^2-5x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269436

/-- `ogf((15+3x+10x^2-5x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P17826969998145824677.Spec : Prop :=
  ∀ n, P17826969998145824677.a n = A269436 (n + 1)

theorem P17826969998145824677.correct : P17826969998145824677.Spec := by
  intro n
  simp only [A269436, Nat.add_sub_cancel]

end A269436

/-! ## A269436.P3344148806386962758

`(n+1)^4+4*(n+1)^3+11/2*(n+1)²+7/2*(n+1)+1`
-/

namespace A269436.P3344148806386962758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 + 4 * (n + 1) ^ 3 : ℚ) + (11 : ℚ) / 2 * ((n + 1) ^ 2 : ℚ) + (7 : ℚ) / 2 * (n + 1 : ℚ) + 1

end

end A269436.P3344148806386962758

namespace A269436

/-- `(n+1)^4+4*(n+1)^3+11/2*(n+1)²+7/2*(n+1)+1` -/
def P3344148806386962758.Spec : Prop :=
  ∀ n, P3344148806386962758.a n = (A269436 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3344148806386962758.correct : P3344148806386962758.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269436, Nat.add_sub_cancel, A269436.P3344148806386962758.a, A269436.P17826969998145824677.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269436

/-! ## A269436.P601824487737081033

`abs(C(n+2, 2)-(n+2)^4)`
-/

namespace A269436.P601824487737081033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (n + 2) 2 : ℤ) - ((n + 2) ^ 4 : ℤ)|

end

end A269436.P601824487737081033

namespace A269436

/-- `abs(C(n+2, 2)-(n+2)^4)` -/
def P601824487737081033.Spec : Prop :=
  ∀ n, P601824487737081033.a n = A269436 (n + 1)

end A269436

/-! ## A269436.P16792545497310009454

`abs((n+2)²²-C(n+2, 2))`
-/

namespace A269436.P16792545497310009454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(((n + 2) ^ 2) ^ 2 : ℤ) - (Nat.choose (n + 2) 2 : ℤ)|

end

end A269436.P16792545497310009454

namespace A269436

/-- `abs((n+2)²²-C(n+2, 2))` -/
def P16792545497310009454.Spec : Prop :=
  ∀ n, P16792545497310009454.a n = A269436 (n + 1)

end A269436

/-! ## A269436.P9108727033104289372

`abs(record[(2-n)²²]-∑[n+1])`
-/

namespace A269436.P9108727033104289372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 - (n : ℤ)) ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)|

end

end A269436.P9108727033104289372

namespace A269436

/-- `abs(record[(2-n)²²]-∑[n+1])` -/
def P9108727033104289372.Spec : Prop :=
  ∀ n, P9108727033104289372.a n = A269436 (n + 1)

end A269436

/-! ## A269436.P15643899851177418923

`(n+2)²²-∑[a(n-1)+1]` with `a(0)=1`
-/

namespace A269436.P15643899851177418923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A269436.P15643899851177418923

namespace A269436

/-- `(n+2)²²-∑[a(n-1)+1]` -/
def P15643899851177418923.Spec : Prop :=
  ∀ n, P15643899851177418923.a n = A269436 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15643899851177418923.correct : P15643899851177418923.Spec := by
  sequence_tactic Tactics.keepers_merged [A269436] [A269436.P15643899851177418923.f1, A269436.P15643899851177418923.a, A269436.P17826969998145824677.a] []

end A269436

/-! ## A269436.P8084573315729532540

`((n+1)²+(n+2)²)*C(n+3, 2)`
-/

namespace A269436.P8084573315729532540
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 + (n + 2) ^ 2) * Nat.choose (n + 3) 2

end

end A269436.P8084573315729532540

namespace A269436

/-- `((n+1)²+(n+2)²)*C(n+3, 2)` -/
def P8084573315729532540.Spec : Prop :=
  ∀ n, (P8084573315729532540.a n : ℤ) = A269436 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8084573315729532540.correct : P8084573315729532540.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269436, Nat.add_sub_cancel, A269436.P8084573315729532540.a, A269436.P17826969998145824677.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A269436

/-! ## A269436.P8537864870899638759

`(n+2)/2*A193608(n+1)`
-/

namespace A269436.P8537864870899638759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 2 * (A193608 (n + 1) : ℚ)

end

end A269436.P8537864870899638759

namespace A269436

/-- `(n+2)/2*A193608(n+1)` -/
def P8537864870899638759.Spec : Prop :=
  ∀ n, P8537864870899638759.a n = (A269436 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8537864870899638759.correct : P8537864870899638759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269436] [A269436.P8537864870899638759.a, A269436.P17826969998145824677.a] [A193608, A193608.P17244228149474031099.a]

end A269436

/-! ## A269436.P3071734118940996098

`(n+3)/(n+1)*A219086(n+1)`
-/

namespace A269436.P3071734118940996098
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / (n + 1 : ℚ) * (A219086 (n + 1) : ℚ)

end

end A269436.P3071734118940996098

namespace A269436

/-- `(n+3)/(n+1)*A219086(n+1)` -/
def P3071734118940996098.Spec : Prop :=
  ∀ n, P3071734118940996098.a n = (A269436 (n + 1) : ℚ)

end A269436

/-! ## A269436.P2423274163173446471

`lcm(∑[n+1]-(n+2)²², A006530(n+3))`
-/

namespace A269436.P2423274163173446471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (((n + 2) ^ 2) ^ 2 : ℤ)) (A006530 (n + 3))

end

end A269436.P2423274163173446471

namespace A269436

/-- `lcm(∑[n+1]-(n+2)²², A006530(n+3))` -/
def P2423274163173446471.Spec : Prop :=
  ∀ n, (P2423274163173446471.a n : ℤ) = A269436 (n + 1)

end A269436

/-! ## A269436.P227707800721647882

`A000217(n+2)*A099776(n+1)`
-/

namespace A269436.P227707800721647882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 2) * A099776 (n + 1)

end

end A269436.P227707800721647882

namespace A269436

/-- `A000217(n+2)*A099776(n+1)` -/
def P227707800721647882.Spec : Prop :=
  ∀ n, P227707800721647882.a n = A269436 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P227707800721647882.correct : P227707800721647882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269436] [A269436.P227707800721647882.a, A269436.P17826969998145824677.a] [A000217, A000217.P10269402890581615239.a, A099776, A099776.P2051460282799887681.a]

end A269436

/-! ## A269436.P5508047327161315605

`(A002593(n+2)+n+2)/2`
-/

namespace A269436.P5508047327161315605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002593 (n + 2) + (n + 2 : ℤ) : ℚ) / 2

end

end A269436.P5508047327161315605

namespace A269436

/-- `(A002593(n+2)+n+2)/2` -/
def P5508047327161315605.Spec : Prop :=
  ∀ n, P5508047327161315605.a n = (A269436 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5508047327161315605.correct : P5508047327161315605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269436, Nat.add_sub_cancel, A269436.P5508047327161315605.a, A269436.P17826969998145824677.a, A002593, A002593.P4819444549959463403.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [15, 3, 10, -5, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269436

/-! ## A269436.P1846135833609336672

`A000217(n+2)*A001844(n+1)`
-/

namespace A269436.P1846135833609336672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 2) * A001844 (n + 1)

end

end A269436.P1846135833609336672

namespace A269436

/-- `A000217(n+2)*A001844(n+1)` -/
def P1846135833609336672.Spec : Prop :=
  ∀ n, P1846135833609336672.a n = A269436 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1846135833609336672.correct : P1846135833609336672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269436] [A269436.P1846135833609336672.a, A269436.P17826969998145824677.a] [A000217, A000217.P10269402890581615239.a, A001844, A001844.P5037395199076350534.a]

end A269436

/-! ## A269436.P9201779220086556381

`(A055998(n)+3)*A001844(n+1)`
-/

namespace A269436.P9201779220086556381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A055998 n + 3) * A001844 (n + 1)

end

end A269436.P9201779220086556381

namespace A269436

/-- `(A055998(n)+3)*A001844(n+1)` -/
def P9201779220086556381.Spec : Prop :=
  ∀ n, P9201779220086556381.a n = A269436 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9201779220086556381.correct : P9201779220086556381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269436] [A269436.P9201779220086556381.a, A269436.P17826969998145824677.a] [A001844, A001844.P5037395199076350534.a, A055998, A055998.P11381458021141887221.a]

end A269436

/-! ## A269436.P261005216512211040

`(A000096(n+1)+1)*A001844(n+1)`
-/

namespace A269436.P261005216512211040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000096 (n + 1) + 1) * A001844 (n + 1)

end

end A269436.P261005216512211040

namespace A269436

/-- `(A000096(n+1)+1)*A001844(n+1)` -/
def P261005216512211040.Spec : Prop :=
  ∀ n, P261005216512211040.a n = A269436 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P261005216512211040.correct : P261005216512211040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269436] [A269436.P261005216512211040.a, A269436.P17826969998145824677.a] [A000096, A000096.P6925830517264718723.a, A001844, A001844.P5037395199076350534.a]

end A269436

/-! ## A269436.P2271385488085415420

`(A133263(n+1)+n)*A001844(n+1)`
-/

namespace A269436.P2271385488085415420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A133263 (n + 1) + (n : ℤ)) * A001844 (n + 1)

end

end A269436.P2271385488085415420

namespace A269436

/-- `(A133263(n+1)+n)*A001844(n+1)` -/
def P2271385488085415420.Spec : Prop :=
  ∀ n, P2271385488085415420.a n = A269436 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2271385488085415420.correct : P2271385488085415420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269436] [A269436.P2271385488085415420.a, A269436.P17826969998145824677.a] [A001844, A001844.P5037395199076350534.a, A133263, A133263.P2239587293626440969.a]

end A269436

/-! ## A269436.P14921143105554056404

`(A001844(n+1)-A005449(n+1))*A001844(n+1)`
-/

namespace A269436.P14921143105554056404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001844 (n + 1) - A005449 (n + 1)) * A001844 (n + 1)

end

end A269436.P14921143105554056404

namespace A269436

/-- `(A001844(n+1)-A005449(n+1))*A001844(n+1)` -/
def P14921143105554056404.Spec : Prop :=
  ∀ n, P14921143105554056404.a n = A269436 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14921143105554056404.correct : P14921143105554056404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269436] [A269436.P14921143105554056404.a, A269436.P17826969998145824677.a] [A001844, A001844.P5037395199076350534.a, A005449, A005449.P12864083839943164145.a]

end A269436

/-! ## A269436.P7697706020470377693

`A001844(n+1)*A059977(n+1)/A059827(n+2)`
-/

namespace A269436.P7697706020470377693
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001844 (n + 1) * A059977 (n + 1) : ℚ) / (A059827 (n + 2) : ℚ)

end

end A269436.P7697706020470377693

namespace A269436

/-- `A001844(n+1)*A059977(n+1)/A059827(n+2)` -/
def P7697706020470377693.Spec : Prop :=
  ∀ n, P7697706020470377693.a n = (A269436 (n + 1) : ℚ)

end A269436

/-! ## A269436.P5317127552953049234

`A001844(n+1)/A059977(n+1)*A059860(n+2)`
-/

namespace A269436.P5317127552953049234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001844 (n + 1) : ℚ) / (A059977 (n + 1) : ℚ) * (A059860 (n + 2) : ℚ)

end

end A269436.P5317127552953049234

namespace A269436

/-- `A001844(n+1)/A059977(n+1)*A059860(n+2)` -/
def P5317127552953049234.Spec : Prop :=
  ∀ n, P5317127552953049234.a n = (A269436 (n + 1) : ℚ)

end A269436

/-! ## A269436.P1043383984897444293

`(n+3)/2*A059722(n+2)`
-/

namespace A269436.P1043383984897444293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / 2 * (A059722 (n + 2) : ℚ)

end

end A269436.P1043383984897444293

namespace A269436

/-- `(n+3)/2*A059722(n+2)` -/
def P1043383984897444293.Spec : Prop :=
  ∀ n, P1043383984897444293.a n = (A269436 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1043383984897444293.correct : P1043383984897444293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269436] [A269436.P1043383984897444293.a, A269436.P17826969998145824677.a] [A059722, A059722.P11059442351168334169.a]

end A269436

/-!
# A269437: Number of length-5 0..n arrays with no repeated value greater than the previous repeated value.

The programs for A269437, the canonical program `A269437.P2153338991453722051` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269437 has offset 1).

The definition of A269437 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269437.P11364128345666996802

`ogf((28+54x+52x^2-19x^3+6x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A269437.P11364128345666996802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [28, 54, 52, -19, 6, -1] [1, -6, 15, -20, 15, -6, 1] n

end

end A269437.P11364128345666996802

namespace A269437

/-- `ogf((28+54x+52x^2-19x^3+6x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P11364128345666996802.Spec : Prop :=
  ∀ n, P11364128345666996802.a n = A269437 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11364128345666996802.correct : P11364128345666996802.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269437] [A269437.P11364128345666996802.a, A269437.P2153338991453722051.a] [A269436, A269436.P17826969998145824677.a]

end A269437

/-! ## A269437.P2285991542024921766

`(n+1)^5+5*(n+1)^4+17/2*(n+1)^3+8*(n+1)²+9/2*(n+1)+1`
-/

namespace A269437.P2285991542024921766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 5 + 5 * (n + 1) ^ 4 : ℚ) + (17 : ℚ) / 2 * ((n + 1) ^ 3 : ℚ) + (8 * (n + 1) ^ 2 : ℚ) + (9 : ℚ) / 2 * (n + 1 : ℚ) + 1

end

end A269437.P2285991542024921766

namespace A269437

/-- `(n+1)^5+5*(n+1)^4+17/2*(n+1)^3+8*(n+1)²+9/2*(n+1)+1` -/
def P2285991542024921766.Spec : Prop :=
  ∀ n, P2285991542024921766.a n = (A269437 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2285991542024921766.correct : P2285991542024921766.Spec := by
  sequence_tactic Tactics.window7_closers_references [A269437] [A269437.P2285991542024921766.a, A269437.P2153338991453722051.a] [A269436, A269436.P17826969998145824677.a]

end A269437

/-! ## A269437.P2153338991453722051

`(n+2)*(A269436(n+1)-(n+1)²)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A269437

/-- `(n+2)*(A269436(n+1)-(n+1)²)` -/
def P2153338991453722051.Spec : Prop :=
  ∀ n, P2153338991453722051.a n = A269437 (n + 1)

theorem P2153338991453722051.correct : P2153338991453722051.Spec := by
  intro n
  simp only [A269437, Nat.add_sub_cancel]

end A269437

/-! ## A269437.P6529827427888785483

`A269435(A167499(n+3))`
-/

namespace A269437.P6529827427888785483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (A167499 (n + 3)).toNat

end

end A269437.P6529827427888785483

namespace A269437

/-- `A269435(A167499(n+3))` -/
def P6529827427888785483.Spec : Prop :=
  ∀ n, P6529827427888785483.a n = A269437 (n + 1)

end A269437

/-!
# A269438: Number of length-6 0..n arrays with no repeated value greater than the previous repeated value.

The programs for A269438, the canonical program `A269438.P1387684861713243976` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269438 has offset 1).

The definition of A269438 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269438.P1387684861713243976

`ogf((51+265x+391x^2+14x^3+5x^4-7x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269438

/-- `ogf((51+265x+391x^2+14x^3+5x^4-7x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P1387684861713243976.Spec : Prop :=
  ∀ n, P1387684861713243976.a n = A269438 (n + 1)

theorem P1387684861713243976.correct : P1387684861713243976.Spec := by
  intro n
  simp only [A269438, Nat.add_sub_cancel]

end A269438

/-! ## A269438.P17693363107339453993

`A269435(A166136(n+4))`
-/

namespace A269438.P17693363107339453993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (A166136 (n + 4)).toNat

end

end A269438.P17693363107339453993

namespace A269438

/-- `A269435(A166136(n+4))` -/
def P17693363107339453993.Spec : Prop :=
  ∀ n, P17693363107339453993.a n = A269438 (n + 1)

end A269438

/-!
# A269439: Number of length-7 0..n arrays with no repeated value greater than the previous repeated value.

The programs for A269439, there is no canonical definition to state claims against.
-/

/-! ## A269439.P5605461600631998054

`A269435(A167499(n+5)+2)`
-/

namespace A269439.P5605461600631998054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (A167499 (n + 5) + 2).toNat

end

end A269439.P5605461600631998054

/-!
# A269440: Alternating sum of 9-gonal (or decagonal) pyramidal numbers.

The programs for A269440, the canonical program `A269440.P9236787606833693504` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269440 has offset 0).

The definition of A269440 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269440.P9236787606833693504

`ogf((-x+6x^2)/(1+3x+2x^2-2x^3-3x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269440

/-- `ogf((-x+6x^2)/(1+3x+2x^2-2x^3-3x^4-x^5))` -/
def P9236787606833693504.Spec : Prop :=
  ∀ n, P9236787606833693504.a n = A269440 n

theorem P9236787606833693504.correct : P9236787606833693504.Spec := by
  intro n
  simp only [A269440]

end A269440

/-! ## A269440.P17388955782527111667

`(-1)^n*(2*n-1)*(14*n²+34*n+15)/48+5/16`
-/

namespace A269440.P17388955782527111667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * ((2 * n : ℤ) - 1) * (14 * n ^ 2 + 34 * n + 15 : ℤ) : ℚ) / 48 + (5 : ℚ) / 16

end

end A269440.P17388955782527111667

namespace A269440

/-- `(-1)^n*(2*n-1)*(14*n²+34*n+15)/48+5/16` -/
def P17388955782527111667.Spec : Prop :=
  ∀ n, P17388955782527111667.a n = (A269440 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17388955782527111667.correct : P17388955782527111667.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269440, Nat.add_sub_cancel, A269440.P17388955782527111667.a, A269440.P9236787606833693504.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269440

/-! ## A269440.P3444184307448019018

`∑[(-1)^n*A007584(n)]`
-/

namespace A269440.P3444184307448019018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A007584 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269440.P3444184307448019018

namespace A269440

/-- `∑[(-1)^n*A007584(n)]` -/
def P3444184307448019018.Spec : Prop :=
  ∀ n, P3444184307448019018.a n = A269440 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3444184307448019018.correct : P3444184307448019018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269440] [A269440.P3444184307448019018.f1, A269440.P3444184307448019018.a, A269440.P9236787606833693504.a] [A007584, A007584.P4702603288148869977.a]

end A269440

/-! ## A269440.P2168664101738693177

`∑[(-1)^n*∑[A001106(n)]]`
-/

namespace A269440.P2168664101738693177
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001106 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269440.P2168664101738693177

namespace A269440

/-- `∑[(-1)^n*∑[A001106(n)]]` -/
def P2168664101738693177.Spec : Prop :=
  ∀ n, P2168664101738693177.a n = A269440 n

end A269440

/-! ## A269440.P15020234869951778476

`∑[∑[a(n-2)+7]]*A062157(n+1)` with `a(0)=0, a(1)=1`
-/

namespace A269440.P15020234869951778476
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 2) + 7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A062157 (n + 1)

end

end A269440.P15020234869951778476

namespace A269440

/-- `∑[∑[a(n-2)+7]]*A062157(n+1)` -/
def P15020234869951778476.Spec : Prop :=
  ∀ n, P15020234869951778476.a n = A269440 n

end A269440

/-! ## A269440.P4248645485655225959

`∑[A007584(n)*A033999(n)]`
-/

namespace A269440.P4248645485655225959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007584 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269440.P4248645485655225959

namespace A269440

/-- `∑[A007584(n)*A033999(n)]` -/
def P4248645485655225959.Spec : Prop :=
  ∀ n, P4248645485655225959.a n = A269440 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4248645485655225959.correct : P4248645485655225959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269440] [A269440.P4248645485655225959.f1, A269440.P4248645485655225959.a, A269440.P9236787606833693504.a] [A007584, A007584.P4702603288148869977.a, A033999, A033999.P17703899380244199787.a]

end A269440

/-! ## A269440.P16232361259568170757

`(A269441(n)+A269429(n))/2`
-/

namespace A269440.P16232361259568170757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269441 n + A269429 n : ℚ) / 2

end

end A269440.P16232361259568170757

namespace A269440

/-- `(A269441(n)+A269429(n))/2` -/
def P16232361259568170757.Spec : Prop :=
  ∀ n, P16232361259568170757.a n = (A269440 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16232361259568170757.correct : P16232361259568170757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269440, Nat.add_sub_cancel, A269440.P16232361259568170757.a, A269440.P9236787606833693504.a, A269429, A269429.P14143261597416979881.a, A269441, A269441.P1256493309367302329.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269440

/-! ## A269440.P7250990309237972458

`∑[∑[A001106(n)]*A033999(n)]`
-/

namespace A269440.P7250990309237972458
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001106 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269440.P7250990309237972458

namespace A269440

/-- `∑[∑[A001106(n)]*A033999(n)]` -/
def P7250990309237972458.Spec : Prop :=
  ∀ n, P7250990309237972458.a n = A269440 n

end A269440

/-! ## A269440.P5611168744510284526

`∑[∑[A047274(n+1)]]*A033999(n)`
-/

namespace A269440.P5611168744510284526
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047274 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A269440.P5611168744510284526

namespace A269440

/-- `∑[∑[A047274(n+1)]]*A033999(n)` -/
def P5611168744510284526.Spec : Prop :=
  ∀ n, P5611168744510284526.a n = A269440 n

end A269440

/-!
# A269441: Alternating sum of 10-gonal (or decagonal) pyramidal numbers.

The programs for A269441, the canonical program `A269441.P1256493309367302329` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269441 has offset 0).

The definition of A269441 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269441.P1256493309367302329

`ogf((-x+7x^2)/(1+3x+2x^2-2x^3-3x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269441

/-- `ogf((-x+7x^2)/(1+3x+2x^2-2x^3-3x^4-x^5))` -/
def P1256493309367302329.Spec : Prop :=
  ∀ n, P1256493309367302329.a n = A269441 n

theorem P1256493309367302329.correct : P1256493309367302329.Spec := by
  intro n
  simp only [A269441]

end A269441

/-! ## A269441.P6044820714139515567

`((-1)^n*(16*n^3+30*n²-4*n-9)+9)/24`
-/

namespace A269441.P6044820714139515567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * ((16 * n ^ 3 + 30 * n ^ 2 : ℤ) - (4 * n : ℤ) - 9) + 9 : ℚ) / 24

end

end A269441.P6044820714139515567

namespace A269441

/-- `((-1)^n*(16*n^3+30*n²-4*n-9)+9)/24` -/
def P6044820714139515567.Spec : Prop :=
  ∀ n, P6044820714139515567.a n = (A269441 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6044820714139515567.correct : P6044820714139515567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269441, Nat.add_sub_cancel, A269441.P6044820714139515567.a, A269441.P1256493309367302329.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269441

/-! ## A269441.P10625909146281043509

`(-1)^n*∑[∑[record[or(6, n)-6]]]`
-/

namespace A269441.P10625909146281043509
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 6 n : ℤ) - 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269441.P10625909146281043509

namespace A269441

/-- `(-1)^n*∑[∑[record[or(6, n)-6]]]` -/
def P10625909146281043509.Spec : Prop :=
  ∀ n, P10625909146281043509.a n = A269441 n

end A269441

/-! ## A269441.P9426924913468140039

`(-1)^n*∑[A139591(n)]`
-/

namespace A269441.P9426924913468140039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139591 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269441.P9426924913468140039

namespace A269441

/-- `(-1)^n*∑[A139591(n)]` -/
def P9426924913468140039.Spec : Prop :=
  ∀ n, P9426924913468140039.a n = A269441 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9426924913468140039.correct : P9426924913468140039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269441] [A269441.P9426924913468140039.f1, A269441.P9426924913468140039.a, A269441.P1256493309367302329.a] [A139591, A139591.P4665335111095035041.a]

end A269441

/-! ## A269441.P176824556470326054

`∑[(-1)^n*A007585(n)]`
-/

namespace A269441.P176824556470326054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A007585 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269441.P176824556470326054

namespace A269441

/-- `∑[(-1)^n*A007585(n)]` -/
def P176824556470326054.Spec : Prop :=
  ∀ n, P176824556470326054.a n = A269441 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P176824556470326054.correct : P176824556470326054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269441] [A269441.P176824556470326054.f1, A269441.P176824556470326054.a, A269441.P1256493309367302329.a] [A007585, A007585.P2735823859502521581.a]

end A269441

/-! ## A269441.P7834697170460920174

`∑[∑[A001107(n)]*(-1)^n]`
-/

namespace A269441.P7834697170460920174
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001107 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269441.P7834697170460920174

namespace A269441

/-- `∑[∑[A001107(n)]*(-1)^n]` -/
def P7834697170460920174.Spec : Prop :=
  ∀ n, P7834697170460920174.a n = A269441 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7834697170460920174.correct : P7834697170460920174.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269441] [A269441.P7834697170460920174.f2, A269441.P7834697170460920174.f1, A269441.P7834697170460920174.a, A269441.P1256493309367302329.a] [A001107, A001107.P15766833630772781234.a]

end A269441

/-! ## A269441.P12630705173518788831

`∑[A007585(n)*A033999(n)]`
-/

namespace A269441.P12630705173518788831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007585 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269441.P12630705173518788831

namespace A269441

/-- `∑[A007585(n)*A033999(n)]` -/
def P12630705173518788831.Spec : Prop :=
  ∀ n, P12630705173518788831.a n = A269441 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12630705173518788831.correct : P12630705173518788831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269441] [A269441.P12630705173518788831.f1, A269441.P12630705173518788831.a, A269441.P1256493309367302329.a] [A007585, A007585.P2735823859502521581.a, A033999, A033999.P17703899380244199787.a]

end A269441

/-! ## A269441.P1278642686456409370

`2*A269429(n)-A266677(n)`
-/

namespace A269441.P1278642686456409370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A269429 n - A266677 n

end

end A269441.P1278642686456409370

namespace A269441

/-- `2*A269429(n)-A266677(n)` -/
def P1278642686456409370.Spec : Prop :=
  ∀ n, P1278642686456409370.a n = A269441 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1278642686456409370.correct : P1278642686456409370.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269441, Nat.add_sub_cancel, A269441.P1278642686456409370.a, A269441.P1256493309367302329.a, A266677, A266677.P7243484111088345353.a, A269429, A269429.P14143261597416979881.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 3] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269441

/-! ## A269441.P9891722567129599464

`2*A269440(n)-A269429(n)`
-/

namespace A269441.P9891722567129599464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A269440 n - A269429 n

end

end A269441.P9891722567129599464

namespace A269441

/-- `2*A269440(n)-A269429(n)` -/
def P9891722567129599464.Spec : Prop :=
  ∀ n, P9891722567129599464.a n = A269441 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9891722567129599464.correct : P9891722567129599464.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269441, Nat.add_sub_cancel, A269441.P9891722567129599464.a, A269441.P1256493309367302329.a, A269429, A269429.P14143261597416979881.a, A269440, A269440.P9236787606833693504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269441

/-! ## A269441.P1272594076717588494

`A269428(n)+A269440(n)-A266677(n)`
-/

namespace A269441.P1272594076717588494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269428 n + (A269440 n - A266677 n)

end

end A269441.P1272594076717588494

namespace A269441

/-- `A269428(n)+A269440(n)-A266677(n)` -/
def P1272594076717588494.Spec : Prop :=
  ∀ n, P1272594076717588494.a n = A269441 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1272594076717588494.correct : P1272594076717588494.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269441, Nat.add_sub_cancel, A269441.P1272594076717588494.a, A269441.P1256493309367302329.a, A266677, A266677.P7243484111088345353.a, A269428, A269428.P1353859424116015135.a, A269440, A269440.P9236787606833693504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 3] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269441

/-! ## A269441.P11714631960524578128

`A269429(n)+A269440(n)-A269428(n)`
-/

namespace A269441.P11714631960524578128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269429 n + (A269440 n - A269428 n)

end

end A269441.P11714631960524578128

namespace A269441

/-- `A269429(n)+A269440(n)-A269428(n)` -/
def P11714631960524578128.Spec : Prop :=
  ∀ n, P11714631960524578128.a n = A269441 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11714631960524578128.correct : P11714631960524578128.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269441, Nat.add_sub_cancel, A269441.P11714631960524578128.a, A269441.P1256493309367302329.a, A269428, A269428.P1353859424116015135.a, A269429, A269429.P14143261597416979881.a, A269440, A269440.P9236787606833693504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 7] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 6] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 5] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1, 4] [1, 3, 2, -2, -3, -1] [1] [1, 3, 2, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269441

/-!
# A269442: a(n) = n*(n^8 + 1)*(n^4 + 1)*(n^2 + 1)*(n + 1) + 1.

The programs for A269442, the canonical program `A269442.P12983990812869124283` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269442 has offset 0).

The definition of A269442 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n^8+1)*(n^4+1)*(n²+1)*(n+1)+1` (program `A269442.P12983990812869124283`, by `A269442.P12983990812869124283.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269442.P12983990812869124283

`n*(n^8+1)*(n^4+1)*(n²+1)*(n+1)+1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269442

/-- `n*(n^8+1)*(n^4+1)*(n²+1)*(n+1)+1` -/
def P12983990812869124283.Spec : Prop :=
  ∀ n, (P12983990812869124283.a n : ℤ) = A269442 n

theorem P12983990812869124283.correct : P12983990812869124283.Spec := by
  intro n
  simp only [A269442]

end A269442

/-! ## A269442.P13448103808523537308

`∑{#}[16, n^#]`
-/

namespace A269442.P13448103808523537308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n ^ k

end

end A269442.P13448103808523537308

namespace A269442

/-- `∑{#}[16, n^#]` -/
def P13448103808523537308.Spec : Prop :=
  ∀ n, (P13448103808523537308.a n : ℤ) = A269442 n

end A269442

/-! ## A269442.P16244205459762640802

`or(1, n*A105312(n))`
-/

namespace A269442.P16244205459762640802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n : ℤ) * A105312 n)

end

end A269442.P16244205459762640802

namespace A269442

/-- `or(1, n*A105312(n))` -/
def P16244205459762640802.Spec : Prop :=
  ∀ n, P16244205459762640802.a n = A269442 n

end A269442

/-! ## A269442.P13699238870174036256

`A253240(eq[17, A002262(n)])`
-/

namespace A269442.P13699238870174036256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253240 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269442.P13699238870174036256

namespace A269442

/-- `A253240(eq[17, A002262(n)])` -/
def P13699238870174036256.Spec : Prop :=
  ∀ n, P13699238870174036256.a n = A269442 n

end A269442

/-! ## A269442.P11483039061546661629

`A104881(eq[16, A002262(n)])`
-/

namespace A269442.P11483039061546661629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104881 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269442.P11483039061546661629

namespace A269442

/-- `A104881(eq[16, A002262(n)])` -/
def P11483039061546661629.Spec : Prop :=
  ∀ n, P11483039061546661629.a n = A269442 n

end A269442

/-!
# A269445: a(n) = Sum_{k=0..n} floor(k/13).

The programs for A269445, the canonical program `A269445.P7335728331738157294` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269445 has offset 0).

The definition of A269445 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269445.P7335728331738157294

`ogf(x^13/(1-2x+x^2-x^13+2x^14-x^15))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269445

/-- `ogf(x^13/(1-2x+x^2-x^13+2x^14-x^15))` -/
def P7335728331738157294.Spec : Prop :=
  ∀ n, P7335728331738157294.a n = A269445 n

theorem P7335728331738157294.correct : P7335728331738157294.Spec := by
  intro n
  simp only [A269445]

end A269445

/-! ## A269445.P661642234774233245

`∑[floor(n/13)]`
-/

namespace A269445.P661642234774233245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 13⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269445.P661642234774233245

namespace A269445

/-- `∑[floor(n/13)]` -/
def P661642234774233245.Spec : Prop :=
  ∀ n, P661642234774233245.a n = A269445 n

end A269445

/-! ## A269445.P5564299956583900013

`∑[n-n%13]/13`
-/

namespace A269445.P5564299956583900013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((n % 13 : ℕ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 13

end

end A269445.P5564299956583900013

namespace A269445

/-- `∑[n-n%13]/13` -/
def P5564299956583900013.Spec : Prop :=
  ∀ n, P5564299956583900013.a n = (A269445 n : ℚ)

end A269445

/-! ## A269445.P13932295568838716397

`floor(a(n-1)+n/13)` with `a(0)=0`
-/

namespace A269445.P13932295568838716397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n : ℚ) / 13⌋

end

end A269445.P13932295568838716397

namespace A269445

/-- `floor(a(n-1)+n/13)` -/
def P13932295568838716397.Spec : Prop :=
  ∀ n, P13932295568838716397.a n = A269445 n

end A269445

/-! ## A269445.P17768484841226322698

`∑[∑[char[lcm(13, n)]]]-(n+1)`
-/

namespace A269445.P17768484841226322698
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 13 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A269445.P17768484841226322698

namespace A269445

/-- `∑[∑[char[lcm(13, n)]]]-(n+1)` -/
def P17768484841226322698.Spec : Prop :=
  ∀ n, P17768484841226322698.a n = A269445 n

end A269445

/-! ## A269445.P10751670053108850630

`∑[∑[(gcd(13, n)-1)/12]]-(n+1)`
-/

namespace A269445.P10751670053108850630
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.gcd 13 n : ℤ) - 1 : ℚ) / 12

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℚ)

end

end A269445.P10751670053108850630

namespace A269445

/-- `∑[∑[(gcd(13, n)-1)/12]]-(n+1)` -/
def P10751670053108850630.Spec : Prop :=
  ∀ n, P10751670053108850630.a n = (A269445 n : ℚ)

end A269445

/-! ## A269445.P14776688978887865343

`∑[∑[char[A008595(n)]]]-(n+1)`
-/

namespace A269445.P14776688978887865343
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008595 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A269445.P14776688978887865343

namespace A269445

/-- `∑[∑[char[A008595(n)]]]-(n+1)` -/
def P14776688978887865343.Spec : Prop :=
  ∀ n, P14776688978887865343.a n = A269445 n

end A269445

/-!
# A269446: a(n) = n*(n^6 + n^3 + 1)*(n^6 - n^3 + 1)*(n^2 + n + 1)*(n^2 - n + 1)*(n + 1) + 1.

The programs for A269446, the canonical program `A269446.P368293158704612363` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269446 has offset 0).

The definition of A269446 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269446.P12644110793676311153

`∑{#}[18, n^#]`
-/

namespace A269446.P12644110793676311153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n ^ k

end

end A269446.P12644110793676311153

namespace A269446

/-- `∑{#}[18, n^#]` -/
def P12644110793676311153.Spec : Prop :=
  ∀ n, (P12644110793676311153.a n : ℤ) = A269446 n

end A269446

/-! ## A269446.P368293158704612363

`(n*(n²+1+n)*(n^3+n^6+1)+1)*n^9+(n²+1+n)*(n^3+n^6+1)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269446

/-- `(n*(n²+1+n)*(n^3+n^6+1)+1)*n^9+(n²+1+n)*(n^3+n^6+1)` -/
def P368293158704612363.Spec : Prop :=
  ∀ n, (P368293158704612363.a n : ℤ) = A269446 n

theorem P368293158704612363.correct : P368293158704612363.Spec := by
  intro n
  simp only [A269446]

end A269446

/-! ## A269446.P7713156494650717671

`or(1, (n²+1+n)*(n^3+n^6+1)*A196292(n))`
-/

namespace A269446.P7713156494650717671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (((n ^ 2 + 1 + n) * (n ^ 3 + n ^ 6 + 1) : ℤ) * A196292 n)

end

end A269446.P7713156494650717671

namespace A269446

/-- `or(1, (n²+1+n)*(n^3+n^6+1)*A196292(n))` -/
def P7713156494650717671.Spec : Prop :=
  ∀ n, P7713156494650717671.a n = A269446 n

end A269446

/-!
# A269447: The first of 23 consecutive positive integers the sum of the squares of which is a square.

The programs for A269447, the canonical program `A269447.P3310647807953030843` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269447 has offset 1).

The definition of A269447 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269447.P3310647807953030843

`ogf((7+10x+528x^2-10x^3-29x^4)/(1-x-48x^2+48x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269447

/-- `ogf((7+10x+528x^2-10x^3-29x^4)/(1-x-48x^2+48x^3+x^4-x^5))` -/
def P3310647807953030843.Spec : Prop :=
  ∀ n, P3310647807953030843.a n = A269447 (n + 1)

theorem P3310647807953030843.correct : P3310647807953030843.Spec := by
  intro n
  simp only [A269447, Nat.add_sub_cancel]

end A269447

/-!
# A269448: The first of 26 consecutive positive integers the sum of the squares of which is a square.

The programs for A269448, the canonical program `A269448.P2492299759748413954` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269448 has offset 1).

The definition of A269448 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269448.P2492299759748413954

`ogf((25+276x+153x^2+846x^3-36x^4-3x^5-11x^6)/(1-x-102x^3+102x^4+x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269448

/-- `ogf((25+276x+153x^2+846x^3-36x^4-3x^5-11x^6)/(1-x-102x^3+102x^4+x^6-x^7))` -/
def P2492299759748413954.Spec : Prop :=
  ∀ n, P2492299759748413954.a n = A269448 (n + 1)

theorem P2492299759748413954.correct : P2492299759748413954.Spec := by
  intro n
  simp only [A269448, Nat.add_sub_cancel]

end A269448

/-!
# A269449: The first of 33 consecutive positive integers the sum of the squares of which is a square.

The programs for A269449, the canonical program `A269449.P9291735656982660200` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269449 has offset 1).

The definition of A269449 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269449.P9291735656982660200

`ogf((7+20x+33x^2+121x^3+46x^4+385x^5+151x^6-20x^7-11x^8-11x^9-2x^10-11x^11-4x^12)/(1-x-46x^6+46x^7+x^12-x^13))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269449

/-- `ogf((7+20x+33x^2+121x^3+46x^4+385x^5+151x^6-20x^7-11x^8-11x^9-2x^10-11x^11-4x^12)/(1-x-46x^6+46x^7+x^12-x^13))` -/
def P9291735656982660200.Spec : Prop :=
  ∀ n, P9291735656982660200.a n = A269449 (n + 1)

theorem P9291735656982660200.correct : P9291735656982660200.Spec := by
  intro n
  simp only [A269449, Nat.add_sub_cancel]

end A269449

/-!
# A269450: a(n) = (n-1)*a(n-1) - a(n-2) + (n-2)*a(n-3) with a(0)=0, a(1)=a(2)=1.

The programs for A269450, the canonical program `A269450.P1575096954788912391` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269450 has offset 0).

The definition of A269450 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-1)*a(n-1)-a(n-2)+(n-2)*a(n-3)` (program `A269450.P1575096954788912391`, by `A269450.P1575096954788912391.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269450.P1575096954788912391

`(n-1)*a(n-1)-a(n-2)+(n-2)*a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269450

/-- `(n-1)*a(n-1)-a(n-2)+(n-2)*a(n-3)` -/
def P1575096954788912391.Spec : Prop :=
  ∀ n, P1575096954788912391.a n = A269450 n

theorem P1575096954788912391.correct : P1575096954788912391.Spec := by
  intro n
  simp only [A269450]

end A269450

/-!
# A269451: The first of 50 consecutive positive integers the sum of the squares of which is a square.

The programs for A269451, the canonical program `A269451.P14014161024766216208` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269451 has offset 1).

The definition of A269451 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269451.P14014161024766216208

`ogf((7+21x+16x^2+23x^3+20x^4+37x^5+2x^6-7x^7-4x^8-5x^9-4x^10-7x^11-x^12)/(1-x-6x^6+6x^7+x^12-x^13))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269451

/-- `ogf((7+21x+16x^2+23x^3+20x^4+37x^5+2x^6-7x^7-4x^8-5x^9-4x^10-7x^11-x^12)/(1-x-6x^6+6x^7+x^12-x^13))` -/
def P14014161024766216208.Spec : Prop :=
  ∀ n, P14014161024766216208.a n = A269451 (n + 1)

theorem P14014161024766216208.correct : P14014161024766216208.Spec := by
  intro n
  simp only [A269451, Nat.add_sub_cancel]

end A269451

/-! ## A269451.P10323447390540900890

`A245098(2*n+1)+A235088(n+2)`
-/

namespace A269451.P10323447390540900890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245098 (2 * n + 1) + A235088 (n + 2)

end

end A269451.P10323447390540900890

namespace A269451

/-- `A245098(2*n+1)+A235088(n+2)` -/
def P10323447390540900890.Spec : Prop :=
  ∀ n, P10323447390540900890.a n = A269451 (n + 1)

end A269451

/-!
# A269452: phi(A157352(n)), n >= 1, where phi is Euler's totient function A000010, and A157352 gives the products of two distinct safe primes.

The programs for A269452, there is no canonical definition to state claims against.
-/

/-! ## A269452.P7105315061826754538

`A000010(A157352(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A269452.P7105315061826754538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A157352 (n + 1)).toNat

end

end A269452.P7105315061826754538

/-! ## A269452.P14614624300531509159

`∏{p}[A157352(n+1), #-1]`
-/

namespace A269452.P14614624300531509159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157352 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((p : ℤ) - 1)

end

end A269452.P14614624300531509159

/-! ## A269452.P454977953220005491

`1+A086664(A157352(1+n))`
-/

namespace A269452.P454977953220005491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A086664 (A157352 (1 + n)).toNat

end

end A269452.P454977953220005491

/-! ## A269452.P658059264122281538

`A281626(A157352(2*n+1-n))`
-/

namespace A269452.P658059264122281538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281626 (A157352 (2 * n + 1 - n)).toNat

end

end A269452.P658059264122281538

/-! ## A269452.P9072779527783996420

`A382154(A269453(n+1))`
-/

namespace A269452.P9072779527783996420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382154 (A269453 (n + 1)).toNat

end

end A269452.P9072779527783996420

/-!
# A269453: The order of 2 mod m when m is the product of two distinct safe primes.

The programs for A269453, there is no canonical definition to state claims against.
-/

/-! ## A269453.P11876977946669680109

`A007733(A157352(1+n))`
-/

namespace A269453.P11876977946669680109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (A157352 (1 + n)).toNat

end

end A269453.P11876977946669680109

/-! ## A269453.P17814337969781913371

`A024222(A157352(n+1)+1)`
-/

namespace A269453.P17814337969781913371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024222 (A157352 (n + 1) + 1).toNat

end

end A269453.P17814337969781913371

/-! ## A269453.P15161403556723159583

`A054703(or(1, A157352(n+1)))`
-/

namespace A269453.P15161403556723159583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054703 (Int.lor 1 (A157352 (n + 1))).toNat

end

end A269453.P15161403556723159583

/-! ## A269453.P4047138497078443187

`A002326(floor(A157352(n+1)/2))`
-/

namespace A269453.P4047138497078443187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 ⌊(A157352 (n + 1) : ℚ) / 2⌋.toNat

end

end A269453.P4047138497078443187

/-! ## A269453.P16206818882421997384

`A054703(2*A157352(n+1))-1`
-/

namespace A269453.P16206818882421997384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054703 (2 * A157352 (n + 1)).toNat - 1

end

end A269453.P16206818882421997384

/-!
# A269454: Safe primes that are not congruent to -1 mod 8.

The programs for A269454, the canonical program `A269454.P4242820123996942999` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269454 has offset 1).

The definition of A269454 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1126 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269454.P222472625495986134

`∩[A005385(n+1), A079545(n+1)]`
-/

namespace A269454.P222472625495986134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079545 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P222472625495986134

namespace A269454

/-- `∩[A005385(n+1), A079545(n+1)]` -/
def P222472625495986134.Spec : Prop :=
  ∀ n, (P222472625495986134.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P17505428681289636057

`∩[A065966(n+1), A079545(n+1)]`
-/

namespace A269454.P17505428681289636057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079545 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P17505428681289636057

namespace A269454

/-- `∩[A065966(n+1), A079545(n+1)]` -/
def P17505428681289636057.Spec : Prop :=
  ∀ n, (P17505428681289636057.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P6773531922274252963

`∩[A079545(n+1), A266233(n+1)]`
-/

namespace A269454.P6773531922274252963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P6773531922274252963

namespace A269454

/-- `∩[A079545(n+1), A266233(n+1)]` -/
def P6773531922274252963.Spec : Prop :=
  ∀ n, (P6773531922274252963.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P1554312409017131464

`∩[A005385(n+1), A084865(n+1)]`
-/

namespace A269454.P1554312409017131464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084865 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P1554312409017131464

namespace A269454

/-- `∩[A005385(n+1), A084865(n+1)]` -/
def P1554312409017131464.Spec : Prop :=
  ∀ n, (P1554312409017131464.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P15963807352122019496

`∩[A065966(n+1), A084865(n+1)]`
-/

namespace A269454.P15963807352122019496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084865 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P15963807352122019496

namespace A269454

/-- `∩[A065966(n+1), A084865(n+1)]` -/
def P15963807352122019496.Spec : Prop :=
  ∀ n, (P15963807352122019496.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P9324576865333655554

`∩[A084865(n+1), A266233(n+1)]`
-/

namespace A269454.P9324576865333655554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P9324576865333655554

namespace A269454

/-- `∩[A084865(n+1), A266233(n+1)]` -/
def P9324576865333655554.Spec : Prop :=
  ∀ n, (P9324576865333655554.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P6228751254940911879

`∩[A084865(n+1), A391049(n+1)]`
-/

namespace A269454.P6228751254940911879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P6228751254940911879

namespace A269454

/-- `∩[A084865(n+1), A391049(n+1)]` -/
def P6228751254940911879.Spec : Prop :=
  ∀ n, (P6228751254940911879.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P4242820123996942999

`p?[A294091(n+1)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A269454

/-- `p?[A294091(n+1)]` -/
def P4242820123996942999.Spec : Prop :=
  ∀ n, P4242820123996942999.a n = A269454 (n + 1)

theorem P4242820123996942999.correct : P4242820123996942999.Spec := by
  intro n
  simp only [A269454, Nat.add_sub_cancel]

end A269454

/-! ## A269454.P9542996465914761884

`p?[2*A002313(n+1)+1]`
-/

namespace A269454.P9542996465914761884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002313 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A269454.P9542996465914761884

namespace A269454

/-- `p?[2*A002313(n+1)+1]` -/
def P9542996465914761884.Spec : Prop :=
  ∀ n, P9542996465914761884.a n = A269454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9542996465914761884.correct : P9542996465914761884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269454] [A269454.P9542996465914761884.f1, A269454.P9542996465914761884.a, A269454.P4242820123996942999.f1, A269454.P4242820123996942999.a] [A002313, A002313.P17357540179589081173.f1, A002313.P17357540179589081173.a, A294091, A294091.P16255864335808949045.a]

end A269454

/-! ## A269454.P10479502335002142137

`∩[A005385(n+1), A294091(n+1)]`
-/

namespace A269454.P10479502335002142137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P10479502335002142137

namespace A269454

/-- `∩[A005385(n+1), A294091(n+1)]` -/
def P10479502335002142137.Spec : Prop :=
  ∀ n, (P10479502335002142137.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P16708444332340944760

`∩[A048184(n+1), A294091(n+1)]`
-/

namespace A269454.P16708444332340944760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048184 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P16708444332340944760

namespace A269454

/-- `∩[A048184(n+1), A294091(n+1)]` -/
def P16708444332340944760.Spec : Prop :=
  ∀ n, (P16708444332340944760.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P10554458453046316476

`∩[A065966(n+1), A294091(n+1)]`
-/

namespace A269454.P10554458453046316476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P10554458453046316476

namespace A269454

/-- `∩[A065966(n+1), A294091(n+1)]` -/
def P10554458453046316476.Spec : Prop :=
  ∀ n, (P10554458453046316476.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P16305036077553274503

`∩[A074781(n+1), A294091(n+1)]`
-/

namespace A269454.P16305036077553274503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074781 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P16305036077553274503

namespace A269454

/-- `∩[A074781(n+1), A294091(n+1)]` -/
def P16305036077553274503.Spec : Prop :=
  ∀ n, (P16305036077553274503.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P17743235000822586226

`∩[A077500(n+1), A294091(n+1)]`
-/

namespace A269454.P17743235000822586226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077500 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P17743235000822586226

namespace A269454

/-- `∩[A077500(n+1), A294091(n+1)]` -/
def P17743235000822586226.Spec : Prop :=
  ∀ n, (P17743235000822586226.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P17374871560776289475

`∩[A079148(n+1), A294091(n+1)]`
-/

namespace A269454.P17374871560776289475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079148 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P17374871560776289475

namespace A269454

/-- `∩[A079148(n+1), A294091(n+1)]` -/
def P17374871560776289475.Spec : Prop :=
  ∀ n, (P17374871560776289475.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P10568857099508820434

`∩[A079149(n+1), A294091(n+1)]`
-/

namespace A269454.P10568857099508820434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079149 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P10568857099508820434

namespace A269454

/-- `∩[A079149(n+1), A294091(n+1)]` -/
def P10568857099508820434.Spec : Prop :=
  ∀ n, (P10568857099508820434.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P2103233163914440796

`∩[A079151(n+1), A294091(n+1)]`
-/

namespace A269454.P2103233163914440796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079151 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P2103233163914440796

namespace A269454

/-- `∩[A079151(n+1), A294091(n+1)]` -/
def P2103233163914440796.Spec : Prop :=
  ∀ n, (P2103233163914440796.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P7432657911841455622

`∩[A079545(n+1), A294091(n+1)]`
-/

namespace A269454.P7432657911841455622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P7432657911841455622

namespace A269454

/-- `∩[A079545(n+1), A294091(n+1)]` -/
def P7432657911841455622.Spec : Prop :=
  ∀ n, (P7432657911841455622.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P12679860663688775975

`∩[A084441(n+1), A294091(n+1)]`
-/

namespace A269454.P12679860663688775975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084441 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P12679860663688775975

namespace A269454

/-- `∩[A084441(n+1), A294091(n+1)]` -/
def P12679860663688775975.Spec : Prop :=
  ∀ n, (P12679860663688775975.a n : ℤ) = A269454 (n + 1)

end A269454

/-! ## A269454.P12868081870699833963

`∩[A084865(n+1), A294091(n+1)]`
-/

namespace A269454.P12868081870699833963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269454.P12868081870699833963

namespace A269454

/-- `∩[A084865(n+1), A294091(n+1)]` -/
def P12868081870699833963.Spec : Prop :=
  ∀ n, (P12868081870699833963.a n : ℤ) = A269454 (n + 1)

end A269454

/-!
# A269455: Number of Type I (singly-even) self-dual binary codes of length 2n.

The programs for A269455, there is no canonical definition to state claims against.
-/

/-! ## A269455.P6767759087421389056

`A374199(A000778(n))`
-/

namespace A269455.P6767759087421389056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374199 (A000778 n).toNat

end

end A269455.P6767759087421389056

/-!
# A269456: Triangular array T(n,k) read by rows: T(n,k) is the number of degree n monic polynomials in GF(2)[x] with exactly k factors in its unique factorization into irreducible polynomials.

The programs for A269456, there is no canonical definition to state claims against.
-/

/-! ## A269456.P17718274053363948615

`A296373(n+1)+T(n-1,k-1)` with `a(0)=2`
-/

namespace A269456.P17718274053363948615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A296373 (n + 1) + SequenceMachineLib.triUpLeft a n

end

end A269456.P17718274053363948615

/-! ## A269456.P11310575019528005624

`A005811(A122889(n)+A002384(n+1))`
-/

namespace A269456.P11310575019528005624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A122889 n + A002384 (n + 1)).toNat

end

end A269456.P11310575019528005624

/-!
# A269457: a(n) = 5*(n + 1)*(n + 4)/2.

The programs for A269457, the canonical program `A269457.P16808935252261852584` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269457 has offset 0).

The definition of A269457 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*(n+1)*(n+4)/2` (program `A269457.P14060902742867972092`, by `A269457.P14060902742867972092.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269457.P12377540388971307893

`ogf((10-5x)/(1-3x+3x^2-x^3))`
-/

namespace A269457.P12377540388971307893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -5] [1, -3, 3, -1] n

end

end A269457.P12377540388971307893

namespace A269457

/-- `ogf((10-5x)/(1-3x+3x^2-x^3))` -/
def P12377540388971307893.Spec : Prop :=
  ∀ n, P12377540388971307893.a n = A269457 n

/-- Found by the tactic `generating_function`. -/
theorem P12377540388971307893.correct : P12377540388971307893.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269457, Nat.add_sub_cancel, A269457.P12377540388971307893.a, A269457.P16808935252261852584.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269457

/-! ## A269457.P14060902742867972092

`5*(n+1)*(n+4)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A269457.P14060902742867972092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) * (n + 4) : ℚ) / 2

end

end A269457.P14060902742867972092

namespace A269457

/-- `5*(n+1)*(n+4)/2` -/
def P14060902742867972092.Spec : Prop :=
  ∀ n, P14060902742867972092.a n = (A269457 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14060902742867972092.correct : P14060902742867972092.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A269457, Nat.add_sub_cancel, A269457.P14060902742867972092.a, A269457.P16808935252261852584.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A269457, Nat.add_sub_cancel, A269457.P14060902742867972092.a, A269457.P16808935252261852584.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A269457

/-! ## A269457.P16808935252261852584

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=10, a(1)=25, a(2)=45`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269457

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P16808935252261852584.Spec : Prop :=
  ∀ n, P16808935252261852584.a n = A269457 n

theorem P16808935252261852584.correct : P16808935252261852584.Spec := by
  intro n
  simp only [A269457]

end A269457

/-! ## A269457.P17213245279092486869

`5*A000096(n+1)`
-/

namespace A269457.P17213245279092486869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000096 (n + 1)

end

end A269457.P17213245279092486869

namespace A269457

/-- `5*A000096(n+1)` -/
def P17213245279092486869.Spec : Prop :=
  ∀ n, P17213245279092486869.a n = A269457 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17213245279092486869.correct : P17213245279092486869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269457] [A269457.P17213245279092486869.a, A269457.P16808935252261852584.a] [A000096, A000096.P6925830517264718723.a]

end A269457

/-! ## A269457.P6602033366212493870

`A055998(2*n+2)+A055998(n+1)`
-/

namespace A269457.P6602033366212493870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055998 (2 * n + 2) + A055998 (n + 1)

end

end A269457.P6602033366212493870

namespace A269457

/-- `A055998(2*n+2)+A055998(n+1)` -/
def P6602033366212493870.Spec : Prop :=
  ∀ n, P6602033366212493870.a n = A269457 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6602033366212493870.correct : P6602033366212493870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269457] [A269457.P6602033366212493870.a, A269457.P16808935252261852584.a] [A055998, A055998.P11381458021141887221.a]

end A269457

/-! ## A269457.P4045400537393031203

`∑[5+a(n-1)]` with `a(0)=10`
-/

namespace A269457.P4045400537393031203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [10] fun n f1 =>
  5 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269457.P4045400537393031203

namespace A269457

/-- `∑[5+a(n-1)]` -/
def P4045400537393031203.Spec : Prop :=
  ∀ n, (P4045400537393031203.a n : ℤ) = A269457 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4045400537393031203.correct : P4045400537393031203.Spec := by
  sequence_tactic Tactics.keepers_merged [A269457] [A269457.P4045400537393031203.f1, A269457.P4045400537393031203.a, A269457.P16808935252261852584.a] []

end A269457

/-! ## A269457.P3673683324784380869

`floor(5/acot(∑[n+2]))`
-/

namespace A269457.P3673683324784380869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌋

end

end A269457.P3673683324784380869

namespace A269457

/-- `floor(5/acot(∑[n+2]))` -/
def P3673683324784380869.Spec : Prop :=
  ∀ n, P3673683324784380869.a n = A269457 n

end A269457

/-! ## A269457.P9333796075956929688

`∑[ogf((10-5x)/(1-2x+x^2))]`
-/

namespace A269457.P9333796075956929688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269457.P9333796075956929688

namespace A269457

/-- `∑[ogf((10-5x)/(1-2x+x^2))]` -/
def P9333796075956929688.Spec : Prop :=
  ∀ n, P9333796075956929688.a n = A269457 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9333796075956929688.correct : P9333796075956929688.Spec := by
  sequence_tactic Tactics.keepers_merged [A269457] [A269457.P9333796075956929688.f1, A269457.P9333796075956929688.a, A269457.P16808935252261852584.a] []

end A269457

/-! ## A269457.P17967514674659400655

`5*C(n+3, 2)-5`
-/

namespace A269457.P17967514674659400655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * Nat.choose (n + 3) 2 : ℤ) - 5

end

end A269457.P17967514674659400655

namespace A269457

/-- `5*C(n+3, 2)-5` -/
def P17967514674659400655.Spec : Prop :=
  ∀ n, P17967514674659400655.a n = A269457 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17967514674659400655.correct : P17967514674659400655.Spec := by
  sequence_tactic Tactics.keepers_merged [A269457] [A269457.P17967514674659400655.a, A269457.P16808935252261852584.a] []

end A269457

/-! ## A269457.P8264830600740276611

`lcm(5, 1-∑[n+2])+5`
-/

namespace A269457.P8264830600740276611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 5 (1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) + 5

end

end A269457.P8264830600740276611

namespace A269457

/-- `lcm(5, 1-∑[n+2])+5` -/
def P8264830600740276611.Spec : Prop :=
  ∀ n, (P8264830600740276611.a n : ℤ) = A269457 n

end A269457

/-! ## A269457.P5098900751391330278

`∑[lcm(2, 2*n+5)+n]`
-/

namespace A269457.P5098900751391330278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (2 * n + 5) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269457.P5098900751391330278

namespace A269457

/-- `∑[lcm(2, 2*n+5)+n]` -/
def P5098900751391330278.Spec : Prop :=
  ∀ n, (P5098900751391330278.a n : ℤ) = A269457 n

end A269457

/-! ## A269457.P296406418294612173

`a(n-1)+5*(n+2)` with `a(0)=10`
-/

namespace A269457.P296406418294612173
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [10] fun n a =>
  a (n - 1) + 5 * (n + 2)

end

end A269457.P296406418294612173

namespace A269457

/-- `a(n-1)+5*(n+2)` -/
def P296406418294612173.Spec : Prop :=
  ∀ n, (P296406418294612173.a n : ℤ) = A269457 n

/-- Found by the tactic `keepers_merged`. -/
theorem P296406418294612173.correct : P296406418294612173.Spec := by
  sequence_tactic Tactics.keepers_merged [A269457] [A269457.P296406418294612173.a, A269457.P16808935252261852584.a] []

end A269457

/-! ## A269457.P8862167882071790852

`5*∑[2*a(n-1)-n]` with `a(0)=2`
-/

namespace A269457.P8862167882071790852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  2 * f1 (n - 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269457.P8862167882071790852

namespace A269457

/-- `5*∑[2*a(n-1)-n]` -/
def P8862167882071790852.Spec : Prop :=
  ∀ n, P8862167882071790852.a n = A269457 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8862167882071790852.correct : P8862167882071790852.Spec := by
  sequence_tactic Tactics.keepers_merged [A269457] [A269457.P8862167882071790852.f1, A269457.P8862167882071790852.a, A269457.P16808935252261852584.a] []

end A269457

/-! ## A269457.P16196589508998390234

`∑[Δ[C(2*n+3, 2)]+n+3]`
-/

namespace A269457.P16196589508998390234
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 3) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + (n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269457.P16196589508998390234

namespace A269457

/-- `∑[Δ[C(2*n+3, 2)]+n+3]` -/
def P16196589508998390234.Spec : Prop :=
  ∀ n, P16196589508998390234.a n = A269457 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16196589508998390234.correct : P16196589508998390234.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269457] [A269457.P16196589508998390234.f2, A269457.P16196589508998390234.f1, A269457.P16196589508998390234.a, A269457.P16808935252261852584.a] []

end A269457

/-! ## A269457.P6938737186863959531

`∑[Δ[lcm(n+2, n+3+n)]+n+1]`
-/

namespace A269457.P6938737186863959531
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 2) (n + 3 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269457.P6938737186863959531

namespace A269457

/-- `∑[Δ[lcm(n+2, n+3+n)]+n+1]` -/
def P6938737186863959531.Spec : Prop :=
  ∀ n, P6938737186863959531.a n = A269457 n

end A269457

/-! ## A269457.P17080718990094672919

`A067728(n+1)+∑[n]`
-/

namespace A269457.P17080718990094672919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067728 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A269457.P17080718990094672919

namespace A269457

/-- `A067728(n+1)+∑[n]` -/
def P17080718990094672919.Spec : Prop :=
  ∀ n, P17080718990094672919.a n = A269457 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17080718990094672919.correct : P17080718990094672919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269457] [A269457.P17080718990094672919.f1, A269457.P17080718990094672919.a, A269457.P16808935252261852584.a] [A067728, A067728.P6158032751772494089.a]

end A269457

/-! ## A269457.P3072300778936196820

`5*A034856(n+1)+5`
-/

namespace A269457.P3072300778936196820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A034856 (n + 1) + 5

end

end A269457.P3072300778936196820

namespace A269457

/-- `5*A034856(n+1)+5` -/
def P3072300778936196820.Spec : Prop :=
  ∀ n, P3072300778936196820.a n = A269457 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3072300778936196820.correct : P3072300778936196820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269457] [A269457.P3072300778936196820.a, A269457.P16808935252261852584.a] [A034856, A034856.P1676305901281367657.a]

end A269457

/-! ## A269457.P11092658401073692653

`A017641(n)+A005475(n)`
-/

namespace A269457.P11092658401073692653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017641 n + A005475 n

end

end A269457.P11092658401073692653

namespace A269457

/-- `A017641(n)+A005475(n)` -/
def P11092658401073692653.Spec : Prop :=
  ∀ n, P11092658401073692653.a n = A269457 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11092658401073692653.correct : P11092658401073692653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269457] [A269457.P11092658401073692653.a, A269457.P16808935252261852584.a] [A005475, A005475.P15184904620928258333.a, A017641, A017641.P7179824184075428685.a]

end A269457

/-! ## A269457.P7900439137021913588

`A017377(n)+A005891(n)`
-/

namespace A269457.P7900439137021913588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 n + A005891 n

end

end A269457.P7900439137021913588

namespace A269457

/-- `A017377(n)+A005891(n)` -/
def P7900439137021913588.Spec : Prop :=
  ∀ n, P7900439137021913588.a n = A269457 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7900439137021913588.correct : P7900439137021913588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269457] [A269457.P7900439137021913588.a, A269457.P16808935252261852584.a] [A005891, A005891.P7384459603047225477.a, A017377, A017377.P8985772118360569930.a]

end A269457

/-! ## A269457.P37143350297481224

`A116668(n)+A017629(n)`
-/

namespace A269457.P37143350297481224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116668 n + A017629 n

end

end A269457.P37143350297481224

namespace A269457

/-- `A116668(n)+A017629(n)` -/
def P37143350297481224.Spec : Prop :=
  ∀ n, P37143350297481224.a n = A269457 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P37143350297481224.correct : P37143350297481224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269457] [A269457.P37143350297481224.a, A269457.P16808935252261852584.a] [A017629, A017629.P13557474233053533782.a, A116668, A116668.P6661105361758965347.a]

end A269457

/-!
# A269458: Primes p such that the numbers of negabinary evil primes and negabinary odious primes not exceeding p are equal (see comment).

The programs for A269458, there is no canonical definition to state claims against.
-/

/-! ## A269458.P1097938780840517068

`p?[∪[A340603(3*n+2), ∑[n]]]`
-/

namespace A269458.P1097938780840517068
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340603 (3 * n + 2)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A269458.P1097938780840517068

/-! ## A269458.P10332992269270892458

`∩[A038900(n+1), A376601(n+1)]`
-/

namespace A269458.P10332992269270892458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038900 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269458.P10332992269270892458

/-!
# A269460: Number of length-n 0..n arrays with no repeated value equal to the previous repeated value.

The programs for A269460, there is no canonical definition to state claims against.
-/

/-! ## A269460.P15110031580476188665

`A269467(∑[4*n]+1)`
-/

namespace A269460.P15110031580476188665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269460.P15110031580476188665

/-! ## A269460.P4419627619852725814

`record[A003982(n)*A269467(n+1)]`
-/

namespace A269460.P4419627619852725814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A269467 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269460.P4419627619852725814

/-!
# A269461: Number of length-n 0..2 arrays with no repeated value equal to the previous repeated value.

The programs for A269461, the canonical program `A269461.P16063441463586305270` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269461 has offset 1).

The definition of A269461 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 243 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269461.P15476812274502698650

`ogf((3-9x^2)/(1-3x-2x^2+8x^3))`
-/

namespace A269461.P15476812274502698650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, -9] [1, -3, -2, 8] n

end

end A269461.P15476812274502698650

namespace A269461

/-- `ogf((3-9x^2)/(1-3x-2x^2+8x^3))` -/
def P15476812274502698650.Spec : Prop :=
  ∀ n, P15476812274502698650.a n = A269461 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15476812274502698650.correct : P15476812274502698650.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269461, Nat.add_sub_cancel, A269461.P15476812274502698650.a, A269461.P16063441463586305270.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269461

/-! ## A269461.P16063441463586305270

`3*a(n-1)+2*a(n-2)-8*a(n-3)` with `a(0)=3, a(1)=9, a(2)=24`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269461

/-- `3*a(n-1)+2*a(n-2)-8*a(n-3)` -/
def P16063441463586305270.Spec : Prop :=
  ∀ n, P16063441463586305270.a n = A269461 (n + 1)

theorem P16063441463586305270.correct : P16063441463586305270.Spec := by
  intro n
  simp only [A269461, Nat.add_sub_cancel]

end A269461

/-! ## A269461.P17845757254091169743

`A269467(∑[n+2])`
-/

namespace A269461.P17845757254091169743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269461.P17845757254091169743

namespace A269461

/-- `A269467(∑[n+2])` -/
def P17845757254091169743.Spec : Prop :=
  ∀ n, P17845757254091169743.a n = A269461 (n + 1)

end A269461

/-! ## A269461.P9038534397728169696

`A269678(∑[n+2])`
-/

namespace A269461.P9038534397728169696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269461.P9038534397728169696

namespace A269461

/-- `A269678(∑[n+2])` -/
def P9038534397728169696.Spec : Prop :=
  ∀ n, P9038534397728169696.a n = A269461 (n + 1)

end A269461

/-! ## A269461.P1436249492920115018

`record[A269678(A000096(A324347(n)))]`
-/

namespace A269461.P1436249492920115018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A000096 (A324347 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269461.P1436249492920115018

namespace A269461

/-- `record[A269678(A000096(A324347(n)))]` -/
def P1436249492920115018.Spec : Prop :=
  ∀ n, P1436249492920115018.a n = A269461 (n + 1)

end A269461

/-! ## A269461.P6477557589633007241

`record[A269467(A000096(A101279(n+1)))]`
-/

namespace A269461.P6477557589633007241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (A000096 (A101279 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269461.P6477557589633007241

namespace A269461

/-- `record[A269467(A000096(A101279(n+1)))]` -/
def P6477557589633007241.Spec : Prop :=
  ∀ n, P6477557589633007241.a n = A269461 (n + 1)

end A269461

/-! ## A269461.P14884516482901088574

`record[A269678(A000096(A120385(n+1)))]`
-/

namespace A269461.P14884516482901088574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A000096 (A120385 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269461.P14884516482901088574

namespace A269461

/-- `record[A269678(A000096(A120385(n+1)))]` -/
def P14884516482901088574.Spec : Prop :=
  ∀ n, P14884516482901088574.a n = A269461 (n + 1)

end A269461

/-! ## A269461.P6169096252433985059

`record[A269678(A000096(A263110(n+1)))]`
-/

namespace A269461.P6169096252433985059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A000096 (A263110 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269461.P6169096252433985059

namespace A269461

/-- `record[A269678(A000096(A263110(n+1)))]` -/
def P6169096252433985059.Spec : Prop :=
  ∀ n, P6169096252433985059.a n = A269461 (n + 1)

end A269461

/-!
# A269462: Number of length-n 0..3 arrays with no repeated value equal to the previous repeated value.

The programs for A269462, the canonical program `A269462.P6131428759149184364` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269462 has offset 1).

The definition of A269462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 177 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269462.P10721044874799043163

`ogf((4-4x-20x^2)/(1-5x+18x^3))`
-/

namespace A269462.P10721044874799043163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -4, -20] [1, -5, 0, 18] n

end

end A269462.P10721044874799043163

namespace A269462

/-- `ogf((4-4x-20x^2)/(1-5x+18x^3))` -/
def P10721044874799043163.Spec : Prop :=
  ∀ n, P10721044874799043163.a n = A269462 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10721044874799043163.correct : P10721044874799043163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269462, Nat.add_sub_cancel, A269462.P10721044874799043163.a, A269462.P6131428759149184364.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269462

/-! ## A269462.P6131428759149184364

`5*a(n-1)-18*a(n-3)` with `a(0)=4, a(1)=16, a(2)=60`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269462

/-- `5*a(n-1)-18*a(n-3)` -/
def P6131428759149184364.Spec : Prop :=
  ∀ n, P6131428759149184364.a n = A269462 (n + 1)

theorem P6131428759149184364.correct : P6131428759149184364.Spec := by
  intro n
  simp only [A269462, Nat.add_sub_cancel]

end A269462

/-! ## A269462.P15220147989333542433

`A269467(∑[n+3]+1)`
-/

namespace A269462.P15220147989333542433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269462.P15220147989333542433

namespace A269462

/-- `A269467(∑[n+3]+1)` -/
def P15220147989333542433.Spec : Prop :=
  ∀ n, P15220147989333542433.a n = A269462 (n + 1)

end A269462

/-!
# A269463: Number of length-n 0..4 arrays with no repeated value equal to the previous repeated value.

The programs for A269463, the canonical program `A269463.P4821972210605650741` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269463 has offset 1).

The definition of A269463 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 148 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269463.P7035056032054107581

`ogf((5-10x-35x^2)/(1-7x+4x^2+32x^3))`
-/

namespace A269463.P7035056032054107581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -10, -35] [1, -7, 4, 32] n

end

end A269463.P7035056032054107581

namespace A269463

/-- `ogf((5-10x-35x^2)/(1-7x+4x^2+32x^3))` -/
def P7035056032054107581.Spec : Prop :=
  ∀ n, P7035056032054107581.a n = A269463 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7035056032054107581.correct : P7035056032054107581.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269463, Nat.add_sub_cancel, A269463.P7035056032054107581.a, A269463.P4821972210605650741.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269463

/-! ## A269463.P4821972210605650741

`7*a(n-1)-4*a(n-2)-32*a(n-3)` with `a(0)=5, a(1)=25, a(2)=120`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269463

/-- `7*a(n-1)-4*a(n-2)-32*a(n-3)` -/
def P4821972210605650741.Spec : Prop :=
  ∀ n, P4821972210605650741.a n = A269463 (n + 1)

theorem P4821972210605650741.correct : P4821972210605650741.Spec := by
  intro n
  simp only [A269463, Nat.add_sub_cancel]

end A269463

/-! ## A269463.P13760450621003094960

`A269467(A027379(n+2))`
-/

namespace A269463.P13760450621003094960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (A027379 (n + 2)).toNat

end

end A269463.P13760450621003094960

namespace A269463

/-- `A269467(A027379(n+2))` -/
def P13760450621003094960.Spec : Prop :=
  ∀ n, P13760450621003094960.a n = A269463 (n + 1)

end A269463

/-!
# A269464: Number of length-n 0..5 arrays with no repeated value equal to the previous repeated value.

The programs for A269464, the canonical program `A269464.P13392978762067275364` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269464 has offset 1).

The definition of A269464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 131 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269464.P6034267246777279126

`ogf((6-18x-54x^2)/(1-9x+10x^2+50x^3))`
-/

namespace A269464.P6034267246777279126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -18, -54] [1, -9, 10, 50] n

end

end A269464.P6034267246777279126

namespace A269464

/-- `ogf((6-18x-54x^2)/(1-9x+10x^2+50x^3))` -/
def P6034267246777279126.Spec : Prop :=
  ∀ n, P6034267246777279126.a n = A269464 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6034267246777279126.correct : P6034267246777279126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269464, Nat.add_sub_cancel, A269464.P6034267246777279126.a, A269464.P13392978762067275364.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269464

/-! ## A269464.P13392978762067275364

`9*a(n-1)-10*a(n-2)-50*a(n-3)` with `a(0)=6, a(1)=36, a(2)=210`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269464

/-- `9*a(n-1)-10*a(n-2)-50*a(n-3)` -/
def P13392978762067275364.Spec : Prop :=
  ∀ n, P13392978762067275364.a n = A269464 (n + 1)

theorem P13392978762067275364.correct : P13392978762067275364.Spec := by
  intro n
  simp only [A269464, Nat.add_sub_cancel]

end A269464

/-! ## A269464.P4419318327970386665

`A269467(A046691(n+3))`
-/

namespace A269464.P4419318327970386665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (A046691 (n + 3)).toNat

end

end A269464.P4419318327970386665

namespace A269464

/-- `A269467(A046691(n+3))` -/
def P4419318327970386665.Spec : Prop :=
  ∀ n, P4419318327970386665.a n = A269464 (n + 1)

end A269464

/-! ## A269464.P14527966090351944948

`record[A010054(n+10)*A269467(n+6)]`
-/

namespace A269464.P14527966090351944948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 10) * A269467 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269464.P14527966090351944948

namespace A269464

/-- `record[A010054(n+10)*A269467(n+6)]` -/
def P14527966090351944948.Spec : Prop :=
  ∀ n, P14527966090351944948.a n = A269464 (n + 1)

end A269464

/-!
# A269465: Number of length-n 0..6 arrays with no repeated value equal to the previous repeated value.

The programs for A269465, the canonical program `A269465.P4840219042355613150` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269465 has offset 1).

The definition of A269465 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269465.P12160710283488366995

`ogf((7-28x-77x^2)/(1-11x+18x^2+72x^3))`
-/

namespace A269465.P12160710283488366995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -28, -77] [1, -11, 18, 72] n

end

end A269465.P12160710283488366995

namespace A269465

/-- `ogf((7-28x-77x^2)/(1-11x+18x^2+72x^3))` -/
def P12160710283488366995.Spec : Prop :=
  ∀ n, P12160710283488366995.a n = A269465 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12160710283488366995.correct : P12160710283488366995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269465, Nat.add_sub_cancel, A269465.P12160710283488366995.a, A269465.P4840219042355613150.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269465

/-! ## A269465.P4840219042355613150

`11*a(n-1)-18*a(n-2)-72*a(n-3)` with `a(0)=7, a(1)=49, a(2)=336`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269465

/-- `11*a(n-1)-18*a(n-2)-72*a(n-3)` -/
def P4840219042355613150.Spec : Prop :=
  ∀ n, P4840219042355613150.a n = A269465 (n + 1)

theorem P4840219042355613150.correct : P4840219042355613150.Spec := by
  intro n
  simp only [A269465, Nat.add_sub_cancel]

end A269465

/-! ## A269465.P6039887437614158693

`A269467(A052905(n+3))`
-/

namespace A269465.P6039887437614158693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (A052905 (n + 3)).toNat

end

end A269465.P6039887437614158693

namespace A269465

/-- `A269467(A052905(n+3))` -/
def P6039887437614158693.Spec : Prop :=
  ∀ n, P6039887437614158693.a n = A269465 (n + 1)

end A269465

/-!
# A269466: Number of length-n 0..7 arrays with no repeated value equal to the previous repeated value.

The programs for A269466, the canonical program `A269466.P7930905477516427024` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269466 has offset 1).

The definition of A269466 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269466.P5802532614833511034

`ogf((8-40x-104x^2)/(1-13x+28x^2+98x^3))`
-/

namespace A269466.P5802532614833511034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -40, -104] [1, -13, 28, 98] n

end

end A269466.P5802532614833511034

namespace A269466

/-- `ogf((8-40x-104x^2)/(1-13x+28x^2+98x^3))` -/
def P5802532614833511034.Spec : Prop :=
  ∀ n, P5802532614833511034.a n = A269466 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5802532614833511034.correct : P5802532614833511034.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269466, Nat.add_sub_cancel, A269466.P5802532614833511034.a, A269466.P7930905477516427024.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269466

/-! ## A269466.P7930905477516427024

`13*a(n-1)-28*a(n-2)-98*a(n-3)` with `a(0)=8, a(1)=64, a(2)=504`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269466

/-- `13*a(n-1)-28*a(n-2)-98*a(n-3)` -/
def P7930905477516427024.Spec : Prop :=
  ∀ n, P7930905477516427024.a n = A269466 (n + 1)

theorem P7930905477516427024.correct : P7930905477516427024.Spec := by
  intro n
  simp only [A269466, Nat.add_sub_cancel]

end A269466

/-! ## A269466.P17394446650191171181

`A269467(A055999(n+4))`
-/

namespace A269466.P17394446650191171181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (A055999 (n + 4)).toNat

end

end A269466.P17394446650191171181

namespace A269466

/-- `A269467(A055999(n+4))` -/
def P17394446650191171181.Spec : Prop :=
  ∀ n, P17394446650191171181.a n = A269466 (n + 1)

end A269466

/-!
# A269467: T(n,k)=Number of length-n 0..k arrays with no repeated value equal to the previous repeated value.

The programs for A269467, there is no canonical definition to state claims against.
-/

/-! ## A269467.P17719326683161685272

`or(A105514(A320606(n+1)), A269678(n+1))`
-/

namespace A269467.P17719326683161685272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A105514 (A320606 (n + 1)).toNat) (A269678 (n + 1))

end

end A269467.P17719326683161685272

/-! ## A269467.P12634627894945107999

`A285007(A326322(n))+A269678(n+1)`
-/

namespace A269467.P12634627894945107999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285007 (A326322 n).toNat + A269678 (n + 1)

end

end A269467.P12634627894945107999

/-!
# A269468: Number of length-4 0..n arrays with no repeated value equal to the previous repeated value.

The programs for A269468, the canonical program `A269468.P7251497043589045924` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269468 has offset 1).

The definition of A269468 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269468.P7251497043589045924

`ogf((10+16x-2x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269468

/-- `ogf((10+16x-2x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P7251497043589045924.Spec : Prop :=
  ∀ n, P7251497043589045924.a n = A269468 (n + 1)

theorem P7251497043589045924.correct : P7251497043589045924.Spec := by
  intro n
  simp only [A269468, Nat.add_sub_cancel]

end A269468

/-! ## A269468.P11978087465257257334

`(n+1)^4+4*(n+1)^3+4*(n+1)²+n+1`
-/

namespace A269468.P11978087465257257334
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 4 + 4 * (n + 1) ^ 3 + 4 * (n + 1) ^ 2 + (n + 1)

end

end A269468.P11978087465257257334

namespace A269468

/-- `(n+1)^4+4*(n+1)^3+4*(n+1)²+n+1` -/
def P11978087465257257334.Spec : Prop :=
  ∀ n, (P11978087465257257334.a n : ℤ) = A269468 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11978087465257257334.correct : P11978087465257257334.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269468, Nat.add_sub_cancel, A269468.P11978087465257257334.a, A269468.P7251497043589045924.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269468

/-! ## A269468.P2365234211562342790

`((n+2)²-1)²-xor(n, -1)`
-/

namespace A269468.P2365234211562342790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2 : ℤ) - 1) ^ 2 - Int.xor (n : ℤ) (-1)

end

end A269468.P2365234211562342790

namespace A269468

/-- `((n+2)²-1)²-xor(n, -1)` -/
def P2365234211562342790.Spec : Prop :=
  ∀ n, P2365234211562342790.a n = A269468 (n + 1)

end A269468

/-! ## A269468.P16010838481568702111

`record[(1-(2-n)²)²]+n+1`
-/

namespace A269468.P16010838481568702111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (2 - (n : ℤ)) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n + 1 : ℤ)

end

end A269468.P16010838481568702111

namespace A269468

/-- `record[(1-(2-n)²)²]+n+1` -/
def P16010838481568702111.Spec : Prop :=
  ∀ n, P16010838481568702111.a n = A269468 (n + 1)

end A269468

/-! ## A269468.P8824947610200493858

`lcm(2, (1-(n+2)²)²+n+1)`
-/

namespace A269468.P8824947610200493858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((1 - ((n + 2) ^ 2 : ℤ)) ^ 2 + (n + 1 : ℤ))

end

end A269468.P8824947610200493858

namespace A269468

/-- `lcm(2, (1-(n+2)²)²+n+1)` -/
def P8824947610200493858.Spec : Prop :=
  ∀ n, (P8824947610200493858.a n : ℤ) = A269468 (n + 1)

end A269468

/-! ## A269468.P10676062090324630593

`(n+2)²²-C(2*(n+2), 2)`
-/

namespace A269468.P10676062090324630593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2) ^ 2 : ℤ) - (Nat.choose (2 * (n + 2)) 2 : ℤ)

end

end A269468.P10676062090324630593

namespace A269468

/-- `(n+2)²²-C(2*(n+2), 2)` -/
def P10676062090324630593.Spec : Prop :=
  ∀ n, P10676062090324630593.a n = A269468 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10676062090324630593.correct : P10676062090324630593.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269468, Nat.add_sub_cancel, A269468.P10676062090324630593.a, A269468.P7251497043589045924.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A269468

/-! ## A269468.P18301171799124482924

`∑[a(n-1)+2]²+n+1` with `a(0)=3`
-/

namespace A269468.P18301171799124482924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + (n + 1)

end

end A269468.P18301171799124482924

namespace A269468

/-- `∑[a(n-1)+2]²+n+1` -/
def P18301171799124482924.Spec : Prop :=
  ∀ n, (P18301171799124482924.a n : ℤ) = A269468 (n + 1)

end A269468

/-! ## A269468.P12244262034471889412

`∑[(n+1)*∑[a(n-1)+8]]` with `a(0)=10`
-/

namespace A269468.P12244262034471889412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [10] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269468.P12244262034471889412

namespace A269468

/-- `∑[(n+1)*∑[a(n-1)+8]]` -/
def P12244262034471889412.Spec : Prop :=
  ∀ n, (P12244262034471889412.a n : ℤ) = A269468 (n + 1)

end A269468

/-! ## A269468.P15684178958898827824

`C(n+1, n)+(1-(n+2)²)²`
-/

namespace A269468.P15684178958898827824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) n : ℤ) + (1 - ((n + 2) ^ 2 : ℤ)) ^ 2

end

end A269468.P15684178958898827824

namespace A269468

/-- `C(n+1, n)+(1-(n+2)²)²` -/
def P15684178958898827824.Spec : Prop :=
  ∀ n, P15684178958898827824.a n = A269468 (n + 1)

end A269468

/-! ## A269468.P2655208588594221101

`or(2, ((n+1)*(n+3))²)+n-1`
-/

namespace A269468.P2655208588594221101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 (((n + 1) * (n + 3)) ^ 2) : ℤ) + ((n : ℤ) - 1)

end

end A269468.P2655208588594221101

namespace A269468

/-- `or(2, ((n+1)*(n+3))²)+n-1` -/
def P2655208588594221101.Spec : Prop :=
  ∀ n, P2655208588594221101.a n = A269468 (n + 1)

end A269468

/-! ## A269468.P1551946372074596251

`((n+3)*C(n+1, n))²+n+1`
-/

namespace A269468.P1551946372074596251
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 3) * Nat.choose (n + 1) n) ^ 2 + (n + 1)

end

end A269468.P1551946372074596251

namespace A269468

/-- `((n+3)*C(n+1, n))²+n+1` -/
def P1551946372074596251.Spec : Prop :=
  ∀ n, (P1551946372074596251.a n : ℤ) = A269468 (n + 1)

end A269468

/-! ## A269468.P7961108478390759917

`(n+2)*(6*C(n+3, 3)-(n+1))`
-/

namespace A269468.P7961108478390759917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * ((6 * Nat.choose (n + 3) 3 : ℤ) - (n + 1 : ℤ))

end

end A269468.P7961108478390759917

namespace A269468

/-- `(n+2)*(6*C(n+3, 3)-(n+1))` -/
def P7961108478390759917.Spec : Prop :=
  ∀ n, P7961108478390759917.a n = A269468 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7961108478390759917.correct : P7961108478390759917.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269468, Nat.add_sub_cancel, A269468.P7961108478390759917.a, A269468.P7251497043589045924.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A269468

/-! ## A269468.P6846068375392688889

`2*lcm((n+2)²+n+1, ∑[n+1])`
-/

namespace A269468.P6846068375392688889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.lcm ((n + 2) ^ 2 + (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269468.P6846068375392688889

namespace A269468

/-- `2*lcm((n+2)²+n+1, ∑[n+1])` -/
def P6846068375392688889.Spec : Prop :=
  ∀ n, (P6846068375392688889.a n : ℤ) = A269468 (n + 1)

end A269468

/-! ## A269468.P8287001615967667282

`(∑[n+2]+C(n+2, 2))²+n+1`
-/

namespace A269468.P8287001615967667282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 2) 2) ^ 2 + (n + 1)

end

end A269468.P8287001615967667282

namespace A269468

/-- `(∑[n+2]+C(n+2, 2))²+n+1` -/
def P8287001615967667282.Spec : Prop :=
  ∀ n, (P8287001615967667282.a n : ℤ) = A269468 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8287001615967667282.correct : P8287001615967667282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269468, Nat.add_sub_cancel, A269468.P8287001615967667282.f1, A269468.P8287001615967667282.a, A269468.P7251497043589045924.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A269468

/-! ## A269468.P131497730853262917

`(n+2)*Δ[C(n+1, 2)*∑[n+2]]`
-/

namespace A269468.P131497730853262917
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A269468.P131497730853262917

namespace A269468

/-- `(n+2)*Δ[C(n+1, 2)*∑[n+2]]` -/
def P131497730853262917.Spec : Prop :=
  ∀ n, P131497730853262917.a n = A269468 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P131497730853262917.correct : P131497730853262917.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269468, Nat.add_sub_cancel, A269468.P131497730853262917.f2, A269468.P131497730853262917.f1, A269468.P131497730853262917.a, A269468.P7251497043589045924.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A269468

/-! ## A269468.P4309289046001114129

`((n+2)²-gcd(n, n+1))²+n+1`
-/

namespace A269468.P4309289046001114129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2 : ℤ) - (Nat.gcd n (n + 1) : ℤ)) ^ 2 + (n + 1 : ℤ)

end

end A269468.P4309289046001114129

namespace A269468

/-- `((n+2)²-gcd(n, n+1))²+n+1` -/
def P4309289046001114129.Spec : Prop :=
  ∀ n, P4309289046001114129.a n = A269468 (n + 1)

end A269468

/-! ## A269468.P9123407729023776947

`lcm(n+1, ∑[n+3+n]²)+n+1`
-/

namespace A269468.P9123407729023776947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2) + (n + 1)

end

end A269468.P9123407729023776947

namespace A269468

/-- `lcm(n+1, ∑[n+3+n]²)+n+1` -/
def P9123407729023776947.Spec : Prop :=
  ∀ n, (P9123407729023776947.a n : ℤ) = A269468 (n + 1)

end A269468

/-! ## A269468.P17980763113533717981

`((n+3)*(n+1)%(n+3))²+n+1`
-/

namespace A269468.P17980763113533717981
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 3) * ((n + 1) % (n + 3))) ^ 2 + (n + 1)

end

end A269468.P17980763113533717981

namespace A269468

/-- `((n+3)*(n+1)%(n+3))²+n+1` -/
def P17980763113533717981.Spec : Prop :=
  ∀ n, (P17980763113533717981.a n : ℤ) = A269468 (n + 1)

end A269468

/-! ## A269468.P16726589728208221168

`lcm(n+3, (n+1)*(n+3))²+n+1`
-/

namespace A269468.P16726589728208221168
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 3) ((n + 1) * (n + 3)) ^ 2 + (n + 1)

end

end A269468.P16726589728208221168

namespace A269468

/-- `lcm(n+3, (n+1)*(n+3))²+n+1` -/
def P16726589728208221168.Spec : Prop :=
  ∀ n, (P16726589728208221168.a n : ℤ) = A269468 (n + 1)

end A269468

/-! ## A269468.P9619308568371114089

`(and(1, 2*n+1)-(n+2)²)²+n+1`
-/

namespace A269468.P9619308568371114089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 1 (2 * n + 1) : ℤ) - ((n + 2) ^ 2 : ℤ)) ^ 2 + (n + 1 : ℤ)

end

end A269468.P9619308568371114089

namespace A269468

/-- `(and(1, 2*n+1)-(n+2)²)²+n+1` -/
def P9619308568371114089.Spec : Prop :=
  ∀ n, P9619308568371114089.a n = A269468 (n + 1)

end A269468

/-!
# A269469: Number of length-5 0..n arrays with no repeated value equal to the previous repeated value.

The programs for A269469, the canonical program `A269469.P10296328658166562653` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269469 has offset 1).

The definition of A269469 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269469.P10296328658166562653

`ogf((14+90x+18x^2-2x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269469

/-- `ogf((14+90x+18x^2-2x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P10296328658166562653.Spec : Prop :=
  ∀ n, P10296328658166562653.a n = A269469 (n + 1)

theorem P10296328658166562653.correct : P10296328658166562653.Spec := by
  intro n
  simp only [A269469, Nat.add_sub_cancel]

end A269469

/-! ## A269469.P14529445361998482020

`(n+1)^5+5*(n+1)^4+7*(n+1)^3+2*(n+1)²-(n+1)`
-/

namespace A269469.P14529445361998482020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 5 + 5 * (n + 1) ^ 4 + 7 * (n + 1) ^ 3 + 2 * (n + 1) ^ 2 : ℤ) - (n + 1 : ℤ)

end

end A269469.P14529445361998482020

namespace A269469

/-- `(n+1)^5+5*(n+1)^4+7*(n+1)^3+2*(n+1)²-(n+1)` -/
def P14529445361998482020.Spec : Prop :=
  ∀ n, P14529445361998482020.a n = A269469 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14529445361998482020.correct : P14529445361998482020.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269469, Nat.add_sub_cancel, A269469.P14529445361998482020.a, A269469.P10296328658166562653.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269469

/-! ## A269469.P10769824340048553760

`lcm(n+1, 3-A061222(n%(n+1)))`
-/

namespace A269469.P10769824340048553760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (3 - A061222 (n % (n + 1)))

end

end A269469.P10769824340048553760

namespace A269469

/-- `lcm(n+1, 3-A061222(n%(n+1)))` -/
def P10769824340048553760.Spec : Prop :=
  ∀ n, (P10769824340048553760.a n : ℤ) = A269469 (n + 1)

end A269469

/-! ## A269469.P3690844108008979345

`lcm(3-A061222(n), A000027(n+1))`
-/

namespace A269469.P3690844108008979345
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (3 - A061222 n) (A000027 (n + 1))

end

end A269469.P3690844108008979345

namespace A269469

/-- `lcm(3-A061222(n), A000027(n+1))` -/
def P3690844108008979345.Spec : Prop :=
  ∀ n, (P3690844108008979345.a n : ℤ) = A269469 (n + 1)

end A269469

/-! ## A269469.P14906723659204068089

`A214945(n+2)/(n+3)`
-/

namespace A269469.P14906723659204068089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A214945 (n + 2) : ℚ) / (n + 3 : ℚ)

end

end A269469.P14906723659204068089

namespace A269469

/-- `A214945(n+2)/(n+3)` -/
def P14906723659204068089.Spec : Prop :=
  ∀ n, P14906723659204068089.a n = (A269469 (n + 1) : ℚ)

end A269469

/-! ## A269469.P13059818012021472962

`lcm(A061222(n)-3, Δ[A001057(n)])`
-/

namespace A269469.P13059818012021472962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A061222 n - 3) (f1 (n + 1) - f1 n)

end

end A269469.P13059818012021472962

namespace A269469

/-- `lcm(A061222(n)-3, Δ[A001057(n)])` -/
def P13059818012021472962.Spec : Prop :=
  ∀ n, (P13059818012021472962.a n : ℤ) = A269469 (n + 1)

end A269469

/-! ## A269469.P9592222868204836501

`Δ[(A064043(n+1)-4)*A000292(n)]`
-/

namespace A269469.P9592222868204836501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A064043 (n + 1) - 4) * A000292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269469.P9592222868204836501

namespace A269469

/-- `Δ[(A064043(n+1)-4)*A000292(n)]` -/
def P9592222868204836501.Spec : Prop :=
  ∀ n, P9592222868204836501.a n = A269469 (n + 1)

end A269469

/-!
# A269470: Number of length-6 0..n arrays with no repeated value equal to the previous repeated value.

The programs for A269470, the canonical program `A269470.P5319185768845178275` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269470 has offset 1).

The definition of A269470 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269470.P17734985914750788879

`ogf((22+308x+408x^2-28x^3+10x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A269470.P17734985914750788879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [22, 308, 408, -28, 10] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A269470.P17734985914750788879

namespace A269470

/-- `ogf((22+308x+408x^2-28x^3+10x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P17734985914750788879.Spec : Prop :=
  ∀ n, P17734985914750788879.a n = A269470 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17734985914750788879.correct : P17734985914750788879.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269470, Nat.add_sub_cancel, A269470.P17734985914750788879.a, A269470.P5319185768845178275.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269470

/-! ## A269470.P5319185768845178275

`(n+1)^6+6*(n+1)^5+11*(n+1)^4+4*(n+1)^3-(n+1)²+n+1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269470

/-- `(n+1)^6+6*(n+1)^5+11*(n+1)^4+4*(n+1)^3-(n+1)²+n+1` -/
def P5319185768845178275.Spec : Prop :=
  ∀ n, P5319185768845178275.a n = A269470 (n + 1)

theorem P5319185768845178275.correct : P5319185768845178275.Spec := by
  intro n
  simp only [A269470, Nat.add_sub_cancel]

end A269470

/-! ## A269470.P13477532424858558564

`A269467(A167499(n+4)+1)`
-/

namespace A269470.P13477532424858558564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (A167499 (n + 4) + 1).toNat

end

end A269470.P13477532424858558564

namespace A269470

/-- `A269467(A167499(n+4)+1)` -/
def P13477532424858558564.Spec : Prop :=
  ∀ n, P13477532424858558564.a n = A269470 (n + 1)

end A269470

/-!
# A269471: Number of length-7 0..n arrays with no repeated value equal to the previous repeated value.

The programs for A269471, the canonical program `A269471.P5088706519964600705` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269471 has offset 1).

The definition of A269471 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269471.P5088706519964600705

`(n+1)^7+7*(n+1)^6+16*(n+1)^5+8*(n+1)^4-(n+1)^3-(n+1)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269471

/-- `(n+1)^7+7*(n+1)^6+16*(n+1)^5+8*(n+1)^4-(n+1)^3-(n+1)` -/
def P5088706519964600705.Spec : Prop :=
  ∀ n, P5088706519964600705.a n = A269471 (n + 1)

theorem P5088706519964600705.correct : P5088706519964600705.Spec := by
  intro n
  simp only [A269471, Nat.add_sub_cancel]

end A269471

/-! ## A269471.P2515859586833021677

`A269467(A167499(n+5)+2)`
-/

namespace A269471.P2515859586833021677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (A167499 (n + 5) + 2).toNat

end

end A269471.P2515859586833021677

namespace A269471

/-- `A269467(A167499(n+5)+2)` -/
def P2515859586833021677.Spec : Prop :=
  ∀ n, P2515859586833021677.a n = A269471 (n + 1)

end A269471

/-!
# A269473: a(n) is the number of rooted 2n-face triangulations in an orientable surface of genus 1.

The programs for A269473, there is no canonical definition to state claims against.
-/

/-! ## A269473.P11397256184111485812

`A266240(Δ[A002623(n)])`
-/

namespace A269473.P11397256184111485812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266240 (f1 (n + 1) - f1 n).toNat

end

end A269473.P11397256184111485812

/-!
# A269474: Column 2 of A266240.

The programs for A269474, there is no canonical definition to state claims against.
-/

/-! ## A269474.P2367180716575134157

`A266240(Δ[A266464(n+4)])`
-/

namespace A269474.P2367180716575134157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266464 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266240 (f1 (n + 1) - f1 n).toNat

end

end A269474.P2367180716575134157

/-!
# A269477: Number of nX2 arrays containing 2 copies of 0..n-1 avoiding the pattern down-up in every row and equal-up in every column.

The programs for A269477, there is no canonical definition to state claims against.
-/

/-! ## A269477.P385719584004141731

`A269505(∑[2+n])`
-/

namespace A269477.P385719584004141731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269505 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269477.P385719584004141731

/-! ## A269477.P3644322359415897359

`record[A269505(gcd(n, A262553(n)))]`
-/

namespace A269477.P3644322359415897359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269505 (Int.gcd (n : ℤ) (A262553 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269477.P3644322359415897359

/-! ## A269477.P11013426196380827216

`record[gcd(A008290(n), A269505(n+1))]`
-/

namespace A269477.P11013426196380827216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008290 n) (A269505 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269477.P11013426196380827216

/-! ## A269477.P8660553638946640391

`record[and(A167374(n), A269505(n+1))]`
-/

namespace A269477.P8660553638946640391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A167374 n) (A269505 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269477.P8660553638946640391

/-!
# A269478: Number of n X 3 arrays containing 3 copies of 0..n-1 avoiding the pattern down-up in every row and equal-up in every column.

The programs for A269478, there is no canonical definition to state claims against.
-/

/-! ## A269478.P3554360346764110993

`A269479(∑[n+3]+1)`
-/

namespace A269478.P3554360346764110993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269479 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269478.P3554360346764110993

/-! ## A269478.P8783013461085622457

`record[A269479(A130297(n+1))]`
-/

namespace A269478.P8783013461085622457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269479 (A130297 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269478.P8783013461085622457

/-!
# A269480: Number of 3Xn arrays containing n copies of 0..3-1 avoiding the pattern down-up in every row and equal-up in every column.

The programs for A269480, there is no canonical definition to state claims against.
-/

/-! ## A269480.P16943272250987779434

`A269479(∑[n+2]+4)`
-/

namespace A269480.P16943272250987779434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269479 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A269480.P16943272250987779434

/-! ## A269480.P9952866466812184152

`record[A269479(A128373(n+2)+2)]`
-/

namespace A269480.P9952866466812184152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269479 (A128373 (n + 2) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269480.P9952866466812184152

/-!
# A269483: a(n) = n^12 - n^11 + n^9 - n^8 + n^6 - n^4 + n^3 - n + 1.

The programs for A269483, the canonical program `A269483.P17267424607268386351` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269483 has offset 0).

The definition of A269483 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^12-n^11+n^9-n^8+n^6-n^4+n^3-n+1` (program `A269483.P17267424607268386351`, by `A269483.P17267424607268386351.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269483.P17267424607268386351

`n^12-n^11+n^9-n^8+n^6-n^4+n^3-n+1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269483

/-- `n^12-n^11+n^9-n^8+n^6-n^4+n^3-n+1` -/
def P17267424607268386351.Spec : Prop :=
  ∀ n, P17267424607268386351.a n = A269483 n

theorem P17267424607268386351.correct : P17267424607268386351.Spec := by
  intro n
  simp only [A269483]

end A269483

/-!
# A269484: Number of trees on n nodes with 2 forbidden limbs of sizes 7 and 8.

The programs for A269484, there is no canonical definition to state claims against.
-/

/-! ## A269484.P18378629120756051617

`A008620(A038060(n))-A145515(n)`
-/

namespace A269484.P18378629120756051617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A038060 n).toNat - A145515 n

end

end A269484.P18378629120756051617

/-! ## A269484.P3331002991144981083

`A008620(A038060(n))-A152157(n)`
-/

namespace A269484.P3331002991144981083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A038060 n).toNat - A152157 n

end

end A269484.P3331002991144981083

/-! ## A269484.P7920589605500806333

`A260316(A038060(n))-A308930(n)`
-/

namespace A269484.P7920589605500806333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260316 (A038060 n).toNat - A308930 n

end

end A269484.P7920589605500806333

/-! ## A269484.P972913423086351830

`A008620(A038060(n))-A000010(A007318(n))`
-/

namespace A269484.P972913423086351830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A038060 n).toNat - A000010 (A007318 n).toNat

end

end A269484.P972913423086351830

/-!
# A269486: a(n) = Sum_{j=0..10} (-n)^j.

The programs for A269486, the canonical program `A269486.P13255966519573888839` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269486 has offset 0).

The definition of A269486 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[10, (-n)^#]` (program `A269486.P13255966519573888839`, by `A269486.P13255966519573888839.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269486.P13255966519573888839

`∑{#}[10, (-n)^#]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269486

/-- `∑{#}[10, (-n)^#]` -/
def P13255966519573888839.Spec : Prop :=
  ∀ n, P13255966519573888839.a n = A269486 n

theorem P13255966519573888839.correct : P13255966519573888839.Spec := by
  intro n
  simp only [A269486]

end A269486

/-! ## A269486.P11830121804077548506

`(n^11+1)/(n+1)`
-/

namespace A269486.P11830121804077548506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 11 + 1 : ℚ) / (n + 1 : ℚ)

end

end A269486.P11830121804077548506

namespace A269486

/-- `(n^11+1)/(n+1)` -/
def P11830121804077548506.Spec : Prop :=
  ∀ n, P11830121804077548506.a n = (A269486 n : ℚ)

end A269486

/-! ## A269486.P9509719154948586542

`1-(n-n²)*A059839(n)`
-/

namespace A269486.P9509719154948586542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((n : ℤ) - (n ^ 2 : ℤ)) * A059839 n

end

end A269486.P9509719154948586542

namespace A269486

/-- `1-(n-n²)*A059839(n)` -/
def P9509719154948586542.Spec : Prop :=
  ∀ n, P9509719154948586542.a n = A269486 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9509719154948586542.correct : P9509719154948586542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269486] [A269486.P9509719154948586542.a, A269486.P13255966519573888839.f1, A269486.P13255966519573888839.a] [A059839, A059839.P16029782246819662926.a]

end A269486

/-! ## A269486.P3716064883219214730

`A060884(n)*A131473(n)+1`
-/

namespace A269486.P3716064883219214730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060884 n * A131473 n + 1

end

end A269486.P3716064883219214730

namespace A269486

/-- `A060884(n)*A131473(n)+1` -/
def P3716064883219214730.Spec : Prop :=
  ∀ n, P3716064883219214730.a n = A269486 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3716064883219214730.correct : P3716064883219214730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269486] [A269486.P3716064883219214730.a, A269486.P13255966519573888839.f1, A269486.P13255966519573888839.a] [A060884, A060884.P17835107360669808419.a, A131473, A131473.P9501383633566754885.a]

end A269486

/-! ## A269486.P11618487877245135968

`A008454(n)+A024008(n)/(n+1)`
-/

namespace A269486.P11618487877245135968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008454 n : ℚ) + (A024008 n : ℚ) / (n + 1 : ℚ)

end

end A269486.P11618487877245135968

namespace A269486

/-- `A008454(n)+A024008(n)/(n+1)` -/
def P11618487877245135968.Spec : Prop :=
  ∀ n, P11618487877245135968.a n = (A269486 n : ℚ)

end A269486

/-!
# A269487: Number of length-n 0..n arrays with no repeated value differing from the previous repeated value by one.

The programs for A269487, there is no canonical definition to state claims against.
-/

/-! ## A269487.P808368287448744603

`A269494((n+1)²+n²)`
-/

namespace A269487.P808368287448744603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 ((n + 1) ^ 2 + n ^ 2)

end

end A269487.P808368287448744603

/-! ## A269487.P13681331181359565711

`record[root(A269494(n+1), A143182(n))]`
-/

namespace A269487.P13681331181359565711
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A269494 (n + 1) : ℝ) ^ (1 / (A143182 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269487.P13681331181359565711

/-! ## A269487.P10015906094450676577

`record[gcd(A003987(n), A269494(n+1))]`
-/

namespace A269487.P10015906094450676577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A269494 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269487.P10015906094450676577

/-! ## A269487.P829316519454003507

`record[char[A046092(n)]*A269494(n+1)]`
-/

namespace A269487.P829316519454003507
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A269494 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269487.P829316519454003507

/-!
# A269488: Number of length-n 0..2 arrays with no repeated value differing from the previous repeated value by one.

The programs for A269488, the canonical program `A269488.P3891815757881610493` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269488 has offset 1).

The definition of A269488 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269488.P9293531965628979049

`ogf((3-9x+8x^3+2x^4)/(1-6x+9x^2+4x^3-10x^4-4x^5))`
-/

namespace A269488.P9293531965628979049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -9, 0, 8, 2] [1, -6, 9, 4, -10, -4] n

end

end A269488.P9293531965628979049

namespace A269488

/-- `ogf((3-9x+8x^3+2x^4)/(1-6x+9x^2+4x^3-10x^4-4x^5))` -/
def P9293531965628979049.Spec : Prop :=
  ∀ n, P9293531965628979049.a n = A269488 (n + 1)

end A269488

/-! ## A269488.P3891815757881610493

`A028859(n+1)+A078057(n+1)-A003945(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A269488

/-- `A028859(n+1)+A078057(n+1)-A003945(n+1)` -/
def P3891815757881610493.Spec : Prop :=
  ∀ n, P3891815757881610493.a n = A269488 (n + 1)

theorem P3891815757881610493.correct : P3891815757881610493.Spec := by
  intro n
  simp only [A269488, Nat.add_sub_cancel]

end A269488

/-! ## A269488.P1853805287359093197

`A269494(∑[n+2])`
-/

namespace A269488.P1853805287359093197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269488.P1853805287359093197

namespace A269488

/-- `A269494(∑[n+2])` -/
def P1853805287359093197.Spec : Prop :=
  ∀ n, P1853805287359093197.a n = A269488 (n + 1)

end A269488

/-! ## A269488.P13305216688678029486

`record[A269494(A000096(A002260(n+1)))]`
-/

namespace A269488.P13305216688678029486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A000096 (A002260 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269488.P13305216688678029486

namespace A269488

/-- `record[A269494(A000096(A002260(n+1)))]` -/
def P13305216688678029486.Spec : Prop :=
  ∀ n, P13305216688678029486.a n = A269488 (n + 1)

end A269488

/-! ## A269488.P4776243278133016573

`record[A269494(A000096(A004736(n+1)))]`
-/

namespace A269488.P4776243278133016573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A000096 (A004736 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269488.P4776243278133016573

namespace A269488

/-- `record[A269494(A000096(A004736(n+1)))]` -/
def P4776243278133016573.Spec : Prop :=
  ∀ n, P4776243278133016573.a n = A269488 (n + 1)

end A269488

/-! ## A269488.P16369444626944280198

`record[A269494(A000096(A161908(n+1)))]`
-/

namespace A269488.P16369444626944280198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A000096 (A161908 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269488.P16369444626944280198

namespace A269488

/-- `record[A269494(A000096(A161908(n+1)))]` -/
def P16369444626944280198.Spec : Prop :=
  ∀ n, P16369444626944280198.a n = A269488 (n + 1)

end A269488

/-!
# A269489: Number of length-n 0..3 arrays with no repeated value differing from the previous repeated value by one.

The programs for A269489, the canonical program `A269489.P16324555849332539067` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269489 has offset 1).

The definition of A269489 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 174 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269489.P16324555849332539067

`ogf((4-20x+16x^2+22x^3+2x^4)/(1-9x+24x^2-9x^3-26x^4-3x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269489

/-- `ogf((4-20x+16x^2+22x^3+2x^4)/(1-9x+24x^2-9x^3-26x^4-3x^5))` -/
def P16324555849332539067.Spec : Prop :=
  ∀ n, P16324555849332539067.a n = A269489 (n + 1)

theorem P16324555849332539067.correct : P16324555849332539067.Spec := by
  intro n
  simp only [A269489, Nat.add_sub_cancel]

end A269489

/-! ## A269489.P11264953471152457300

`A269494(∑[n+3]+1)`
-/

namespace A269489.P11264953471152457300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269489.P11264953471152457300

namespace A269489

/-- `A269494(∑[n+3]+1)` -/
def P11264953471152457300.Spec : Prop :=
  ∀ n, P11264953471152457300.a n = A269489 (n + 1)

end A269489

/-! ## A269489.P15553806822088376630

`A269583(∑[n+3]+1)`
-/

namespace A269489.P15553806822088376630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269583 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269489.P15553806822088376630

namespace A269489

/-- `A269583(∑[n+3]+1)` -/
def P15553806822088376630.Spec : Prop :=
  ∀ n, P15553806822088376630.a n = A269489 (n + 1)

end A269489

/-!
# A269490: Number of length-n 0..4 arrays with no repeated value differing from the previous repeated value by one.

The programs for A269490, the canonical program `A269490.P17676599418459894701` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269490 has offset 1).

The definition of A269490 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269490.P17676599418459894701

`ogf((5-35x+40x^2+72x^3+17x^4-x^5)/(1-12x+43x^2-24x^3-75x^4-20x^5+x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269490

/-- `ogf((5-35x+40x^2+72x^3+17x^4-x^5)/(1-12x+43x^2-24x^3-75x^4-20x^5+x^6))` -/
def P17676599418459894701.Spec : Prop :=
  ∀ n, P17676599418459894701.a n = A269490 (n + 1)

theorem P17676599418459894701.correct : P17676599418459894701.Spec := by
  intro n
  simp only [A269490, Nat.add_sub_cancel]

end A269490

/-! ## A269490.P16186318461066475268

`A269494(A027379(n+2))`
-/

namespace A269490.P16186318461066475268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A027379 (n + 2)).toNat

end

end A269490.P16186318461066475268

namespace A269490

/-- `A269494(A027379(n+2))` -/
def P16186318461066475268.Spec : Prop :=
  ∀ n, P16186318461066475268.a n = A269490 (n + 1)

end A269490

/-!
# A269491: Number of length-n 0..5 arrays with no repeated value differing from the previous repeated value by one.

The programs for A269491, the canonical program `A269491.P225101674927235085` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269491 has offset 1).

The definition of A269491 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269491.P225101674927235085

`ogf((6-84x+366x^2-364x^3-572x^4-44x^5+14x^6)/(1-20x+145x^2-425x^3+252x^4+605x^5+53x^6-15x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269491

/-- `ogf((6-84x+366x^2-364x^3-572x^4-44x^5+14x^6)/(1-20x+145x^2-425x^3+252x^4+605x^5+53x^6-15x^7))` -/
def P225101674927235085.Spec : Prop :=
  ∀ n, P225101674927235085.a n = A269491 (n + 1)

theorem P225101674927235085.correct : P225101674927235085.Spec := by
  intro n
  simp only [A269491, Nat.add_sub_cancel]

end A269491

/-! ## A269491.P837314958480725328

`A269494(A046691(n+3))`
-/

namespace A269491.P837314958480725328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A046691 (n + 3)).toNat

end

end A269491.P837314958480725328

namespace A269491

/-- `A269494(A046691(n+3))` -/
def P837314958480725328.Spec : Prop :=
  ∀ n, P837314958480725328.a n = A269491 (n + 1)

end A269491

/-!
# A269492: Number of length-n 0..6 arrays with no repeated value differing from the previous repeated value by one.

The programs for A269492, there is no canonical definition to state claims against.
-/

/-! ## A269492.P6175473070484513100

`A269494(A052905(n+3))`
-/

namespace A269492.P6175473070484513100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A052905 (n + 3)).toNat

end

end A269492.P6175473070484513100

/-!
# A269493: Number of length-n 0..7 arrays with no repeated value differing from the previous repeated value by one.

The programs for A269493, there is no canonical definition to state claims against.
-/

/-! ## A269493.P17972407856098711771

`A269494(C(7+n, 2)+n+1)`
-/

namespace A269493.P17972407856098711771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (Nat.choose (7 + n) 2 + n + 1)

end

end A269493.P17972407856098711771

/-!
# A269494: T(n,k)=Number of length-n 0..k arrays with no repeated value differing from the previous repeated value by one.

The programs for A269494, there is no canonical definition to state claims against.
-/

/-! ## A269494.P12109327867989282548

`A269690(n+1)+A198316(A143632(n))`
-/

namespace A269494.P12109327867989282548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (n + 1) + A198316 (A143632 n).toNat

end

end A269494.P12109327867989282548

/-! ## A269494.P11420761629788313417

`A269776(n+1)-A082859(A102480(n))`
-/

namespace A269494.P11420761629788313417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269776 (n + 1) - A082859 (A102480 n).toNat

end

end A269494.P11420761629788313417

/-! ## A269494.P18404756991551883454

`A269776(n+1)-A082859(A143632(n))`
-/

namespace A269494.P18404756991551883454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269776 (n + 1) - A082859 (A143632 n).toNat

end

end A269494.P18404756991551883454

/-! ## A269494.P10441581005187464113

`A269690(n+1)+A010893(A024462(n))`
-/

namespace A269494.P10441581005187464113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (n + 1) + A010893 ((A024462 n).toNat + 13)

end

end A269494.P10441581005187464113

/-! ## A269494.P9778168402941930910

`A269690(n+1)+A186745(A105868(n))`
-/

namespace A269494.P9778168402941930910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (n + 1) + A186745 (A105868 n).toNat

end

end A269494.P9778168402941930910

/-!
# A269495: Number of length-4 0..n arrays with no repeated value differing from the previous repeated value by one.

The programs for A269495, the canonical program `A269495.P11735775282010792242` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269495 has offset 1).

The definition of A269495 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269495.P11735775282010792242

`ogf((14+7x+5x^2-3x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269495

/-- `ogf((14+7x+5x^2-3x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P11735775282010792242.Spec : Prop :=
  ∀ n, P11735775282010792242.a n = A269495 (n + 1)

theorem P11735775282010792242.correct : P11735775282010792242.Spec := by
  intro n
  simp only [A269495, Nat.add_sub_cancel]

end A269495

/-! ## A269495.P4908221980052951585

`(n+1)^4+4*(n+1)^3+6*(n+1)²+2*(n+1)+1`
-/

namespace A269495.P4908221980052951585
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 4 + 4 * (n + 1) ^ 3 + 6 * (n + 1) ^ 2 + 2 * (n + 1) + 1

end

end A269495.P4908221980052951585

namespace A269495

/-- `(n+1)^4+4*(n+1)^3+6*(n+1)²+2*(n+1)+1` -/
def P4908221980052951585.Spec : Prop :=
  ∀ n, (P4908221980052951585.a n : ℤ) = A269495 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4908221980052951585.correct : P4908221980052951585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269495, Nat.add_sub_cancel, A269495.P4908221980052951585.a, A269495.P11735775282010792242.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269495

/-! ## A269495.P16376262223483246460

`ceil(((n+2)²-acot(n+3))²)`
-/

namespace A269495.P16376262223483246460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n + 2) ^ 2 : ℝ) - SequenceMachineLib.acot (n + 3 : ℝ)) ^ 2⌉

end

end A269495.P16376262223483246460

namespace A269495

/-- `ceil(((n+2)²-acot(n+3))²)` -/
def P16376262223483246460.Spec : Prop :=
  ∀ n, P16376262223483246460.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P6280773686746481423

`round(((n+2)²-acot(n+3))²)`
-/

namespace A269495.P6280773686746481423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n + 2) ^ 2 : ℝ) - SequenceMachineLib.acot (n + 3 : ℝ)) ^ 2)

end

end A269495.P6280773686746481423

namespace A269495

/-- `round(((n+2)²-acot(n+3))²)` -/
def P6280773686746481423.Spec : Prop :=
  ∀ n, P6280773686746481423.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P5086533997404905373

`abs(or(2, 2*n-(n+2)²²))`
-/

namespace A269495.P5086533997404905373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 2 ((2 * n : ℤ) - (((n + 2) ^ 2) ^ 2 : ℤ))|

end

end A269495.P5086533997404905373

namespace A269495

/-- `abs(or(2, 2*n-(n+2)²²))` -/
def P5086533997404905373.Spec : Prop :=
  ∀ n, P5086533997404905373.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P7686701864097654938

`-or(2, 2*n-(n+2)²²)`
-/

namespace A269495.P7686701864097654938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 2 ((2 * n : ℤ) - (((n + 2) ^ 2) ^ 2 : ℤ))

end

end A269495.P7686701864097654938

namespace A269495

/-- `-or(2, 2*n-(n+2)²²)` -/
def P7686701864097654938.Spec : Prop :=
  ∀ n, P7686701864097654938.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P1589092856424759820

`abs(xor(2, 2*n-(n+2)²²))`
-/

namespace A269495.P1589092856424759820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 2 ((2 * n : ℤ) - (((n + 2) ^ 2) ^ 2 : ℤ))|

end

end A269495.P1589092856424759820

namespace A269495

/-- `abs(xor(2, 2*n-(n+2)²²))` -/
def P1589092856424759820.Spec : Prop :=
  ∀ n, P1589092856424759820.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P12307735510431312562

`-xor(2, 2*n-(n+2)²²)`
-/

namespace A269495.P12307735510431312562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 2 ((2 * n : ℤ) - (((n + 2) ^ 2) ^ 2 : ℤ))

end

end A269495.P12307735510431312562

namespace A269495

/-- `-xor(2, 2*n-(n+2)²²)` -/
def P12307735510431312562.Spec : Prop :=
  ∀ n, P12307735510431312562.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P11490941415210902101

`Δ[∑[(n+1)²²]-lcm(n, n+1)]`
-/

namespace A269495.P11490941415210902101
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (Nat.lcm n (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269495.P11490941415210902101

namespace A269495

/-- `Δ[∑[(n+1)²²]-lcm(n, n+1)]` -/
def P11490941415210902101.Spec : Prop :=
  ∀ n, P11490941415210902101.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P6055033174742794000

`Δ[(n+1)²²+a(n-1)-2*n]` with `a(0)=0`
-/

namespace A269495.P6055033174742794000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (((n + 1) ^ 2) ^ 2 : ℤ) + (f1 (n - 1) - (2 * n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269495.P6055033174742794000

namespace A269495

/-- `Δ[(n+1)²²+a(n-1)-2*n]` -/
def P6055033174742794000.Spec : Prop :=
  ∀ n, P6055033174742794000.a n = A269495 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6055033174742794000.correct : P6055033174742794000.Spec := by
  sequence_tactic Tactics.keepers_merged [A269495] [A269495.P6055033174742794000.f1, A269495.P6055033174742794000.a, A269495.P11735775282010792242.a] []

end A269495

/-! ## A269495.P2013588347692562403

`abs(A317440(n+1)-(n+2)²²)`
-/

namespace A269495.P2013588347692562403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A317440 (n + 1) - (((n + 2) ^ 2) ^ 2 : ℤ)|

end

end A269495.P2013588347692562403

namespace A269495

/-- `abs(A317440(n+1)-(n+2)²²)` -/
def P2013588347692562403.Spec : Prop :=
  ∀ n, P2013588347692562403.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P15320675046790242087

`Δ[∑[(n+1)^4]-A002378(n)]`
-/

namespace A269495.P15320675046790242087
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A002378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269495.P15320675046790242087

namespace A269495

/-- `Δ[∑[(n+1)^4]-A002378(n)]` -/
def P15320675046790242087.Spec : Prop :=
  ∀ n, P15320675046790242087.a n = A269495 (n + 1)

end A269495

/-! ## A269495.P4067975601993516485

`Δ[A000538(n+1)-∑[2*n]]`
-/

namespace A269495.P4067975601993516485
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000538 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269495.P4067975601993516485

namespace A269495

/-- `Δ[A000538(n+1)-∑[2*n]]` -/
def P4067975601993516485.Spec : Prop :=
  ∀ n, P4067975601993516485.a n = A269495 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4067975601993516485.correct : P4067975601993516485.Spec := by
  sequence_tactic Tactics.window7_closers_references [A269495] [A269495.P4067975601993516485.f2, A269495.P4067975601993516485.f1, A269495.P4067975601993516485.a, A269495.P11735775282010792242.a] [A000538, A000538.P7484302140076082717.a]

end A269495

/-!
# A269496: Number of length-5 0..n arrays with no repeated value differing from the previous repeated value by one.

The programs for A269496, the canonical program `A269496.P2996058020143637158` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269496 has offset 1).

The definition of A269496 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269496.P770044286470125980

`ogf((24+71x+34x^2-18x^3+10x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A269496.P770044286470125980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, 71, 34, -18, 10, -1] [1, -6, 15, -20, 15, -6, 1] n

end

end A269496.P770044286470125980

namespace A269496

/-- `ogf((24+71x+34x^2-18x^3+10x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P770044286470125980.Spec : Prop :=
  ∀ n, P770044286470125980.a n = A269496 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P770044286470125980.correct : P770044286470125980.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269496, Nat.add_sub_cancel, A269496.P770044286470125980.a, A269496.P2996058020143637158.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269496

/-! ## A269496.P2996058020143637158

`(n+1)^5+5*(n+1)^4+10*(n+1)^3+4*(n+1)²+3*(n+1)+1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269496

/-- `(n+1)^5+5*(n+1)^4+10*(n+1)^3+4*(n+1)²+3*(n+1)+1` -/
def P2996058020143637158.Spec : Prop :=
  ∀ n, (P2996058020143637158.a n : ℤ) = A269496 (n + 1)

theorem P2996058020143637158.correct : P2996058020143637158.Spec := by
  intro n
  simp only [A269496, Nat.add_sub_cancel]

end A269496

/-! ## A269496.P8485581651334349149

`A269494(A000217(n+4)+5)`
-/

namespace A269496.P8485581651334349149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A000217 (n + 4) + 5).toNat

end

end A269496.P8485581651334349149

namespace A269496

/-- `A269494(A000217(n+4)+5)` -/
def P8485581651334349149.Spec : Prop :=
  ∀ n, P8485581651334349149.a n = A269496 (n + 1)

end A269496

/-!
# A269497: Number of length-6 0..n arrays with no repeated value differing from the previous repeated value by one.

The programs for A269497, the canonical program `A269497.P8626824486200604210` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269497 has offset 1).

The definition of A269497 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269497.P17257508091863411418

`ogf((40+311x+383x^2-54x^3+34x^4+7x^5-x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A269497.P17257508091863411418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [40, 311, 383, -54, 34, 7, -1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A269497.P17257508091863411418

namespace A269497

/-- `ogf((40+311x+383x^2-54x^3+34x^4+7x^5-x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P17257508091863411418.Spec : Prop :=
  ∀ n, P17257508091863411418.a n = A269497 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17257508091863411418.correct : P17257508091863411418.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269497, Nat.add_sub_cancel, A269497.P17257508091863411418.a, A269497.P8626824486200604210.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269497

/-! ## A269497.P8626824486200604210

`(n+1)^6+6*(n+1)^5+15*(n+1)^4+8*(n+1)^3+5*(n+1)²+6*(n+1)-1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269497

/-- `(n+1)^6+6*(n+1)^5+15*(n+1)^4+8*(n+1)^3+5*(n+1)²+6*(n+1)-1` -/
def P8626824486200604210.Spec : Prop :=
  ∀ n, P8626824486200604210.a n = A269497 (n + 1)

theorem P8626824486200604210.correct : P8626824486200604210.Spec := by
  intro n
  simp only [A269497, Nat.add_sub_cancel]

end A269497

/-! ## A269497.P817983025350325793

`A269494(A000124(n+5)+5)`
-/

namespace A269497.P817983025350325793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A000124 (n + 5) + 5).toNat

end

end A269497.P817983025350325793

namespace A269497

/-- `A269494(A000124(n+5)+5)` -/
def P817983025350325793.Spec : Prop :=
  ∀ n, P817983025350325793.a n = A269497 (n + 1)

end A269497

/-!
# A269498: Number of length-7 0..n arrays with no repeated value differing from the previous repeated value by one.

The programs for A269498, there is no canonical definition to state claims against.
-/

/-! ## A269498.P14682252820104768724

`A269494(A167487(n+5))`
-/

namespace A269498.P14682252820104768724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (A167487 (n + 5)).toNat

end

end A269498.P14682252820104768724

