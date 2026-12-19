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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
import Seq.B007.C001
import Seq.B009.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A239302: Triangular array: T(n,k) = number of partitions x(1) > x(2) > ... > x(k) of n+2 such that x(1) = x(2) + k, for n >= 1.

The programs for A239302, there is no canonical definition to state claims against.
-/

/-! ## A239302.P12689478292443993361

`A087897(row(n)-col(n)+3)`
-/

namespace A239302.P12689478292443993361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 3).toNat

end

end A239302.P12689478292443993361

/-! ## A239302.P6320627253675946088

`A115604(A000124(A025581(n)))`
-/

namespace A239302.P6320627253675946088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115604 (A000124 (A025581 n).toNat).toNat

end

end A239302.P6320627253675946088

/-! ## A239302.P17348210390108809808

`A033183(A000523(A130321(n))²)`
-/

namespace A239302.P17348210390108809808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (A000523 (A130321 n).toNat ^ 2).toNat

end

end A239302.P17348210390108809808

/-! ## A239302.P9579184083773125305

`A107286(A217653(n))`
-/

namespace A239302.P9579184083773125305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 (A217653 n).toNat

end

end A239302.P9579184083773125305

/-! ## A239302.P1221454170290155184

`A333816(A140303(n))`
-/

namespace A239302.P1221454170290155184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333816 (A140303 n).toNat

end

end A239302.P1221454170290155184

/-!
# A239304: Triangle of permutations corresponding to the compressed square roots of Gray code * bit-reversal permutation (A239303).

The programs for A239304, the canonical program `A239304.P2158650394287229009` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239304 has offset 1).

The definition of A239304 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239304.P2158650394287229009

`A209278(A057028(1+n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A239304

/-- `A209278(A057028(1+n))` -/
def P2158650394287229009.Spec : Prop :=
  ∀ n, P2158650394287229009.a n = A239304 (n + 1)

theorem P2158650394287229009.correct : P2158650394287229009.Spec := by
  intro n
  simp only [A239304, Nat.add_sub_cancel]

end A239304

/-! ## A239304.P1222187304045222738

`A057058(A209293(1+n))`
-/

namespace A239304.P1222187304045222738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057058 (A209293 (1 + n)).toNat

end

end A239304.P1222187304045222738

namespace A239304

/-- `A057058(A209293(1+n))` -/
def P1222187304045222738.Spec : Prop :=
  ∀ n, P1222187304045222738.a n = A239304 (n + 1)

end A239304

/-! ## A239304.P12261780301635856340

`A057028(A057028(n+1))-A057944(n)`
-/

namespace A239304.P12261780301635856340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057028 (A057028 (n + 1)).toNat - A057944 n

end

end A239304.P12261780301635856340

namespace A239304

/-- `A057028(A057028(n+1))-A057944(n)` -/
def P12261780301635856340.Spec : Prop :=
  ∀ n, P12261780301635856340.a n = A239304 (n + 1)

end A239304

/-! ## A239304.P7113179634487220544

`A002260(n+1)+A057028(A057028(n+1))-(n+1)`
-/

namespace A239304.P7113179634487220544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) + (A057028 (A057028 (n + 1)).toNat - (n + 1 : ℤ))

end

end A239304.P7113179634487220544

namespace A239304

/-- `A002260(n+1)+A057028(A057028(n+1))-(n+1)` -/
def P7113179634487220544.Spec : Prop :=
  ∀ n, P7113179634487220544.a n = A239304 (n + 1)

end A239304

/-! ## A239304.P14408757960822902162

`A057028(A057028(n+1))+A057058(n+1)-A057027(n+1)`
-/

namespace A239304.P14408757960822902162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057028 (A057028 (n + 1)).toNat + (A057058 (n + 1) - A057027 (n + 1))

end

end A239304.P14408757960822902162

namespace A239304

/-- `A057028(A057028(n+1))+A057058(n+1)-A057027(n+1)` -/
def P14408757960822902162.Spec : Prop :=
  ∀ n, P14408757960822902162.a n = A239304 (n + 1)

end A239304

/-! ## A239304.P14186697809375698998

`A057028(A057028(n+1))+A220073(n+1)-A185180(n+1)`
-/

namespace A239304.P14186697809375698998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057028 (A057028 (n + 1)).toNat + (A220073 (n + 1) - A185180 (n + 1))

end

end A239304.P14186697809375698998

namespace A239304

/-- `A057028(A057028(n+1))+A220073(n+1)-A185180(n+1)` -/
def P14186697809375698998.Spec : Prop :=
  ∀ n, P14186697809375698998.a n = A239304 (n + 1)

end A239304

/-! ## A239304.P9919205780355204168

`A209279(A209293(comp[∑[n]]))`
-/

namespace A239304.P9919205780355204168
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209279 (A209293 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A239304.P9919205780355204168

namespace A239304

/-- `A209279(A209293(comp[∑[n]]))` -/
def P9919205780355204168.Spec : Prop :=
  ∀ n, P9919205780355204168.a n = A239304 (n + 1)

end A239304

/-!
# A239305: Expansion of (4*x^4-5*x^3-x^2+3*x-1) / (2*x^5+3*x^4-4*x^3-3*x^2+4*x-1).

The programs for A239305, the canonical program `A239305.P771260993192897234` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239305 has offset 0).

The definition of A239305 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x+x^2+5x^3-4x^4)/(1-4x+3x^2+4x^3-3x^4-2x^5))` (program `A239305.P771260993192897234`, by `A239305.P771260993192897234.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A239305.P771260993192897234

`ogf((1-3x+x^2+5x^3-4x^4)/(1-4x+3x^2+4x^3-3x^4-2x^5))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239305

/-- `ogf((1-3x+x^2+5x^3-4x^4)/(1-4x+3x^2+4x^3-3x^4-2x^5))` -/
def P771260993192897234.Spec : Prop :=
  ∀ n, P771260993192897234.a n = A239305 n

theorem P771260993192897234.correct : P771260993192897234.Spec := by
  intro n
  simp only [A239305]

end A239305

/-! ## A239305.P1574009698639339678

`∑[A099036(n)]-A094588(n)`
-/

namespace A239305.P1574009698639339678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A094588 n

end

end A239305.P1574009698639339678

namespace A239305

/-- `∑[A099036(n)]-A094588(n)` -/
def P1574009698639339678.Spec : Prop :=
  ∀ n, P1574009698639339678.a n = A239305 n

end A239305

/-! ## A239305.P919611692441444407

`A027934(n+1)-A094588(n)`
-/

namespace A239305.P919611692441444407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027934 (n + 1) - A094588 n

end

end A239305.P919611692441444407

namespace A239305

/-- `A027934(n+1)-A094588(n)` -/
def P919611692441444407.Spec : Prop :=
  ∀ n, P919611692441444407.a n = A239305 n

/-- Found by the tactic `common_recurrence`. -/
theorem P919611692441444407.correct : P919611692441444407.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239305, Nat.add_sub_cancel, A239305.P919611692441444407.a, A239305.P771260993192897234.a, A027934, A027934.P16798785412658734534.a, A094588, A094588.P7499974636102139960.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 1, 5, -4] [1, -4, 3, 4, -3, -2] [1] [1, -4, 3, 4, -3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 1, -2] [1, -2, -1, 2, 1] [1, -2] [1, -4, 3, 4, -3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239305

/-! ## A239305.P12138859204464301505

`A099036(n)+A235996(n)-A240847(n)`
-/

namespace A239305.P12138859204464301505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099036 n + (A235996 n - A240847 n)

end

end A239305.P12138859204464301505

namespace A239305

/-- `A099036(n)+A235996(n)-A240847(n)` -/
def P12138859204464301505.Spec : Prop :=
  ∀ n, P12138859204464301505.a n = A239305 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12138859204464301505.correct : P12138859204464301505.Spec := by
  sequence_tactic Tactics.window7_closers_references [A239305] [A239305.P12138859204464301505.a, A239305.P771260993192897234.a] [A099036, A099036.P3170140726151309437.a, A235996, A235996.P11221726151600041610.a, A240847, A240847.P6276836629425897663.a, A000045, A000045.P11838749114346432762.a]

end A239305

/-! ## A239305.P10214271267348188771

`A335714(n+1)-(A240847(n)+A001629(n))`
-/

namespace A239305.P10214271267348188771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335714 (n + 1) - (A240847 n + A001629 n)

end

end A239305.P10214271267348188771

namespace A239305

/-- `A335714(n+1)-(A240847(n)+A001629(n))` -/
def P10214271267348188771.Spec : Prop :=
  ∀ n, P10214271267348188771.a n = A239305 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10214271267348188771.correct : P10214271267348188771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239305, Nat.add_sub_cancel, A239305.P10214271267348188771.a, A239305.P771260993192897234.a, A001629, A001629.P5625967319348901745.a, A240847, A240847.P6276836629425897663.a, A335714, A335714.P12709213999047574782.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 1, 5, -4] [1, -4, 3, 4, -3, -2] [1] [1, -4, 3, 4, -3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 3, -1] [1, -4, 3, 4, -3, -2] [1] [1, -4, 3, 4, -3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239305

/-!
# A239306: Triangle read by rows: T(n,k) = least number m > 0 such that m^m contains exactly k distinct digits in base n, 1 <= k <= n, or 0 if no such m exists.

The programs for A239306, there is no canonical definition to state claims against.
-/

/-! ## A239306.P13654552028282205657

`A000120(A211849(n+1)^∑{p}[n+1, gcd(n, #)])`
-/

namespace A239306.P13654552028282205657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A211849 (n + 1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p)).toNat

end

end A239306.P13654552028282205657

/-!
# A239307: Semiprimes n = p*q such that reverse(n)=reverse(p)*reverse(q) where reverse(n) is also semiprime.

The programs for A239307, there is no canonical definition to state claims against.
-/

/-! ## A239307.P13127832571052614477

`∩[A161600(n+1), A264815(n+1)]`
-/

namespace A239307.P13127832571052614477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161600 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264815 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P13127832571052614477

/-! ## A239307.P15227671499489671072

`∩[A257842(n+1), A264815(n+1)]`
-/

namespace A239307.P15227671499489671072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257842 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264815 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P15227671499489671072

/-! ## A239307.P6041218590856654198

`∩[A085751(n+1), A161600(n+1)]`
-/

namespace A239307.P6041218590856654198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P6041218590856654198

/-! ## A239307.P12036157366128493036

`∩[A085751(n+1), A257842(n+1)]`
-/

namespace A239307.P12036157366128493036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P12036157366128493036

/-! ## A239307.P12599797476418529179

`∩[A085869(n+1), A257842(n+1)]`
-/

namespace A239307.P12599797476418529179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P12599797476418529179

/-! ## A239307.P5998223303832639104

`∩[A072227(n+1), A085751(n+1)]`
-/

namespace A239307.P5998223303832639104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085751 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P5998223303832639104

/-! ## A239307.P7330721588102017553

`∩[A085751(n+1), A161597(n+1)]`
-/

namespace A239307.P7330721588102017553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161597 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P7330721588102017553

/-! ## A239307.P4072172912642689179

`∩[A072227(n+1), A264815(n+1)]`
-/

namespace A239307.P4072172912642689179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264815 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P4072172912642689179

/-! ## A239307.P3729800286797436115

`∩[A161597(n+1), A264815(n+1)]`
-/

namespace A239307.P3729800286797436115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264815 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P3729800286797436115

/-! ## A239307.P2138617406593366863

`∩[A062895(n+1), A257842(n+1)]`
-/

namespace A239307.P2138617406593366863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062895 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239307.P2138617406593366863

/-!
# A239308: Size of smallest set S of integers such that {0,1,2,...,n} is a subset of S-S, where S-S={abs(i-j) | i,j in S}.

The programs for A239308, there is no canonical definition to state claims against.
-/

/-! ## A239308.P17784709227956563089

`round(sqrt(∑[val(n+2, 2)+2]-1))`
-/

namespace A239308.P17784709227956563089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 2) 2 + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 : ℝ))

end

end A239308.P17784709227956563089

/-! ## A239308.P1736665287197518068

`ceil(sqrt(∑[∑{e}[n+1, #]%4+1]))`
-/

namespace A239308.P1736665287197518068
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) % 4 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉

end

end A239308.P1736665287197518068

/-! ## A239308.P1330696789343660932

`round(log(round(3^sqrt(sqrt(2*n+1))))²)`
-/

namespace A239308.P1330696789343660932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (SequenceMachineLib.roundAway ((3 : ℝ) ^ (Real.sqrt (Real.sqrt (2 * n + 1 : ℝ)))) : ℝ) ^ 2)

end

end A239308.P1330696789343660932

/-! ## A239308.P6546443423543839560

`∑[char[∑[A367588(n)]]]`
-/

namespace A239308.P6546443423543839560
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239308.P6546443423543839560

/-! ## A239308.P13237895043853055774

`fp[∑[A304183(n+2)]]`
-/

namespace A239308.P13237895043853055774
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304183 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A239308.P13237895043853055774

/-!
# A239310: Numbers of the form A001700(n)*k, n>=1, k>=2.

The programs for A239310, there is no canonical definition to state claims against.
-/

/-! ## A239310.P7396999801147469410

`∪[3*(n+2), 10*(n+2)]`
-/

namespace A239310.P7396999801147469410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n

end

end A239310.P7396999801147469410

/-! ## A239310.P14451175131077404778

`lt[A052905(n), A049988(n)²]`
-/

namespace A239310.P14451175131077404778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052905 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049988 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239310.P14451175131077404778

/-! ## A239310.P6595590092175024336

`lt[A000217(n+3), A049988(n)²]`
-/

namespace A239310.P6595590092175024336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049988 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239310.P6595590092175024336

/-! ## A239310.P18318595841976773722

`lt[sqrt(A135405(n+2)), A049988(n)]`
-/

namespace A239310.P18318595841976773722
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A135405 (n + 2) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049988 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A239310.P18318595841976773722

/-! ## A239310.P4736873809939430161

`lt[A261878(n+4), A049988(n)²]`
-/

namespace A239310.P4736873809939430161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261878 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049988 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239310.P4736873809939430161

/-! ## A239310.P2309283053782528836

`lt[A000005(2*(n+3)+1), A294334(n)]`
-/

namespace A239310.P2309283053782528836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * (n + 3) + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294334 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239310.P2309283053782528836

/-! ## A239310.P3770230338320644676

`lt[A054110(n), A029778(A294334(n))]`
-/

namespace A239310.P3770230338320644676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054110 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029778 (A294334 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239310.P3770230338320644676

/-! ## A239310.P11398362749160624158

`lt[A094441(n), A029778(A294334(n))]`
-/

namespace A239310.P11398362749160624158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094441 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029778 (A294334 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239310.P11398362749160624158

/-! ## A239310.P15724100586893822468

`lt[A001222(A294294(n+5)), A294334(n)]`
-/

namespace A239310.P15724100586893822468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A294294 (n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294334 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239310.P15724100586893822468

/-! ## A239310.P12345281116239497442

`lt[A052938(2*(n+1)), A184117(A049988(n))]`
-/

namespace A239310.P12345281116239497442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184117 (A049988 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239310.P12345281116239497442

/-!
# A239311: a(n) = floor(((1+sqrt(n))/2)^n).

The programs for A239311, the canonical program `A239311.P2445835496130847582` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239311 has offset 0).

The definition of A239311 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(((1+sqrt(n))/2)^n)` (program `A239311.P2445835496130847582`, by `A239311.P2445835496130847582.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A239311.P2445835496130847582

`floor(((1+sqrt(n))/2)^n)`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239311

/-- `floor(((1+sqrt(n))/2)^n)` -/
def P2445835496130847582.Spec : Prop :=
  ∀ n, P2445835496130847582.a n = A239311 n

theorem P2445835496130847582.correct : P2445835496130847582.Spec := by
  intro n
  simp only [A239311]

end A239311

/-! ## A239311.P14279942957035167687

`ceil((A086645(n)+round((sqrt(n)+1)^n))/2^n)-1`
-/

namespace A239311.P14279942957035167687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A086645 n + SequenceMachineLib.roundAway ((Real.sqrt (n : ℝ) + 1) ^ n) : ℚ) / (2 ^ n : ℚ)⌉ - 1

end

end A239311.P14279942957035167687

namespace A239311

/-- `ceil((A086645(n)+round((sqrt(n)+1)^n))/2^n)-1` -/
def P14279942957035167687.Spec : Prop :=
  ∀ n, P14279942957035167687.a n = A239311 n

end A239311

/-! ## A239311.P4531801794878617914

`round(sqrt(A318892(n!)))`
-/

namespace A239311.P4531801794878617914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A318892 (Nat.factorial n) : ℝ))

end

end A239311.P4531801794878617914

namespace A239311

/-- `round(sqrt(A318892(n!)))` -/
def P4531801794878617914.Spec : Prop :=
  ∀ n, P4531801794878617914.a n = A239311 n

end A239311

/-! ## A239311.P10489542609763495076

`row(row(A038620(A001040(n))))`
-/

namespace A239311.P10489542609763495076
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A038620 (A001040 n).toNat).toNat)

end

end A239311.P10489542609763495076

namespace A239311

/-- `row(row(A038620(A001040(n))))` -/
def P10489542609763495076.Spec : Prop :=
  ∀ n, (P10489542609763495076.a n : ℤ) = A239311 n

end A239311

/-! ## A239311.P13519989146713902846

`∏{e}[2^n, A321994(#)]+Δ[A052325(n+1)]`
-/

namespace A239311.P13519989146713902846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052325 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A321994 (Nat.factorization (f1 n) p) + (f2 (n + 1) - f2 n)

end

end A239311.P13519989146713902846

namespace A239311

/-- `∏{e}[2^n, A321994(#)]+Δ[A052325(n+1)]` -/
def P13519989146713902846.Spec : Prop :=
  ∀ n, P13519989146713902846.a n = A239311 n

end A239311

/-!
# A239312: Number of condensed integer partitions of n.

The programs for A239312, there is no canonical definition to state claims against.
-/

/-! ## A239312.P12822687489413110725

`A370806(n)+A000009(n)`
-/

namespace A239312.P12822687489413110725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370806 n + A000009 n

end

end A239312.P12822687489413110725

/-! ## A239312.P8922055325900857304

`A133041(n)-n-(A047967(n)-A370806(n))`
-/

namespace A239312.P8922055325900857304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133041 n - (n : ℤ) - (A047967 n - A370806 n)

end

end A239312.P8922055325900857304

/-! ## A239312.P6368797370765729350

`A045931(n)+A171967(n)-(A047967(n)-A370806(n))`
-/

namespace A239312.P6368797370765729350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045931 n + A171967 n - (A047967 n - A370806 n)

end

end A239312.P6368797370765729350

/-! ## A239312.P3044519708844790740

`A370803(n)+A370595(n)`
-/

namespace A239312.P3044519708844790740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370803 n + A370595 n

end

end A239312.P3044519708844790740

/-! ## A239312.P11951921516504055448

`A000041(n)-A370320(n)`
-/

namespace A239312.P11951921516504055448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A370320 n

end

end A239312.P11951921516504055448

/-!
# A239313: Triangle read by rows: T(n,k), n>=1, k>=1, in which column k lists the odd numbers interleaved with k-1 zeros, except the first column which lists 0 together with the nonnegative integers, and the first element of column k is in row k*(k+1)/2.

The programs for A239313, there is no canonical definition to state claims against.
-/

/-! ## A239313.P9440498054328288257

`A196020(n+1)%A065475(A262535(n+1))`
-/

namespace A239313.P9440498054328288257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196020 (n + 1)) (A065475 (A262535 (n + 1)).toNat)

end

end A239313.P9440498054328288257

/-! ## A239313.P16636386916931139429

`A029923(n)%A000120(A003479(n))`
-/

namespace A239313.P16636386916931139429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A029923 n) (A000120 (A003479 n).toNat)

end

end A239313.P16636386916931139429

/-!
# A239314: Maximum of the partition function on the set of all partitions of n minus the number of partitions of n.

The programs for A239314, there is no canonical definition to state claims against.
-/

/-! ## A239314.P4488639744294899069

`A239054(n+1)-A000041(n+1)`
-/

namespace A239314.P4488639744294899069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239054 (n + 1) - A000041 (n + 1)

end

end A239314.P4488639744294899069

/-! ## A239314.P8005000010631178036

`A239054(n+1)-∑[A187219(n+1)]`
-/

namespace A239314.P8005000010631178036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239054 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239314.P8005000010631178036

/-! ## A239314.P17894114549312979978

`A239054(n+1)-record[A195825(n)]`
-/

namespace A239314.P17894114549312979978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195825 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239054 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239314.P17894114549312979978

/-!
# A239315: Array read by antidiagonals: denominators of the core of the classical Bernoulli numbers.

The programs for A239315, there is no canonical definition to state claims against.
-/

/-! ## A239315.P5530455924648636270

`A085738(lt[1, A371761(n)])`
-/

namespace A239315.P5530455924648636270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371761 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085738 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A239315.P5530455924648636270

/-! ## A239315.P119201892454478425

`filter[A168426(n+1), A035263(#)]`
-/

namespace A239315.P119201892454478425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035263 (f1 j).toNat = 1) n)

end

end A239315.P119201892454478425

/-! ## A239315.P3288450935783801693

`filter[A168426(n+1), A053867(#)]`
-/

namespace A239315.P3288450935783801693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A239315.P3288450935783801693

/-! ## A239315.P10499069812236380400

`filter[A168426(n+1), A097325(#)]`
-/

namespace A239315.P10499069812236380400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A097325 (f1 j).toNat = 1) n)

end

end A239315.P10499069812236380400

/-! ## A239315.P1019822814525977652

`filter[A168426(n+1), A105234(#)]`
-/

namespace A239315.P1019822814525977652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A105234 (f1 j).toNat = 1) n)

end

end A239315.P1019822814525977652

/-!
# A239316: Index of the first occurrence of a string of exactly n consecutive odd digits in the decimal expansion of Pi.

The programs for A239316, there is no canonical definition to state claims against.
-/

/-! ## A239316.P2495200021898590981

`A284829(a(n-1)+1)` with `a(0)=18, a(1)=1, a(2)=4`
-/

namespace A239316.P2495200021898590981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [18, 1, 4] fun n a =>
  A284829 (a (n - 1) + 1).toNat

end

end A239316.P2495200021898590981

/-!
# A239319: Irregular triangular array: t(n,k) = number of times that the k-th condensed partition (in Mathematica order) of n occurs in the list of all the condensed partitions of n.

The programs for A239319, there is no canonical definition to state claims against.
-/

/-! ## A239319.P4102414603060054571

`A193330(A323237(n+1)+A000537(n))`
-/

namespace A239319.P4102414603060054571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193330 (A323237 (n + 1) + A000537 n).toNat

end

end A239319.P4102414603060054571

/-! ## A239319.P17267057093255848163

`A138060(A321710(n+1))`
-/

namespace A239319.P17267057093255848163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138060 (A321710 (n + 1)).toNat

end

end A239319.P17267057093255848163

/-! ## A239319.P12666021956716576697

`A001222(A276838(n)+A001462(3*n+1))`
-/

namespace A239319.P12666021956716576697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A276838 n + A001462 (3 * n + 1)).toNat

end

end A239319.P12666021956716576697

/-! ## A239319.P12974051737521986

`gcd(A088975(n)%A055086(2^(n+1)), A376033(2*n))`
-/

namespace A239319.P12974051737521986
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.tmod (A088975 n) (A055086 (2 ^ (n + 1)))) (A376033 (2 * n))

end

end A239319.P12974051737521986

/-!
# A239320: Ternary happy numbers.

The programs for A239320, the canonical program `A239320.P15770930766220237267` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239320 has offset 1).

The definition of A239320 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1988 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239320.P8706568743472733375

`lt[val(2+n, 2), A189718(A006287(n))]`
-/

namespace A239320.P8706568743472733375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 + n) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189718 (A006287 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A239320.P8706568743472733375

namespace A239320

/-- `lt[val(2+n, 2), A189718(A006287(n))]` -/
def P8706568743472733375.Spec : Prop :=
  ∀ n, (P8706568743472733375.a n : ℤ) = A239320 (n + 1)

end A239320

/-! ## A239320.P15770930766220237267

`eq[1, A006287(A006287(A006287(n)))]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A239320

/-- `eq[1, A006287(A006287(A006287(n)))]` -/
def P15770930766220237267.Spec : Prop :=
  ∀ n, (P15770930766220237267.a n : ℤ) = A239320 (n + 1)

theorem P15770930766220237267.correct : P15770930766220237267.Spec := by
  intro n
  simp only [A239320, Nat.add_sub_cancel]

end A239320

/-! ## A239320.P4189027158770908373

`lt[A059841(n), A189718(A006287(n))]`
-/

namespace A239320.P4189027158770908373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189718 (A006287 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239320.P4189027158770908373

namespace A239320

/-- `lt[A059841(n), A189718(A006287(n))]` -/
def P4189027158770908373.Spec : Prop :=
  ∀ n, (P4189027158770908373.a n : ℤ) = A239320 (n + 1)

end A239320

/-! ## A239320.P13948938791890952156

`eq[n%2, A292436(A206424(n))]`
-/

namespace A239320.P13948938791890952156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292436 (A206424 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A239320.P13948938791890952156

namespace A239320

/-- `eq[n%2, A292436(A206424(n))]` -/
def P13948938791890952156.Spec : Prop :=
  ∀ n, (P13948938791890952156.a n : ℤ) = A239320 (n + 1)

end A239320

/-! ## A239320.P14076165550965470453

`eq[A000035(n), A292436(A206424(n))]`
-/

namespace A239320.P14076165550965470453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292436 (A206424 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239320.P14076165550965470453

namespace A239320

/-- `eq[A000035(n), A292436(A206424(n))]` -/
def P14076165550965470453.Spec : Prop :=
  ∀ n, (P14076165550965470453.a n : ℤ) = A239320 (n + 1)

end A239320

/-! ## A239320.P14106383229201112055

`lt[A292436(A206424(n))+A033999(n), 1]`
-/

namespace A239320.P14106383229201112055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292436 (A206424 n).toNat + A033999 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A239320.P14106383229201112055

namespace A239320

/-- `lt[A292436(A206424(n))+A033999(n), 1]` -/
def P14106383229201112055.Spec : Prop :=
  ∀ n, (P14106383229201112055.a n : ℤ) = A239320 (n + 1)

end A239320

/-! ## A239320.P1180432617519648223

`eq[A292436(A206424(n))+1, A020639(n+1)]`
-/

namespace A239320.P1180432617519648223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292436 (A206424 n).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239320.P1180432617519648223

namespace A239320

/-- `eq[A292436(A206424(n))+1, A020639(n+1)]` -/
def P1180432617519648223.Spec : Prop :=
  ∀ n, (P1180432617519648223.a n : ℤ) = A239320 (n + 1)

end A239320

/-!
# A239321: Numbers n such that n - k! is never prime; or A175940(n) = 0.

The programs for A239321, there is no canonical definition to state claims against.
-/

/-! ## A239321.P14209146005754971900

`eq[0, A241424(n+1)]+1`
-/

namespace A239321.P14209146005754971900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241424 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A239321.P14209146005754971900

/-! ## A239321.P17175641647448602687

`lt[A175940(n+1), 1]+1`
-/

namespace A239321.P17175641647448602687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175940 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A239321.P17175641647448602687

/-! ## A239321.P891314108138333098

`eq[1, a(A245715(n))-1]` with `a(0)=2`
-/

namespace A239321.P891314108138333098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (A245715 n).toNat - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A239321.P891314108138333098

/-! ## A239321.P7954321757118646137

`eq[1, A245715(n+1)+1]+1`
-/

namespace A239321.P7954321757118646137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245715 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A239321.P7954321757118646137

/-! ## A239321.P13016752577515203634

`eq[1, A080791(a(A245715(n)))]` with `a(0)=2`
-/

namespace A239321.P13016752577515203634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A080791 (f2 (A245715 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A239321.P13016752577515203634

/-! ## A239321.P10901370107168511445

`eq[6, A361689(a(A245715(n)))]` with `a(0)=4`
-/

namespace A239321.P10901370107168511445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A361689 (f2 (A245715 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A239321.P10901370107168511445

/-! ## A239321.P1289406606686627379

`record[n+1-A018252(n+1)*A245715(n+1)]`
-/

namespace A239321.P1289406606686627379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A018252 (n + 1) * A245715 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239321.P1289406606686627379

/-! ## A239321.P7562834281058813505

`eq[A000007(n), A175940(A000007(n)+n)]`
-/

namespace A239321.P7562834281058813505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175940 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239321.P7562834281058813505

/-!
# A239322: Interleave (-1)^n*(A000182(n+1) - A000364(n)), -A028296(n+1).

The programs for A239322, there is no canonical definition to state claims against.
-/

/-! ## A239322.P3552729557792801179

`Δ[A163982(n)]-A155585(n)`
-/

namespace A239322.P3552729557792801179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163982 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A155585 n

end

end A239322.P3552729557792801179

/-! ## A239322.P5366372484199011767

`Δ[A342161(n)]-A155585(n)`
-/

namespace A239322.P5366372484199011767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342161 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A155585 n

end

end A239322.P5366372484199011767

/-! ## A239322.P3158894679175232826

`A163982(n+1)+A122045(n)`
-/

namespace A239322.P3158894679175232826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163982 (n + 1) + A122045 n

end

end A239322.P3158894679175232826

/-! ## A239322.P3695811741972927117

`A240560(n)-A122045(n+1)`
-/

namespace A239322.P3695811741972927117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240560 n - A122045 (n + 1)

end

end A239322.P3695811741972927117

/-! ## A239322.P3907296183128274764

`A241209(n)-A155585(n+1)`
-/

namespace A239322.P3907296183128274764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241209 n - A155585 (n + 1)

end

end A239322.P3907296183128274764

/-!
# A239323: Semiprimes of the form (2^n + 1)*(2^n - n + 1).

The programs for A239323, there is no canonical definition to state claims against.
-/

/-! ## A239323.P2376757638827602032

`(A038081(n)+1)*A004249(n)`
-/

namespace A239323.P2376757638827602032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A038081 n + 1) * A004249 n

end

end A239323.P2376757638827602032

/-!
# A239324: Partial sums of A090431.

The programs for A239324, the canonical program `A239324.P18438988059213314958` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239324 has offset 0).

The definition of A239324 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239324.P15740495927238953523

`∑[∑{digits}[n, #]]-A051351(n)`
-/

namespace A239324.P15740495927238953523
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A051351 n

end

end A239324.P15740495927238953523

namespace A239324

/-- `∑[∑{digits}[n, #]]-A051351(n)` -/
def P15740495927238953523.Spec : Prop :=
  ∀ n, P15740495927238953523.a n = A239324 n

end A239324

/-! ## A239324.P18438988059213314958

`A090431(n)+a(n-1)` with `a(0)=0`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A239324

/-- `A090431(n)+a(n-1)` -/
def P18438988059213314958.Spec : Prop :=
  ∀ n, P18438988059213314958.a n = A239324 n

theorem P18438988059213314958.correct : P18438988059213314958.Spec := by
  intro n
  simp only [A239324]

end A239324

/-! ## A239324.P887968187536963398

`A037123(n)-A051351(n)`
-/

namespace A239324.P887968187536963398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037123 n - A051351 n

end

end A239324.P887968187536963398

namespace A239324

/-- `A037123(n)-A051351(n)` -/
def P887968187536963398.Spec : Prop :=
  ∀ n, P887968187536963398.a n = A239324 n

end A239324

/-! ## A239324.P14641537756068245618

`∑[A090431(A028310(n))]+1`
-/

namespace A239324.P14641537756068245618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090431 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A239324.P14641537756068245618

namespace A239324

/-- `∑[A090431(A028310(n))]+1` -/
def P14641537756068245618.Spec : Prop :=
  ∀ n, P14641537756068245618.a n = A239324 n

end A239324

/-! ## A239324.P7463675712155724218

`∑[A007953(n)]-A051351(n)`
-/

namespace A239324.P7463675712155724218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A051351 n

end

end A239324.P7463675712155724218

namespace A239324

/-- `∑[A007953(n)]-A051351(n)` -/
def P7463675712155724218.Spec : Prop :=
  ∀ n, P7463675712155724218.a n = A239324 n

end A239324

/-! ## A239324.P11265672351824826394

`∑[A062028(n)-n]-A051351(n)`
-/

namespace A239324.P11265672351824826394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A051351 n

end

end A239324.P11265672351824826394

namespace A239324

/-- `∑[A062028(n)-n]-A051351(n)` -/
def P11265672351824826394.Spec : Prop :=
  ∀ n, P11265672351824826394.a n = A239324 n

end A239324

/-! ## A239324.P8310500522510131347

`∑[A090431(n+1)]-A090431(n+1)`
-/

namespace A239324.P8310500522510131347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090431 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A090431 (n + 1)

end

end A239324.P8310500522510131347

namespace A239324

/-- `∑[A090431(n+1)]-A090431(n+1)` -/
def P8310500522510131347.Spec : Prop :=
  ∀ n, P8310500522510131347.a n = A239324 n

end A239324

/-! ## A239324.P13993411989739027192

`A007605(n+1)+∑[A007953(n)-A007605(n+1)]`
-/

namespace A239324.P13993411989739027192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n - A007605 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007605 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239324.P13993411989739027192

namespace A239324

/-- `A007605(n+1)+∑[A007953(n)-A007605(n+1)]` -/
def P13993411989739027192.Spec : Prop :=
  ∀ n, P13993411989739027192.a n = A239324 n

end A239324

/-! ## A239324.P9169027616137863292

`A037123(n)-A067112(A068670(n))`
-/

namespace A239324.P9169027616137863292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037123 n - A067112 (A068670 n).toNat

end

end A239324.P9169027616137863292

namespace A239324

/-- `A037123(n)-A067112(A068670(n))` -/
def P9169027616137863292.Spec : Prop :=
  ∀ n, P9169027616137863292.a n = A239324 n

end A239324

/-! ## A239324.P13592603429466028971

`∑[A007953(n)-A118503(A008578(n+1))]`
-/

namespace A239324.P13592603429466028971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n - A118503 (A008578 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239324.P13592603429466028971

namespace A239324

/-- `∑[A007953(n)-A118503(A008578(n+1))]` -/
def P13592603429466028971.Spec : Prop :=
  ∀ n, P13592603429466028971.a n = A239324 n

end A239324

/-! ## A239324.P10950752385003004084

`∑[A007953(n)-A007953(A182986(n+1))]`
-/

namespace A239324.P10950752385003004084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n - A007953 (A182986 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239324.P10950752385003004084

namespace A239324

/-- `∑[A007953(n)-A007953(A182986(n+1))]` -/
def P10950752385003004084.Spec : Prop :=
  ∀ n, P10950752385003004084.a n = A239324 n

end A239324

/-!
# A239325: a(n) = 6*n^2 + 8*n + 1.

The programs for A239325, the canonical program `A239325.P6773887657320007265` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239325 has offset 0).

The definition of A239325 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*n²+8*n+1` (program `A239325.P6773887657320007265`, by `A239325.P6773887657320007265.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A239325.P15054654684086608040

`ogf((1+12x-x^2)/(1-3x+3x^2-x^3))`
-/

namespace A239325.P15054654684086608040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 12, -1] [1, -3, 3, -1] n

end

end A239325.P15054654684086608040

namespace A239325

/-- `ogf((1+12x-x^2)/(1-3x+3x^2-x^3))` -/
def P15054654684086608040.Spec : Prop :=
  ∀ n, P15054654684086608040.a n = A239325 n

/-- Found by the tactic `generating_function`. -/
theorem P15054654684086608040.correct : P15054654684086608040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239325, Nat.add_sub_cancel, A239325.P15054654684086608040.a, A239325.P6773887657320007265.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A239325

/-! ## A239325.P6773887657320007265

`6*n²+8*n+1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239325

/-- `6*n²+8*n+1` -/
def P6773887657320007265.Spec : Prop :=
  ∀ n, (P6773887657320007265.a n : ℤ) = A239325 n

theorem P6773887657320007265.correct : P6773887657320007265.Spec := by
  intro n
  simp only [A239325]

end A239325

/-! ## A239325.P7196969915609905192

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=15, a(2)=41`
-/

namespace A239325.P7196969915609905192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15, 41] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A239325.P7196969915609905192

namespace A239325

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P7196969915609905192.Spec : Prop :=
  ∀ n, P7196969915609905192.a n = A239325 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7196969915609905192.correct : P7196969915609905192.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A239325, Nat.add_sub_cancel, A239325.P7196969915609905192.a, A239325.P6773887657320007265.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A239325, Nat.add_sub_cancel, A239325.P7196969915609905192.a, A239325.P6773887657320007265.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A239325

/-! ## A239325.P5914073584159815717

`(A069133(n+1)+A100536(n+1)-A000290(n))/2`
-/

namespace A239325.P5914073584159815717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069133 (n + 1) + A100536 (n + 1) - A000290 n : ℚ) / 2

end

end A239325.P5914073584159815717

namespace A239325

/-- `(A069133(n+1)+A100536(n+1)-A000290(n))/2` -/
def P5914073584159815717.Spec : Prop :=
  ∀ n, P5914073584159815717.a n = (A239325 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5914073584159815717.correct : P5914073584159815717.Spec := by
  intro n
  simp only [A239325, Nat.add_sub_cancel, A239325.P5914073584159815717.a, A239325.P6773887657320007265.a, A000290, A000290.P12206242496348924484.a, A069133, A069133.P3665318833525431429.a, A100536, A100536.P12167223128897193754.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239325

/-! ## A239325.P16155547341683460935

`∑[or(2, 12*n)]-1`
-/

namespace A239325.P16155547341683460935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (12 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A239325.P16155547341683460935

namespace A239325

/-- `∑[or(2, 12*n)]-1` -/
def P16155547341683460935.Spec : Prop :=
  ∀ n, P16155547341683460935.a n = A239325 n

end A239325

/-! ## A239325.P11517904622023595315

`∑[xor(2, 12*n)]-1`
-/

namespace A239325.P11517904622023595315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (12 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A239325.P11517904622023595315

namespace A239325

/-- `∑[xor(2, 12*n)]-1` -/
def P11517904622023595315.Spec : Prop :=
  ∀ n, P11517904622023595315.a n = A239325 n

end A239325

/-! ## A239325.P8424083847627164855

`∑[a(n-1)+12]` with `a(0)=1, a(1)=14`
-/

namespace A239325.P8424083847627164855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 14] fun n f1 =>
  f1 (n - 1) + 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239325.P8424083847627164855

namespace A239325

/-- `∑[a(n-1)+12]` -/
def P8424083847627164855.Spec : Prop :=
  ∀ n, (P8424083847627164855.a n : ℤ) = A239325 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8424083847627164855.correct : P8424083847627164855.Spec := by
  sequence_tactic Tactics.keepers_merged [A239325] [A239325.P8424083847627164855.f1, A239325.P8424083847627164855.a, A239325.P6773887657320007265.a] []

end A239325

/-! ## A239325.P14877475413373138614

`Δ[lcm(n², Δ[n²])]-2`
-/

namespace A239325.P14877475413373138614
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n ^ 2 : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 2

end

end A239325.P14877475413373138614

namespace A239325

/-- `Δ[lcm(n², Δ[n²])]-2` -/
def P14877475413373138614.Spec : Prop :=
  ∀ n, P14877475413373138614.a n = A239325 n

end A239325

/-! ## A239325.P710924162706920853

`12*n+2+a(n-1)` with `a(0)=1`
-/

namespace A239325.P710924162706920853
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  12 * n + 2 + a (n - 1)

end

end A239325.P710924162706920853

namespace A239325

/-- `12*n+2+a(n-1)` -/
def P710924162706920853.Spec : Prop :=
  ∀ n, (P710924162706920853.a n : ℤ) = A239325 n

/-- Found by the tactic `induction_first_order`. -/
theorem P710924162706920853.correct : P710924162706920853.Spec := by
  intro n
  induction n with
  | zero => simp [A239325, A239325.P710924162706920853.a, A239325.P6773887657320007265.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A239325, Nat.add_sub_cancel, A239325.P710924162706920853.a, A239325.P6773887657320007265.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A239325

/-! ## A239325.P6092277365535568579

`abs(3*lcm(2*n+1, n+1)-(n+2))`
-/

namespace A239325.P6092277365535568579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * Nat.lcm (2 * n + 1) (n + 1) : ℤ) - (n + 2 : ℤ)|

end

end A239325.P6092277365535568579

namespace A239325

/-- `abs(3*lcm(2*n+1, n+1)-(n+2))` -/
def P6092277365535568579.Spec : Prop :=
  ∀ n, P6092277365535568579.a n = A239325 n

end A239325

/-! ## A239325.P403339955626902184

`or(1, Δ[(2*n+1)*(n+1)*(n-1)])`
-/

namespace A239325.P403339955626902184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((n + 1 : ℤ) * ((n : ℤ) - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (n + 1) - f1 n)

end

end A239325.P403339955626902184

namespace A239325

/-- `or(1, Δ[(2*n+1)*(n+1)*(n-1)])` -/
def P403339955626902184.Spec : Prop :=
  ∀ n, P403339955626902184.a n = A239325 n

end A239325

/-! ## A239325.P12705739854889841528

`(3*sinh(log(2*n+1))+1)*(2*n+1)`
-/

namespace A239325.P12705739854889841528
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 * Real.sinh (Real.log (2 * n + 1 : ℝ)) + 1) * (2 * n + 1 : ℝ)

end

end A239325.P12705739854889841528

namespace A239325

/-- `(3*sinh(log(2*n+1))+1)*(2*n+1)` -/
def P12705739854889841528.Spec : Prop :=
  ∀ n, P12705739854889841528.a n = (A239325 n : ℝ)

end A239325

/-! ## A239325.P10510381468911971119

`Δ[n*(A014105(n)-2)]`
-/

namespace A239325.P10510381468911971119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A014105 n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239325.P10510381468911971119

namespace A239325

/-- `Δ[n*(A014105(n)-2)]` -/
def P10510381468911971119.Spec : Prop :=
  ∀ n, P10510381468911971119.a n = A239325 n

/-- Found by the tactic `unfold_references`. -/
theorem P10510381468911971119.correct : P10510381468911971119.Spec := by
  intro n
  simp only [A239325, Nat.add_sub_cancel, A239325.P10510381468911971119.f1, A239325.P10510381468911971119.a, A239325.P6773887657320007265.a, A014105, A014105.P182524374866796289.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239325

/-! ## A239325.P13283709931354520720

`(A016921(n)+n/(n+1))*(n+1)`
-/

namespace A239325.P13283709931354520720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A016921 n : ℚ) + (n : ℚ) / (n + 1 : ℚ)) * (n + 1 : ℚ)

end

end A239325.P13283709931354520720

namespace A239325

/-- `(A016921(n)+n/(n+1))*(n+1)` -/
def P13283709931354520720.Spec : Prop :=
  ∀ n, P13283709931354520720.a n = (A239325 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13283709931354520720.correct : P13283709931354520720.Spec := by
  intro n
  simp only [A239325, Nat.add_sub_cancel, A239325.P13283709931354520720.a, A239325.P6773887657320007265.a, A016921, A016921.P18318603358862595186.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239325

/-! ## A239325.P10873510384365049229

`A016958(n)%A126587(n+1)`
-/

namespace A239325.P10873510384365049229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016958 n) (A126587 (n + 1))

end

end A239325.P10873510384365049229

namespace A239325

/-- `A016958(n)%A126587(n+1)` -/
def P10873510384365049229.Spec : Prop :=
  ∀ n, P10873510384365049229.a n = A239325 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10873510384365049229.correct : P10873510384365049229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239325] [A239325.P10873510384365049229.a, A239325.P6773887657320007265.a] [A016958, A016958.P743767780414774553.a, A126587, A126587.P3273504862915625129.a]

end A239325

/-! ## A239325.P6477632850980715286

`A158634(n+1)%A055437(n+1)`
-/

namespace A239325.P6477632850980715286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158634 (n + 1)) (A055437 (n + 1))

end

end A239325.P6477632850980715286

namespace A239325

/-- `A158634(n+1)%A055437(n+1)` -/
def P6477632850980715286.Spec : Prop :=
  ∀ n, P6477632850980715286.a n = A239325 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6477632850980715286.correct : P6477632850980715286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239325] [A239325.P6477632850980715286.a, A239325.P6773887657320007265.a] [A055437, A055437.P16755880590362993193.a, A158634, A158634.P9290045921821941468.a]

end A239325

/-! ## A239325.P16930227585857956096

`A158658(n+1)%A154377(n+1)`
-/

namespace A239325.P16930227585857956096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158658 (n + 1)) (A154377 (n + 1))

end

end A239325.P16930227585857956096

namespace A239325

/-- `A158658(n+1)%A154377(n+1)` -/
def P16930227585857956096.Spec : Prop :=
  ∀ n, P16930227585857956096.a n = A239325 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16930227585857956096.correct : P16930227585857956096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239325] [A239325.P16930227585857956096.a, A239325.P6773887657320007265.a] [A154377, A154377.P10400423215406257665.a, A158658, A158658.P6133891185110326415.a]

end A239325

/-! ## A239325.P11479996695203644893

`A158626(n+1)%A154517(n+1)`
-/

namespace A239325.P11479996695203644893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158626 (n + 1)) (A154517 (n + 1))

end

end A239325.P11479996695203644893

namespace A239325

/-- `A158626(n+1)%A154517(n+1)` -/
def P11479996695203644893.Spec : Prop :=
  ∀ n, P11479996695203644893.a n = A239325 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11479996695203644893.correct : P11479996695203644893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239325] [A239325.P11479996695203644893.a, A239325.P6773887657320007265.a] [A154517, A154517.P15464551116636173993.a, A158626, A158626.P2926879302269881387.a]

end A239325

/-! ## A239325.P9357081021384758687

`A158736(n+1)%A157474(n+1)`
-/

namespace A239325.P9357081021384758687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158736 (n + 1)) (A157474 (n + 1))

end

end A239325.P9357081021384758687

namespace A239325

/-- `A158736(n+1)%A157474(n+1)` -/
def P9357081021384758687.Spec : Prop :=
  ∀ n, P9357081021384758687.a n = A239325 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9357081021384758687.correct : P9357081021384758687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239325] [A239325.P9357081021384758687.a, A239325.P6773887657320007265.a] [A157474, A157474.P9009052472332458401.a, A158736, A158736.P1921437562563384827.a]

end A239325

/-! ## A239325.P14069406583251667315

`A158596(n+1)%A158056(n+1)`
-/

namespace A239325.P14069406583251667315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158596 (n + 1)) (A158056 (n + 1))

end

end A239325.P14069406583251667315

namespace A239325

/-- `A158596(n+1)%A158056(n+1)` -/
def P14069406583251667315.Spec : Prop :=
  ∀ n, P14069406583251667315.a n = A239325 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14069406583251667315.correct : P14069406583251667315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239325] [A239325.P14069406583251667315.a, A239325.P6773887657320007265.a] [A158056, A158056.P16840013752449040690.a, A158596, A158596.P944518473653823919.a]

end A239325

/-!
# A239326: Numbers k such that k^2 +/ - (k-1) and (k-1)*k^2 +/ - 1 are all primes.

The programs for A239326, there is no canonical definition to state claims against.
-/

/-! ## A239326.P12659328976972408288

`∩[A111503(n+1), A137446(n+1)]`
-/

namespace A239326.P12659328976972408288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111503 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239326.P12659328976972408288

/-! ## A239326.P11832728117447585755

`∩[A239115(n+1), A239135(n+1)]`
-/

namespace A239326.P11832728117447585755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239135 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239326.P11832728117447585755

/-! ## A239326.P11087401445316088443

`A276555(∑[2^A259630(n+1)])+A001523(n+1)`
-/

namespace A239326.P11087401445316088443
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A259630 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276555 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat + A001523 (n + 1)

end

end A239326.P11087401445316088443

/-!
# A239328: Number of primes p < n with pi(p*n) - pi((p-1)n) prime, where pi(x) denotes the number of primes not exceeding x.

The programs for A239328, there is no canonical definition to state claims against.
-/

/-! ## A239328.P8285088279615425899

`A280522(lcm(A068912(n), A274391(n)))`
-/

namespace A239328.P8285088279615425899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280522 (Int.lcm (A068912 n) (A274391 n))

end

end A239328.P8285088279615425899

/-!
# A239329: The number of NE partitions of n (see Comments).

The programs for A239329, there is no canonical definition to state claims against.
-/

/-! ## A239329.P1694693247690506790

`A238495(n+1)+A055641(A003945(n))`
-/

namespace A239329.P1694693247690506790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238495 (n + 1) + A055641 (A003945 n).toNat

end

end A239329.P1694693247690506790

/-! ## A239329.P16110753808725496610

`or(A151755(A000096(n)), A238495(n+1))`
-/

namespace A239329.P16110753808725496610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A151755 (A000096 n).toNat) (A238495 (n + 1))

end

end A239329.P16110753808725496610

/-! ## A239329.P3003782568129242424

`or(A005171(A190360(n)), A238495(n+1))`
-/

namespace A239329.P3003782568129242424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A005171 (A190360 n).toNat) (A238495 (n + 1))

end

end A239329.P3003782568129242424

/-! ## A239329.P4023293702370114798

`or(A238469(A282106(n)), A238495(n+1))`
-/

namespace A239329.P4023293702370114798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A238469 (A282106 n).toNat) (A238495 (n + 1))

end

end A239329.P4023293702370114798

/-! ## A239329.P9343402060835081985

`or(A178798(A341914(n)), A238495(n+1))`
-/

namespace A239329.P9343402060835081985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A178798 (A341914 (n + 55)).toNat) (A238495 (n + 1))

end

end A239329.P9343402060835081985

/-!
# A239331: Square array, read by antidiagonals: column k has g.f. (1+(k-1)*x)^2/(1-x)^3.

The programs for A239331, there is no canonical definition to state claims against.
-/

/-! ## A239331.P18039029824777812993

`1+(row(n)-col(n))*col(n)*(4+(row(n)-col(n))*(col(n)-1))/2`
-/

namespace A239331.P18039029824777812993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) * (4 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * ((SequenceMachineLib.triCol n : ℤ) - 1)) : ℚ) / 2

end

end A239331.P18039029824777812993

/-! ## A239331.P12431609199375420678

`A080853(n)+A004247(n)`
-/

namespace A239331.P12431609199375420678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080853 n + A004247 n

end

end A239331.P12431609199375420678

/-! ## A239331.P9914721618407750713

`A080853(n)+log2(A117401(n))`
-/

namespace A239331.P9914721618407750713
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A080853 n : ℝ) + Real.logb 2 (A117401 n : ℝ)

end

end A239331.P9914721618407750713

/-! ## A239331.P13408374938435508496

`A080853(n)+row(A285192(n))`
-/

namespace A239331.P13408374938435508496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080853 n + (SequenceMachineLib.triRow (A285192 n).toNat : ℤ)

end

end A239331.P13408374938435508496

/-! ## A239331.P12141631664626357174

`A077028(n)+A080853(n)-1`
-/

namespace A239331.P12141631664626357174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + (A080853 n - 1)

end

end A239331.P12141631664626357174

/-! ## A239331.P4535836446727077920

`A080853(n)+1-A176270(n)`
-/

namespace A239331.P4535836446727077920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080853 n + (1 - A176270 n)

end

end A239331.P4535836446727077920

/-! ## A239331.P563867002149146092

`A004247(n)+(C(comp[C(n, 2)]-n, 2)-(n+1))*A139600(n)+1`
-/

namespace A239331.P563867002149146092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004247 n + (((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ)) * A139600 n + 1)

end

end A239331.P563867002149146092

/-! ## A239331.P2116014531811542587

`A080853(n)+A002837(A077028(n))`
-/

namespace A239331.P2116014531811542587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080853 n + A002837 (A077028 n).toNat

end

end A239331.P2116014531811542587

/-! ## A239331.P577468776239825014

`A000463(A082110(n))-A062707(n)`
-/

namespace A239331.P577468776239825014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A082110 n).toNat - A062707 n

end

end A239331.P577468776239825014

/-! ## A239331.P9309829942423635042

`A034856(A077028(n))-A062707(n)`
-/

namespace A239331.P9309829942423635042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034856 (A077028 n).toNat - A062707 n

end

end A239331.P9309829942423635042

/-!
# A239332: Number of n X n 0..3 arrays with no element equal to one plus the sum of elements to its left or three plus the sum of the elements above it, modulo 4.

The programs for A239332, there is no canonical definition to state claims against.
-/

/-! ## A239332.P8182163522070241319

`A239340(∑[4*n]+1)`
-/

namespace A239332.P8182163522070241319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A239332.P8182163522070241319

/-! ## A239332.P12109682123988039367

`record[gcd(A114327(n), A239340(n+1))]`
-/

namespace A239332.P12109682123988039367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A239340 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239332.P12109682123988039367

/-!
# A239333: Number of n X 1 0..3 arrays with no element equal to one plus the sum of elements to its left or three plus the sum of elements above it, modulo 4.

The programs for A239333, the canonical program `A239333.P7440387068817124374` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239333 has offset 0).

The definition of A239333 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239333.P1649873496278751772

`ogf((1+x^2)/(1-2x-2x^3))`
-/

namespace A239333.P1649873496278751772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -2, 0, -2] n

end

end A239333.P1649873496278751772

namespace A239333

/-- `ogf((1+x^2)/(1-2x-2x^3))` -/
def P1649873496278751772.Spec : Prop :=
  ∀ n, P1649873496278751772.a n = A239333 n

/-- Found by the tactic `generating_function`. -/
theorem P1649873496278751772.correct : P1649873496278751772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239333, Nat.add_sub_cancel, A239333.P1649873496278751772.a, A239333.P7440387068817124374.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A239333

/-! ## A239333.P7440387068817124374

`2*a(n-1)+2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239333

/-- `2*a(n-1)+2*a(n-3)` -/
def P7440387068817124374.Spec : Prop :=
  ∀ n, (P7440387068817124374.a n : ℤ) = A239333 n

theorem P7440387068817124374.correct : P7440387068817124374.Spec := by
  intro n
  simp only [A239333]

end A239333

/-! ## A239333.P7160372446750456243

`2*(a(n-1)+a(n-3))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A239333.P7160372446750456243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  2 * (a (n - 1) + a (n - 3))

end

end A239333.P7160372446750456243

namespace A239333

/-- `2*(a(n-1)+a(n-3))` -/
def P7160372446750456243.Spec : Prop :=
  ∀ n, (P7160372446750456243.a n : ℤ) = A239333 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7160372446750456243.correct : P7160372446750456243.Spec := by
  intro n
  simp only [A239333, Nat.add_sub_cancel, A239333.P7160372446750456243.a, A239333.P7440387068817124374.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A239333

/-! ## A239333.P6841784484524305721

`a(n-1)+a(n-3)+a(n-1)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A239333.P6841784484524305721
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) + (a (n - 3) + (a (n - 1) + a (n - 3)))

end

end A239333.P6841784484524305721

namespace A239333

/-- `a(n-1)+a(n-3)+a(n-1)+a(n-3)` -/
def P6841784484524305721.Spec : Prop :=
  ∀ n, (P6841784484524305721.a n : ℤ) = A239333 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6841784484524305721.correct : P6841784484524305721.Spec := by
  intro n
  simp only [A239333, Nat.add_sub_cancel, A239333.P6841784484524305721.a, A239333.P7440387068817124374.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A239333

/-! ## A239333.P9152465695834205854

`A239040(n-1)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A239333.P9152465695834205854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A239040 (n - 1) + a (n - 1)

end

end A239333.P9152465695834205854

namespace A239333

/-- `A239040(n-1)+a(n-1)` -/
def P9152465695834205854.Spec : Prop :=
  ∀ n, P9152465695834205854.a n = A239333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9152465695834205854.correct : P9152465695834205854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239333] [A239333.P9152465695834205854.a, A239333.P7440387068817124374.a] [A239040, A239040.P12123050277820941157.a]

end A239333

/-! ## A239333.P14041079879594890230

`A052912(n+1)/2`
-/

namespace A239333.P14041079879594890230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052912 (n + 1) : ℚ) / 2

end

end A239333.P14041079879594890230

namespace A239333

/-- `A052912(n+1)/2` -/
def P14041079879594890230.Spec : Prop :=
  ∀ n, P14041079879594890230.a n = (A239333 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14041079879594890230.correct : P14041079879594890230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239333] [A239333.P14041079879594890230.a, A239333.P7440387068817124374.a] [A052912, A052912.P3655550449553510719.a]

end A239333

/-! ## A239333.P12657333057809900418

`(∑[A077999(n+1)]+1)/2`
-/

namespace A239333.P12657333057809900418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077999 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A239333.P12657333057809900418

namespace A239333

/-- `(∑[A077999(n+1)]+1)/2` -/
def P12657333057809900418.Spec : Prop :=
  ∀ n, P12657333057809900418.a n = (A239333 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12657333057809900418.correct : P12657333057809900418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239333] [A239333.P12657333057809900418.f1, A239333.P12657333057809900418.a, A239333.P7440387068817124374.a] [A077999, A077999.P5569483175579266823.a]

end A239333

/-! ## A239333.P4791984550177332711

`Δ[A077851(n)/2]`
-/

namespace A239333.P4791984550177332711
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077851 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239333.P4791984550177332711

namespace A239333

/-- `Δ[A077851(n)/2]` -/
def P4791984550177332711.Spec : Prop :=
  ∀ n, P4791984550177332711.a n = (A239333 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4791984550177332711.correct : P4791984550177332711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239333] [A239333.P4791984550177332711.f1, A239333.P4791984550177332711.a, A239333.P7440387068817124374.a] [A077851, A077851.P859344082722273856.a]

end A239333

/-! ## A239333.P13510842134867867932

`Δ[∑[A052912(n)]/2]`
-/

namespace A239333.P13510842134867867932
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052912 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239333.P13510842134867867932

namespace A239333

/-- `Δ[∑[A052912(n)]/2]` -/
def P13510842134867867932.Spec : Prop :=
  ∀ n, P13510842134867867932.a n = (A239333 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13510842134867867932.correct : P13510842134867867932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239333] [A239333.P13510842134867867932.f2, A239333.P13510842134867867932.f1, A239333.P13510842134867867932.a, A239333.P7440387068817124374.a] [A052912, A052912.P3655550449553510719.a]

end A239333

/-! ## A239333.P16273510207857115826

`∑{#}[n, (-1)^(n-#)*C(n, #)*A291337(#)]`
-/

namespace A239333.P16273510207857115826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A291337 k : ℚ)

end

end A239333.P16273510207857115826

namespace A239333

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A291337(#)]` -/
def P16273510207857115826.Spec : Prop :=
  ∀ n, P16273510207857115826.a n = (A239333 n : ℚ)

end A239333

/-!
# A239334: Number of nX2 0..3 arrays with no element equal to one plus the sum of elements to its left or three plus the sum of elements above it, modulo 4.

The programs for A239334, there is no canonical definition to state claims against.
-/

/-! ## A239334.P8952794762097183956

`A239340(∑[n+1]+2)`
-/

namespace A239334.P8952794762097183956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A239334.P8952794762097183956

/-! ## A239334.P12837813820783047068

`record[gcd(A002262(n), A239340(n+2))]`
-/

namespace A239334.P12837813820783047068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A239340 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239334.P12837813820783047068

/-! ## A239334.P5613898770319672313

`record[A239340(A101881(n)+1)]`
-/

namespace A239334.P5613898770319672313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (A101881 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239334.P5613898770319672313

/-!
# A239335: Number of nX3 0..3 arrays with no element equal to one plus the sum of elements to its left or three plus the sum of elements above it, modulo 4.

The programs for A239335, there is no canonical definition to state claims against.
-/

/-! ## A239335.P16802888295362197036

`A239340(∑[n+2]+4)`
-/

namespace A239335.P16802888295362197036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A239335.P16802888295362197036

/-!
# A239336: Number of nX4 0..3 arrays with no element equal to one plus the sum of elements to its left or three plus the sum of elements above it, modulo 4.

The programs for A239336, there is no canonical definition to state claims against.
-/

/-! ## A239336.P8092676972439739110

`A239340(A374004(n+1))`
-/

namespace A239336.P8092676972439739110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (A374004 (n + 1)).toNat

end

end A239336.P8092676972439739110

/-! ## A239336.P8141761563592195618

`A239340(A141214(n+1))`
-/

namespace A239336.P8141761563592195618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (A141214 (n + 1)).toNat

end

end A239336.P8141761563592195618

/-!
# A239337: Number of nX5 0..3 arrays with no element equal to one plus the sum of elements to its left or three plus the sum of elements above it, modulo 4.

The programs for A239337, there is no canonical definition to state claims against.
-/

/-! ## A239337.P13726118966282260324

`A239340(A374005(n+1))`
-/

namespace A239337.P13726118966282260324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (A374005 (n + 1)).toNat

end

end A239337.P13726118966282260324

/-! ## A239337.P1778943939760567208

`A239340(Δ[A264443(n)])`
-/

namespace A239337.P1778943939760567208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (f1 (n + 1) - f1 n).toNat

end

end A239337.P1778943939760567208

/-!
# A239338: Number of nX6 0..3 arrays with no element equal to one plus the sum of elements to its left or three plus the sum of elements above it, modulo 4.

The programs for A239338, there is no canonical definition to state claims against.
-/

/-! ## A239338.P32902669771611066

`A239340(A374007(n+1))`
-/

namespace A239338.P32902669771611066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (A374007 (n + 1)).toNat

end

end A239338.P32902669771611066

/-!
# A239339: Number of nX7 0..3 arrays with no element equal to one plus the sum of elements to its left or three plus the sum of elements above it, modulo 4.

The programs for A239339, there is no canonical definition to state claims against.
-/

/-! ## A239339.P2728838352377696843

`A239340(A374008(n+1))`
-/

namespace A239339.P2728838352377696843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239340 (A374008 (n + 1)).toNat

end

end A239339.P2728838352377696843

/-!
# A239341: Decimal expansion of 7 + 2021/3003.

The programs for A239341, the canonical program `A239341.P3933526387513793533` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239341 has offset 1).

The definition of A239341 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239341.P3933526387513793533

`a(n-6)` with `a(0)=7, a(1)=6, a(2)=7, a(3)=2, a(4)=9, a(5)=9, a(6)=3`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239341

/-- `a(n-6)` -/
def P3933526387513793533.Spec : Prop :=
  ∀ n, (P3933526387513793533.a n : ℤ) = A239341 (n + 1)

theorem P3933526387513793533.correct : P3933526387513793533.Spec := by
  intro n
  simp only [A239341, Nat.add_sub_cancel]

end A239341

/-!
# A239342: Number of 1's in all compositions of n into odd parts.

The programs for A239342, the canonical program `A239342.P4179228539437932597` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239342 has offset 0).

The definition of A239342 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239342.P6358925720647592524

`ogf((x-2x^3+x^5)/(1-2x-x^2+2x^3+x^4))`
-/

namespace A239342.P6358925720647592524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -2, 0, 1] [1, -2, -1, 2, 1] n

end

end A239342.P6358925720647592524

namespace A239342

/-- `ogf((x-2x^3+x^5)/(1-2x-x^2+2x^3+x^4))` -/
def P6358925720647592524.Spec : Prop :=
  ∀ n, P6358925720647592524.a n = A239342 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6358925720647592524.correct : P6358925720647592524.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239342] [A239342.P6358925720647592524.a, A239342.P4179228539437932597.a] [A000045, A000045.P11838749114346432762.a]

end A239342

/-! ## A239342.P4179228539437932597

`a(n-1)+a(n-2)+A000045(n-2)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A239342

/-- `a(n-1)+a(n-2)+A000045(n-2)` -/
def P4179228539437932597.Spec : Prop :=
  ∀ n, P4179228539437932597.a n = A239342 n

theorem P4179228539437932597.correct : P4179228539437932597.Spec := by
  intro n
  simp only [A239342]

end A239342

/-! ## A239342.P12137032190675732138

`A029907(n)-A029907(A289207(n))`
-/

namespace A239342.P12137032190675732138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 n - A029907 (A289207 n).toNat

end

end A239342.P12137032190675732138

namespace A239342

/-- `A029907(n)-A029907(A289207(n))` -/
def P12137032190675732138.Spec : Prop :=
  ∀ n, P12137032190675732138.a n = A239342 n

end A239342

/-! ## A239342.P11604247735626913080

`A029907(n)-A029907(A233583(n+1)-2)`
-/

namespace A239342.P11604247735626913080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 n - A029907 (A233583 (n + 1) - 2).toNat

end

end A239342.P11604247735626913080

namespace A239342

/-- `A029907(n)-A029907(A233583(n+1)-2)` -/
def P11604247735626913080.Spec : Prop :=
  ∀ n, P11604247735626913080.a n = A239342 n

end A239342

/-! ## A239342.P804275808275265217

`Δ[A010049(n+1)-A163733(n+1)]`
-/

namespace A239342.P804275808275265217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 (n + 1) - A163733 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239342.P804275808275265217

namespace A239342

/-- `Δ[A010049(n+1)-A163733(n+1)]` -/
def P804275808275265217.Spec : Prop :=
  ∀ n, P804275808275265217.a n = A239342 n

end A239342

/-! ## A239342.P11998700711913049688

`A029907(n)-A271785(n)%A208354(n)`
-/

namespace A239342.P11998700711913049688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 n - Int.tmod (A271785 n) (A208354 n)

end

end A239342.P11998700711913049688

namespace A239342

/-- `A029907(n)-A271785(n)%A208354(n)` -/
def P11998700711913049688.Spec : Prop :=
  ∀ n, P11998700711913049688.a n = A239342 n

end A239342

/-! ## A239342.P13175772092561133136

`Δ[A023610(n)%A055244(n)]`
-/

namespace A239342.P13175772092561133136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023610 n) (A055244 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239342.P13175772092561133136

namespace A239342

/-- `Δ[A023610(n)%A055244(n)]` -/
def P13175772092561133136.Spec : Prop :=
  ∀ n, P13175772092561133136.a n = A239342 n

end A239342

/-! ## A239342.P17737354349007425545

`Δ[Δ[A140998(∑[n]+2)]]`
-/

namespace A239342.P17737354349007425545
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140998 (∑ j ∈ Finset.range (n + 1), f3 j + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239342.P17737354349007425545

namespace A239342

/-- `Δ[Δ[A140998(∑[n]+2)]]` -/
def P17737354349007425545.Spec : Prop :=
  ∀ n, P17737354349007425545.a n = A239342 n

end A239342

/-!
# A239345: Numbers n such that n^8+8 is prime.

The programs for A239345, there is no canonical definition to state claims against.
-/

/-! ## A239345.P14197864312241026016

`∩[A275913(n+1), A182632(n)]`
-/

namespace A239345.P14197864312241026016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275913 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182632 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239345.P14197864312241026016

/-!
# A239350: Superprimorials squared.

The programs for A239350, there is no canonical definition to state claims against.
-/

/-! ## A239350.P14801120927550147601

`∏[∏[eq[n, ∏{d}[n, #]]]²]`
-/

namespace A239350.P14801120927550147601
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f5 n), d

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = f4 j) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A239350.P14801120927550147601

/-! ## A239350.P7586092306933032912

`∏[∏[lt[∏{d}[n, #], n+1]]²]`
-/

namespace A239350.P7586092306933032912
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < f5 j) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A239350.P7586092306933032912

/-! ## A239350.P13536207219420044829

`A006939(n)²`
-/

namespace A239350.P13536207219420044829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006939 n ^ 2

end

end A239350.P13536207219420044829

/-! ## A239350.P17470782016970981373

`A332644(∑[n])²`
-/

namespace A239350.P17470782016970981373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332644 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A239350.P17470782016970981373

/-! ## A239350.P4800613789614260847

`∏[A002110(n)²]`
-/

namespace A239350.P4800613789614260847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A239350.P4800613789614260847

/-!
# A239352: van Heijst's upper bound on the number of squares inscribed by a real algebraic curve in R^2 of degree n, if the number is finite.

The programs for A239352, the canonical program `A239352.P15369118161266783106` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239352 has offset 0).

The definition of A239352 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239352.P15369118161266783106

`ogf((x^2+7x^3-2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239352

/-- `ogf((x^2+7x^3-2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P15369118161266783106.Spec : Prop :=
  ∀ n, P15369118161266783106.a n = A239352 n

theorem P15369118161266783106.correct : P15369118161266783106.Spec := by
  intro n
  simp only [A239352]

end A239352

/-! ## A239352.P8820931106045748250

`(n^4-5*n²+4*n)/4`
-/

namespace A239352.P8820931106045748250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 4 : ℤ) - (5 * n ^ 2 : ℤ) + (4 * n : ℤ) : ℚ) / 4

end

end A239352.P8820931106045748250

namespace A239352

/-- `(n^4-5*n²+4*n)/4` -/
def P8820931106045748250.Spec : Prop :=
  ∀ n, P8820931106045748250.a n = (A239352 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8820931106045748250.correct : P8820931106045748250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239352, Nat.add_sub_cancel, A239352.P8820931106045748250.a, A239352.P15369118161266783106.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A239352

/-! ## A239352.P92364851365545457

`(∑[n]-2)*C(n, 2)`
-/

namespace A239352.P92364851365545457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2) * (Nat.choose n 2 : ℤ)

end

end A239352.P92364851365545457

namespace A239352

/-- `(∑[n]-2)*C(n, 2)` -/
def P92364851365545457.Spec : Prop :=
  ∀ n, P92364851365545457.a n = A239352 n

/-- Found by the tactic `generating_function`. -/
theorem P92364851365545457.correct : P92364851365545457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239352, Nat.add_sub_cancel, A239352.P92364851365545457.f1, A239352.P92364851365545457.a, A239352.P15369118161266783106.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A239352

/-! ## A239352.P17557948701708704021

`C(n, 2)²+3*C(n, 3)`
-/

namespace A239352.P17557948701708704021
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2 + 3 * Nat.choose n 3

end

end A239352.P17557948701708704021

namespace A239352

/-- `C(n, 2)²+3*C(n, 3)` -/
def P17557948701708704021.Spec : Prop :=
  ∀ n, (P17557948701708704021.a n : ℤ) = A239352 n

/-- Found by the tactic `generating_function`. -/
theorem P17557948701708704021.correct : P17557948701708704021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239352, Nat.add_sub_cancel, A239352.P17557948701708704021.a, A239352.P15369118161266783106.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A239352

/-! ## A239352.P12185149567905567339

`C(n², 2)/2-n²+n`
-/

namespace A239352.P12185149567905567339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n ^ 2) 2 : ℚ) / 2 - (n ^ 2 : ℚ) + (n : ℚ)

end

end A239352.P12185149567905567339

namespace A239352

/-- `C(n², 2)/2-n²+n` -/
def P12185149567905567339.Spec : Prop :=
  ∀ n, P12185149567905567339.a n = (A239352 n : ℚ)

end A239352

/-! ## A239352.P12907875712775854273

`∑[∑[∑[6+a(n-1)]]]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=9`
-/

namespace A239352.P12907875712775854273
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 9] fun n f3 =>
  6 + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239352.P12907875712775854273

namespace A239352

/-- `∑[∑[∑[6+a(n-1)]]]` -/
def P12907875712775854273.Spec : Prop :=
  ∀ n, (P12907875712775854273.a n : ℤ) = A239352 n

end A239352

/-! ## A239352.P11853827285601229899

`C(n, 2)*C(n, 2)+3*C(n, 3)`
-/

namespace A239352.P11853827285601229899
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 * Nat.choose n 2 + 3 * Nat.choose n 3

end

end A239352.P11853827285601229899

namespace A239352

/-- `C(n, 2)*C(n, 2)+3*C(n, 3)` -/
def P11853827285601229899.Spec : Prop :=
  ∀ n, (P11853827285601229899.a n : ℤ) = A239352 n

/-- Found by the tactic `generating_function`. -/
theorem P11853827285601229899.correct : P11853827285601229899.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239352, Nat.add_sub_cancel, A239352.P11853827285601229899.a, A239352.P15369118161266783106.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A239352

/-! ## A239352.P1063325788325996902

`∑[n]²-A256857(n)`
-/

namespace A239352.P1063325788325996902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A256857 n

end

end A239352.P1063325788325996902

namespace A239352

/-- `∑[n]²-A256857(n)` -/
def P1063325788325996902.Spec : Prop :=
  ∀ n, P1063325788325996902.a n = A239352 n

end A239352

/-! ## A239352.P13054188229455219033

`A006011(n)+n-n²`
-/

namespace A239352.P13054188229455219033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006011 n + ((n : ℤ) - (n ^ 2 : ℤ))

end

end A239352.P13054188229455219033

namespace A239352

/-- `A006011(n)+n-n²` -/
def P13054188229455219033.Spec : Prop :=
  ∀ n, P13054188229455219033.a n = A239352 n

end A239352

/-! ## A239352.P7775793402469576241

`A352405(n+1)-2*n²`
-/

namespace A239352.P7775793402469576241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352405 (n + 1) - (2 * n ^ 2 : ℤ)

end

end A239352.P7775793402469576241

namespace A239352

/-- `A352405(n+1)-2*n²` -/
def P7775793402469576241.Spec : Prop :=
  ∀ n, P7775793402469576241.a n = A239352 n

end A239352

/-! ## A239352.P1548820287087659959

`∑[n]²-A002411(n)-(n²-n)`
-/

namespace A239352.P1548820287087659959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A002411 n - ((n ^ 2 : ℤ) - (n : ℤ))

end

end A239352.P1548820287087659959

namespace A239352

/-- `∑[n]²-A002411(n)-(n²-n)` -/
def P1548820287087659959.Spec : Prop :=
  ∀ n, P1548820287087659959.a n = A239352 n

end A239352

/-! ## A239352.P12777543864896792151

`A326278(n)+A117662(n)`
-/

namespace A239352.P12777543864896792151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326278 n + A117662 n

end

end A239352.P12777543864896792151

namespace A239352

/-- `A326278(n)+A117662(n)` -/
def P12777543864896792151.Spec : Prop :=
  ∀ n, P12777543864896792151.a n = A239352 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12777543864896792151.correct : P12777543864896792151.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239352, Nat.add_sub_cancel, A239352.P12777543864896792151.a, A239352.P15369118161266783106.a, A117662, A117662.P736767780201089082.a, A326278, A326278.P952258527269817047.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1, 7, -2] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239352

/-! ## A239352.P5544317191970526502

`A006528(n)-A000326(n)`
-/

namespace A239352.P5544317191970526502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006528 n - A000326 n

end

end A239352.P5544317191970526502

namespace A239352

/-- `A006528(n)-A000326(n)` -/
def P5544317191970526502.Spec : Prop :=
  ∀ n, P5544317191970526502.a n = A239352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5544317191970526502.correct : P5544317191970526502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239352] [A239352.P5544317191970526502.a, A239352.P15369118161266783106.a] [A000326, A000326.P15785277619453972366.a, A006528, A006528.P15588600356386765546.a]

end A239352

/-! ## A239352.P15511905099887713800

`A066375(n+1)-A056107(n)`
-/

namespace A239352.P15511905099887713800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066375 (n + 1) - A056107 n

end

end A239352.P15511905099887713800

namespace A239352

/-- `A066375(n+1)-A056107(n)` -/
def P15511905099887713800.Spec : Prop :=
  ∀ n, P15511905099887713800.a n = A239352 n

end A239352

/-! ## A239352.P165251806917688118

`A002415(n)+2*A117662(n)`
-/

namespace A239352.P165251806917688118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002415 n + 2 * A117662 n

end

end A239352.P165251806917688118

namespace A239352

/-- `A002415(n)+2*A117662(n)` -/
def P165251806917688118.Spec : Prop :=
  ∀ n, P165251806917688118.a n = A239352 n

/-- Found by the tactic `common_recurrence`. -/
theorem P165251806917688118.correct : P165251806917688118.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239352, Nat.add_sub_cancel, A239352.P165251806917688118.a, A239352.P15369118161266783106.a, A002415, A002415.P7373830119072566170.a, A117662, A117662.P736767780201089082.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1, 7, -2] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239352

/-! ## A239352.P11828035707561089546

`2*A326278(n)-A002415(n)`
-/

namespace A239352.P11828035707561089546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A326278 n - A002415 n

end

end A239352.P11828035707561089546

namespace A239352

/-- `2*A326278(n)-A002415(n)` -/
def P11828035707561089546.Spec : Prop :=
  ∀ n, P11828035707561089546.a n = A239352 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11828035707561089546.correct : P11828035707561089546.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239352, Nat.add_sub_cancel, A239352.P11828035707561089546.a, A239352.P15369118161266783106.a, A002415, A002415.P7373830119072566170.a, A326278, A326278.P952258527269817047.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1, 7, -2] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239352

/-! ## A239352.P10241540638929075524

`A006011(n)+n-A000290(n)`
-/

namespace A239352.P10241540638929075524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006011 n + (n : ℤ) - A000290 n

end

end A239352.P10241540638929075524

namespace A239352

/-- `A006011(n)+n-A000290(n)` -/
def P10241540638929075524.Spec : Prop :=
  ∀ n, P10241540638929075524.a n = A239352 n

end A239352

/-! ## A239352.P13660145116989857040

`A112742(n)+n-A006008(n)`
-/

namespace A239352.P13660145116989857040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112742 n + ((n : ℤ) - A006008 n)

end

end A239352.P13660145116989857040

namespace A239352

/-- `A112742(n)+n-A006008(n)` -/
def P13660145116989857040.Spec : Prop :=
  ∀ n, P13660145116989857040.a n = A239352 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13660145116989857040.correct : P13660145116989857040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239352, Nat.add_sub_cancel, A239352.P13660145116989857040.a, A239352.P15369118161266783106.a, A006008, A006008.P4028161414134753983.a, A112742, A112742.P13190631675762347612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1, 7, -2] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239352

/-! ## A239352.P1398874238293267965

`A161680(n)²+A007531(n)/2`
-/

namespace A239352.P1398874238293267965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161680 n ^ 2 : ℚ) + (A007531 n : ℚ) / 2

end

end A239352.P1398874238293267965

namespace A239352

/-- `A161680(n)²+A007531(n)/2` -/
def P1398874238293267965.Spec : Prop :=
  ∀ n, P1398874238293267965.a n = (A239352 n : ℚ)

end A239352

/-! ## A239352.P14722019760165119140

`A060354(n)+A161680(n)²-n`
-/

namespace A239352.P14722019760165119140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060354 n + (A161680 n ^ 2 - (n : ℤ))

end

end A239352.P14722019760165119140

namespace A239352

/-- `A060354(n)+A161680(n)²-n` -/
def P14722019760165119140.Spec : Prop :=
  ∀ n, P14722019760165119140.a n = A239352 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14722019760165119140.correct : P14722019760165119140.Spec := by
  sequence_tactic Tactics.window7_closers_references [A239352] [A239352.P14722019760165119140.a, A239352.P15369118161266783106.a] [A060354, A060354.P5541652509067826457.a, A161680, A161680.P17206074215489759881.a]

end A239352

/-!
# A239353: Number of unit hypercubes, aligned with a four-dimensional Cartesian mesh, completely within the first 2^4-ant of a hypersphere centered at the origin, ordered by increasing radius.

The programs for A239353, there is no canonical definition to state claims against.
-/

/-! ## A239353.P6417462905086914151

`∑[A063730(A000414(1+n))]`
-/

namespace A239353.P6417462905086914151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 (A000414 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239353.P6417462905086914151

/-! ## A239353.P9134382830087670240

`∑[A063730(lt[0, A025428(n)])]`
-/

namespace A239353.P9134382830087670240
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239353.P9134382830087670240

/-! ## A239353.P16527176452482262810

`∑[A063730(lt[0, A037216(n)])]`
-/

namespace A239353.P16527176452482262810
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037216 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239353.P16527176452482262810

/-! ## A239353.P15705706307657498694

`∑[A063730(lt[0, A063730(n)])]`
-/

namespace A239353.P15705706307657498694
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239353.P15705706307657498694

/-! ## A239353.P5631141254217562493

`∑[A063730(comp[A000534(n+1)])]`
-/

namespace A239353.P5631141254217562493
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000534 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239353.P5631141254217562493

/-! ## A239353.P16643959981655370434

`record[A000007(n)+∑[A063730(n)]]`
-/

namespace A239353.P16643959981655370434
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239353.P16643959981655370434

/-! ## A239353.P1050617226269250719

`∑[A063730(comp[n*(1-A063730(n))])]`
-/

namespace A239353.P1050617226269250719
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (1 - A063730 n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063730 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239353.P1050617226269250719

/-!
# A239354: Decimal expansion of 3/4 - log(2).

The programs for A239354, there is no canonical definition to state claims against.
-/

/-! ## A239354.P3388505244658832208

`A244009(A028310(n))+A020761(A007599(n))`
-/

namespace A239354.P3388505244658832208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244009 (A028310 n).toNat + A020761 (A007599 n).toNat

end

end A239354.P3388505244658832208

/-! ## A239354.P15925336703162988328

`A244009(A028310(n))+A020761(A028242(n))`
-/

namespace A239354.P15925336703162988328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244009 (A028310 n).toNat + A020761 (A028242 n).toNat

end

end A239354.P15925336703162988328

/-! ## A239354.P5634174120195373249

`A244009(A028310(n))+A020761(A057979(n))`
-/

namespace A239354.P5634174120195373249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244009 (A028310 n).toNat + A020761 (A057979 n).toNat

end

end A239354.P5634174120195373249

/-! ## A239354.P7075296259194484308

`A244009(A028310(n))+A020761(A103221(n))`
-/

namespace A239354.P7075296259194484308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244009 (A028310 n).toNat + A020761 (A103221 n).toNat

end

end A239354.P7075296259194484308

/-! ## A239354.P1269329470080195679

`A244009(A028310(n))+A020761(A106249(n))`
-/

namespace A239354.P1269329470080195679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244009 (A028310 n).toNat + A020761 (A106249 n).toNat

end

end A239354.P1269329470080195679

/-!
# A239357: Number of n X n 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the elements above it or one plus the sum of the elements diagonally to its northwest, modulo 3.

The programs for A239357, there is no canonical definition to state claims against.
-/

/-! ## A239357.P9178762874767197938

`A239361(∑[4*n]+1)`
-/

namespace A239357.P9178762874767197938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239361 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A239357.P9178762874767197938

/-! ## A239357.P2510355506914686865

`record[A239361(A330613(n+1))]`
-/

namespace A239357.P2510355506914686865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239361 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239357.P2510355506914686865

/-!
# A239358: Number of n X 5 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it or one plus the sum of the elements diagonally to its northwest, modulo 3.

The programs for A239358, the canonical program `A239358.P5637157990289631114` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239358 has offset 1).

The definition of A239358 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239358.P5637157990289631114

`ogf((6-8x+4x^2+4x^3-20x^5+22x^6-x^7-7x^8+6x^9+x^11)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239358

/-- `ogf((6-8x+4x^2+4x^3-20x^5+22x^6-x^7-7x^8+6x^9+x^11)/(1-4x+6x^2-4x^3+x^4))` -/
def P5637157990289631114.Spec : Prop :=
  ∀ n, P5637157990289631114.a n = A239358 (n + 1)

theorem P5637157990289631114.correct : P5637157990289631114.Spec := by
  intro n
  simp only [A239358, Nat.add_sub_cancel]

end A239358

/-! ## A239358.P2712611397984177662

`A239361(∑[n+4]+11)`
-/

namespace A239358.P2712611397984177662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239361 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A239358.P2712611397984177662

namespace A239358

/-- `A239361(∑[n+4]+11)` -/
def P2712611397984177662.Spec : Prop :=
  ∀ n, P2712611397984177662.a n = A239358 (n + 1)

end A239358

/-!
# A239359: Number of n X 6 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it or one plus the sum of the elements diagonally to its northwest, modulo 3.

The programs for A239359, the canonical program `A239359.P10822965612369702923` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239359 has offset 1).

The definition of A239359 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239359.P10822965612369702923

`ogf((7-9x+5x^2+7x^3+13x^4-33x^5+12x^6+12x^7+2x^8+7x^9-4x^10+10x^11-10x^12-10x^13+9x^14-3x^15+x^16)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239359

/-- `ogf((7-9x+5x^2+7x^3+13x^4-33x^5+12x^6+12x^7+2x^8+7x^9-4x^10+10x^11-10x^12-10x^13+9x^14-3x^15+x^16)/(1-4x+6x^2-4x^3+x^4))` -/
def P10822965612369702923.Spec : Prop :=
  ∀ n, P10822965612369702923.a n = A239359 (n + 1)

theorem P10822965612369702923.correct : P10822965612369702923.Spec := by
  intro n
  simp only [A239359, Nat.add_sub_cancel]

end A239359

/-! ## A239359.P13542614946106686557

`A239361(A166136(n+4))`
-/

namespace A239359.P13542614946106686557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239361 (A166136 (n + 4)).toNat

end

end A239359.P13542614946106686557

namespace A239359

/-- `A239361(A166136(n+4))` -/
def P13542614946106686557.Spec : Prop :=
  ∀ n, P13542614946106686557.a n = A239359 (n + 1)

end A239359

/-! ## A239359.P2805746574060060138

`A239361(A374007(n+1))`
-/

namespace A239359.P2805746574060060138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239361 (A374007 (n + 1)).toNat

end

end A239359.P2805746574060060138

namespace A239359

/-- `A239361(A374007(n+1))` -/
def P2805746574060060138.Spec : Prop :=
  ∀ n, P2805746574060060138.a n = A239359 (n + 1)

end A239359

/-!
# A239360: Number of nX7 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it or one plus the sum of the elements diagonally to its northwest, modulo 3.

The programs for A239360, there is no canonical definition to state claims against.
-/

/-! ## A239360.P721917721849678517

`A239361(C(n+8, 2)-n)`
-/

namespace A239360.P721917721849678517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239361 (Nat.choose (n + 8) 2 - n)

end

end A239360.P721917721849678517

/-!
# A239361: T(n,k)=Number of nXk 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the elements above it or one plus the sum of the elements diagonally to its northwest, modulo 3.

The programs for A239361, there is no canonical definition to state claims against.
-/

/-! ## A239361.P5908170552242495912

`A331852(A131063(n))+A131923(n)`
-/

namespace A239361.P5908170552242495912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331852 (A131063 n).toNat + A131923 n

end

end A239361.P5908170552242495912

/-! ## A239361.P8039909427844668644

`A029837(A189111(n+1))+A028262(n)`
-/

namespace A239361.P8039909427844668644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A189111 (n + 1)).toNat + A028262 n

end

end A239361.P8039909427844668644

/-! ## A239361.P14379176117901212006

`A029837(A283415(n+1))+A028262(n)`
-/

namespace A239361.P14379176117901212006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A283415 (n + 1)).toNat + A028262 n

end

end A239361.P14379176117901212006

/-! ## A239361.P8791589374713581232

`A029837(A283857(n+1))+A028262(n)`
-/

namespace A239361.P8791589374713581232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A283857 (n + 1)).toNat + A028262 n

end

end A239361.P8791589374713581232

/-! ## A239361.P9091635569983628024

`A070939(A300804(n+1))+A013580(n)`
-/

namespace A239361.P9091635569983628024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A300804 (n + 1)).toNat + A013580 n

end

end A239361.P9091635569983628024

/-!
# A239363: Numbers k such that phi(k+1) - phi(k) = k/2.

The programs for A239363, there is no canonical definition to state claims against.
-/

/-! ## A239363.P6914350527562567138

`1+eq[A008619(n), A057000(n+1)]`
-/

namespace A239363.P6914350527562567138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057000 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239363.P6914350527562567138

/-! ## A239363.P5675226665210390071

`eq[A026741(n+1), A057000(n+1)]+1`
-/

namespace A239363.P5675226665210390071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057000 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A239363.P5675226665210390071

/-! ## A239363.P7475651551828358750

`eq[A057000(n+1), A300293(n+2)]+1`
-/

namespace A239363.P7475651551828358750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300293 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A239363.P7475651551828358750

/-!
# A239364: Numbers n such that (n^2-4)/10 is a square.

The programs for A239364, the canonical program `A239364.P1653385995944032070` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239364 has offset 1).

The definition of A239364 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239364.P11801377594454725586

`ogf((38-2x)/(1-38x+x^2))`
-/

namespace A239364.P11801377594454725586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [38, -2] [1, -38, 1] n

end

end A239364.P11801377594454725586

namespace A239364

/-- `ogf((38-2x)/(1-38x+x^2))` -/
def P11801377594454725586.Spec : Prop :=
  ∀ n, P11801377594454725586.a n = A239364 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11801377594454725586.correct : P11801377594454725586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239364, Nat.add_sub_cancel, A239364.P11801377594454725586.a, A239364.P1653385995944032070.a, A078986, A078986.P15021320357365892867.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [38, -2] [1, -38, 1] [1] [1, -38, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239364

/-! ## A239364.P8507743787990483612

`(19+6*sqrt(10))^-(n+1)+(19+6*sqrt(10))^(n+1)`
-/

namespace A239364.P8507743787990483612
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (19 + 6 * Real.sqrt (10 : ℝ)) ^ (-(n + 1 : ℤ) : ℤ) + (19 + 6 * Real.sqrt (10 : ℝ)) ^ (n + 1)

end

end A239364.P8507743787990483612

namespace A239364

/-- `(19+6*sqrt(10))^-(n+1)+(19+6*sqrt(10))^(n+1)` -/
def P8507743787990483612.Spec : Prop :=
  ∀ n, P8507743787990483612.a n = (A239364 (n + 1) : ℝ)

end A239364

/-! ## A239364.P1653385995944032070

`2*A078986(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A239364

/-- `2*A078986(n+1)` -/
def P1653385995944032070.Spec : Prop :=
  ∀ n, P1653385995944032070.a n = A239364 (n + 1)

theorem P1653385995944032070.correct : P1653385995944032070.Spec := by
  intro n
  simp only [A239364, Nat.add_sub_cancel]

end A239364

/-! ## A239364.P11317400194388891782

`record[38*a(n-1)-a(n-2)]` with `a(0)=38, a(1)=2`
-/

namespace A239364.P11317400194388891782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [38, 2] fun n f1 =>
  38 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239364.P11317400194388891782

namespace A239364

/-- `record[38*a(n-1)-a(n-2)]` -/
def P11317400194388891782.Spec : Prop :=
  ∀ n, P11317400194388891782.a n = A239364 (n + 1)

end A239364

/-! ## A239364.P8899434905810109703

`Δ[A097314(n)]`
-/

namespace A239364.P8899434905810109703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097314 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239364.P8899434905810109703

namespace A239364

/-- `Δ[A097314(n)]` -/
def P8899434905810109703.Spec : Prop :=
  ∀ n, P8899434905810109703.a n = A239364 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8899434905810109703.correct : P8899434905810109703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239364] [A239364.P8899434905810109703.f1, A239364.P8899434905810109703.a, A239364.P1653385995944032070.a] [A078986, A078986.P15021320357365892867.a, A097314, A097314.P3365433738890162706.a]

end A239364

/-! ## A239364.P17563565704410637807

`A085447(2*(n+1))`
-/

namespace A239364.P17563565704410637807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085447 (2 * (n + 1))

end

end A239364.P17563565704410637807

namespace A239364

/-- `A085447(2*(n+1))` -/
def P17563565704410637807.Spec : Prop :=
  ∀ n, P17563565704410637807.a n = A239364 (n + 1)

end A239364

/-! ## A239364.P13201625920026128646

`2*A041160(Δ[n²])`
-/

namespace A239364.P13201625920026128646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A041160 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239364.P13201625920026128646

namespace A239364

/-- `2*A041160(Δ[n²])` -/
def P13201625920026128646.Spec : Prop :=
  ∀ n, P13201625920026128646.a n = A239364 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13201625920026128646.correct : P13201625920026128646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239364] [A239364.P13201625920026128646.f1, A239364.P13201625920026128646.a, A239364.P1653385995944032070.a] [A041160, A041160.P6638922006076426262.a, A078986, A078986.P15021320357365892867.a]

end A239364

/-! ## A239364.P4725486075124062104

`Δ[A173127(n+1)/3]`
-/

namespace A239364.P4725486075124062104
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173127 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239364.P4725486075124062104

namespace A239364

/-- `Δ[A173127(n+1)/3]` -/
def P4725486075124062104.Spec : Prop :=
  ∀ n, P4725486075124062104.a n = (A239364 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4725486075124062104.correct : P4725486075124062104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239364] [A239364.P4725486075124062104.f1, A239364.P4725486075124062104.a, A239364.P1653385995944032070.a] [A078986, A078986.P15021320357365892867.a, A173127, A173127.P10476436443359846859.a]

end A239364

/-! ## A239364.P11616094600913913011

`2*A041066(2*n+1)`
-/

namespace A239364.P11616094600913913011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A041066 (2 * n + 1)

end

end A239364.P11616094600913913011

namespace A239364

/-- `2*A041066(2*n+1)` -/
def P11616094600913913011.Spec : Prop :=
  ∀ n, P11616094600913913011.a n = A239364 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11616094600913913011.correct : P11616094600913913011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239364] [A239364.P11616094600913913011.a, A239364.P1653385995944032070.a] [A041066, A041066.P14944031272010521145.a, A078986, A078986.P15021320357365892867.a]

end A239364

/-! ## A239364.P17210963112287658111

`2*A041682(2*n+1)`
-/

namespace A239364.P17210963112287658111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A041682 (2 * n + 1)

end

end A239364.P17210963112287658111

namespace A239364

/-- `2*A041682(2*n+1)` -/
def P17210963112287658111.Spec : Prop :=
  ∀ n, P17210963112287658111.a n = A239364 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17210963112287658111.correct : P17210963112287658111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239364] [A239364.P17210963112287658111.a, A239364.P1653385995944032070.a] [A041682, A041682.P14367405580450472513.a, A078986, A078986.P15021320357365892867.a]

end A239364

/-!
# A239365: Numbers n such that 10*n^2+4 is a square.

The programs for A239365, the canonical program `A239365.P7193436938262846981` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239365 has offset 1).

The definition of A239365 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239365.P14428535596487192344

`ogf(12/(1-38x+x^2))`
-/

namespace A239365.P14428535596487192344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12] [1, -38, 1] n

end

end A239365.P14428535596487192344

namespace A239365

/-- `ogf(12/(1-38x+x^2))` -/
def P14428535596487192344.Spec : Prop :=
  ∀ n, P14428535596487192344.a n = A239365 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14428535596487192344.correct : P14428535596487192344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239365, Nat.add_sub_cancel, A239365.P14428535596487192344.a, A239365.P7193436938262846981.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A239365

/-! ## A239365.P7193436938262846981

`38*a(n-1)-a(n-2)` with `a(0)=12, a(1)=456`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239365

/-- `38*a(n-1)-a(n-2)` -/
def P7193436938262846981.Spec : Prop :=
  ∀ n, P7193436938262846981.a n = A239365 (n + 1)

theorem P7193436938262846981.correct : P7193436938262846981.Spec := by
  intro n
  simp only [A239365, Nat.add_sub_cancel]

end A239365

/-! ## A239365.P9168548049177154880

`12*A078987(n)`
-/

namespace A239365.P9168548049177154880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A078987 n

end

end A239365.P9168548049177154880

namespace A239365

/-- `12*A078987(n)` -/
def P9168548049177154880.Spec : Prop :=
  ∀ n, P9168548049177154880.a n = A239365 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9168548049177154880.correct : P9168548049177154880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239365] [A239365.P9168548049177154880.a, A239365.P7193436938262846981.a] [A078987, A078987.P4757325056334261773.a]

end A239365

/-! ## A239365.P17794272094609263743

`Δ[A097315(n)/3]`
-/

namespace A239365.P17794272094609263743
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097315 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239365.P17794272094609263743

namespace A239365

/-- `Δ[A097315(n)/3]` -/
def P17794272094609263743.Spec : Prop :=
  ∀ n, P17794272094609263743.a n = (A239365 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17794272094609263743.correct : P17794272094609263743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239365] [A239365.P17794272094609263743.f1, A239365.P17794272094609263743.a, A239365.P7193436938262846981.a] [A097315, A097315.P10846733284771966242.a]

end A239365

/-! ## A239365.P4736774932693643856

`A078469(2*(1+n))`
-/

namespace A239365.P4736774932693643856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078469 (2 * (1 + n))

end

end A239365.P4736774932693643856

namespace A239365

/-- `A078469(2*(1+n))` -/
def P4736774932693643856.Spec : Prop :=
  ∀ n, P4736774932693643856.a n = A239365 (n + 1)

end A239365

/-! ## A239365.P10997283940068760304

`2*A084070(n+1)`
-/

namespace A239365.P10997283940068760304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A084070 (n + 1)

end

end A239365.P10997283940068760304

namespace A239365

/-- `2*A084070(n+1)` -/
def P10997283940068760304.Spec : Prop :=
  ∀ n, P10997283940068760304.a n = A239365 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10997283940068760304.correct : P10997283940068760304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239365] [A239365.P10997283940068760304.a, A239365.P7193436938262846981.a] [A084070, A084070.P3256128229508002151.a]

end A239365

/-! ## A239365.P12969476477555678845

`4*A041067(Δ[n²])`
-/

namespace A239365.P12969476477555678845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A041067 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239365.P12969476477555678845

namespace A239365

/-- `4*A041067(Δ[n²])` -/
def P12969476477555678845.Spec : Prop :=
  ∀ n, P12969476477555678845.a n = A239365 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12969476477555678845.correct : P12969476477555678845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239365] [A239365.P12969476477555678845.f1, A239365.P12969476477555678845.a, A239365.P7193436938262846981.a] [A041067, A041067.P12079072612470164182.a]

end A239365

/-! ## A239365.P1336529964096097858

`Δ[A041067(2*n)/3]`
-/

namespace A239365.P1336529964096097858
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041067 (2 * n) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239365.P1336529964096097858

namespace A239365

/-- `Δ[A041067(2*n)/3]` -/
def P1336529964096097858.Spec : Prop :=
  ∀ n, P1336529964096097858.a n = (A239365 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1336529964096097858.correct : P1336529964096097858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239365] [A239365.P1336529964096097858.f1, A239365.P1336529964096097858.a, A239365.P7193436938262846981.a] [A041067, A041067.P12079072612470164182.a]

end A239365

/-! ## A239365.P15496571083174814782

`2*A005668(2*(n+1))`
-/

namespace A239365.P15496571083174814782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005668 (2 * (n + 1))

end

end A239365.P15496571083174814782

namespace A239365

/-- `2*A005668(2*(n+1))` -/
def P15496571083174814782.Spec : Prop :=
  ∀ n, P15496571083174814782.a n = A239365 (n + 1)

end A239365

/-! ## A239365.P15509158499746917339

`6*A041161(2*n+1)`
-/

namespace A239365.P15509158499746917339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A041161 (2 * n + 1)

end

end A239365.P15509158499746917339

namespace A239365

/-- `6*A041161(2*n+1)` -/
def P15509158499746917339.Spec : Prop :=
  ∀ n, P15509158499746917339.a n = A239365 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15509158499746917339.correct : P15509158499746917339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239365] [A239365.P15509158499746917339.a, A239365.P7193436938262846981.a] [A041161, A041161.P9967215436243591298.a]

end A239365

/-!
# A239366: Triangular array read by rows: T(n,k) is the number of palindromic compositions of n having exactly k 1's, n>=0, 0<=k<=n.

The programs for A239366, there is no canonical definition to state claims against.
-/

/-! ## A239366.P3983922887553477246

`A000120(A001350(A109077(n)))`
-/

namespace A239366.P3983922887553477246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A001350 (A109077 n).toNat).toNat

end

end A239366.P3983922887553477246

/-! ## A239366.P16940650604979507686

`A001221(A328835(A109077(n))!)`
-/

namespace A239366.P16940650604979507686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.factorial (A328835 (A109077 n).toNat).toNat)

end

end A239366.P16940650604979507686

/-! ## A239366.P1139263865886626213

`∑{e}[A328835(A109077(n))!, A002654(#)]`
-/

namespace A239366.P1139263865886626213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A328835 (A109077 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A002654 (Nat.factorization (f1 n) p)

end

end A239366.P1139263865886626213

/-! ## A239366.P13295670229917509155

`∑{e}[A328835(A109077(n))!, A188211(#)]`
-/

namespace A239366.P13295670229917509155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A328835 (A109077 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A188211 (Nat.factorization (f1 n) p)

end

end A239366.P13295670229917509155

/-! ## A239366.P18291457908693765154

`A112470(A145878(n))%4`
-/

namespace A239366.P18291457908693765154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112470 (A145878 n).toNat) 4

end

end A239366.P18291457908693765154

/-!
# A239367: The bisection of A238315 that remains constant with changes in the offset of the exponent of the second term.

The programs for A239367, the canonical program `A239367.P2814063726413799169` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239367 has offset 1).

The definition of A239367 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239367.P10625058813716024184

`ogf((1-2x-7x^2)/(1-7x+15x^2-13x^3+4x^4))`
-/

namespace A239367.P10625058813716024184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -7] [1, -7, 15, -13, 4] n

end

end A239367.P10625058813716024184

namespace A239367

/-- `ogf((1-2x-7x^2)/(1-7x+15x^2-13x^3+4x^4))` -/
def P10625058813716024184.Spec : Prop :=
  ∀ n, P10625058813716024184.a n = A239367 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10625058813716024184.correct : P10625058813716024184.Spec := by
  sequence_tactic Tactics.keepers_merged [A239367] [A239367.P10625058813716024184.a, A239367.P2814063726413799169.f2, A239367.P2814063726413799169.f1, A239367.P2814063726413799169.a] []

end A239367

/-! ## A239367.P4013849163766579656

`∑[∑[∑[ogf((-1+2x+7x^2)/(-1+4x))]]]`
-/

namespace A239367.P4013849163766579656
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -7] [1, -4] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239367.P4013849163766579656

namespace A239367

/-- `∑[∑[∑[ogf((-1+2x+7x^2)/(-1+4x))]]]` -/
def P4013849163766579656.Spec : Prop :=
  ∀ n, P4013849163766579656.a n = A239367 (n + 1)

end A239367

/-! ## A239367.P2814063726413799169

`∑[∑[4*(a(n-1)-2)]]` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239367

/-- `∑[∑[4*(a(n-1)-2)]]` -/
def P2814063726413799169.Spec : Prop :=
  ∀ n, P2814063726413799169.a n = A239367 (n + 1)

theorem P2814063726413799169.correct : P2814063726413799169.Spec := by
  intro n
  simp only [A239367, Nat.add_sub_cancel]

end A239367

/-! ## A239367.P8036652829247527895

`6*a(n-1)-8*a(n-2)-2*a(n-3)+9*a(n-4)-4*a(n-5)` with `a(0)=1, a(1)=5, a(2)=13, a(3)=29, a(4)=69`
-/

namespace A239367.P8036652829247527895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 13, 29, 69] fun n a =>
  6 * a (n - 1) - 8 * a (n - 2) - 2 * a (n - 3) + 9 * a (n - 4) - 4 * a (n - 5)

end

end A239367.P8036652829247527895

namespace A239367

/-- `6*a(n-1)-8*a(n-2)-2*a(n-3)+9*a(n-4)-4*a(n-5)` -/
def P8036652829247527895.Spec : Prop :=
  ∀ n, P8036652829247527895.a n = A239367 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8036652829247527895.correct : P8036652829247527895.Spec := by
  sequence_tactic Tactics.keepers_merged [A239367] [A239367.P8036652829247527895.a, A239367.P2814063726413799169.f2, A239367.P2814063726413799169.f1, A239367.P2814063726413799169.a] []

end A239367

/-! ## A239367.P15037821774651019426

`abs(A232603(2*n+1))`
-/

namespace A239367.P15037821774651019426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A232603 (2 * n + 1)|

end

end A239367.P15037821774651019426

namespace A239367

/-- `abs(A232603(2*n+1))` -/
def P15037821774651019426.Spec : Prop :=
  ∀ n, P15037821774651019426.a n = A239367 (n + 1)

end A239367

/-! ## A239367.P10783547566652532417

`∑[A323397(n)+1+n]`
-/

namespace A239367.P10783547566652532417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323397 n + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239367.P10783547566652532417

namespace A239367

/-- `∑[A323397(n)+1+n]` -/
def P10783547566652532417.Spec : Prop :=
  ∀ n, P10783547566652532417.a n = A239367 (n + 1)

end A239367

/-! ## A239367.P13535618607958499875

`∑[∑[A023105(comp[2*(n+1)])]+n]`
-/

namespace A239367.P13535618607958499875
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023105 (SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239367.P13535618607958499875

namespace A239367

/-- `∑[∑[A023105(comp[2*(n+1)])]+n]` -/
def P13535618607958499875.Spec : Prop :=
  ∀ n, P13535618607958499875.a n = A239367 (n + 1)

end A239367

/-! ## A239367.P8662535684729290476

`A212978(n)+A178875(n)`
-/

namespace A239367.P8662535684729290476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212978 n + A178875 n

end

end A239367.P8662535684729290476

namespace A239367

/-- `A212978(n)+A178875(n)` -/
def P8662535684729290476.Spec : Prop :=
  ∀ n, P8662535684729290476.a n = A239367 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8662535684729290476.correct : P8662535684729290476.Spec := by
  sequence_tactic Tactics.window7_closers_references [A239367] [A239367.P8662535684729290476.a, A239367.P2814063726413799169.f2, A239367.P2814063726413799169.f1, A239367.P2814063726413799169.a] [A178875, A178875.P6940231139167056497.a, A212978, A212978.P17583256328494453819.a]

end A239367

/-! ## A239367.P8529984397875671748

`A082384(2*n)`
-/

namespace A239367.P8529984397875671748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082384 (2 * n)

end

end A239367.P8529984397875671748

namespace A239367

/-- `A082384(2*n)` -/
def P8529984397875671748.Spec : Prop :=
  ∀ n, P8529984397875671748.a n = A239367 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8529984397875671748.correct : P8529984397875671748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239367] [A239367.P8529984397875671748.a, A239367.P2814063726413799169.f2, A239367.P2814063726413799169.f1, A239367.P2814063726413799169.a] [A082384, A082384.P9168699053908259320.a]

end A239367

/-! ## A239367.P16616117947313636280

`A238315(Δ[n²])`
-/

namespace A239367.P16616117947313636280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238315 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239367.P16616117947313636280

namespace A239367

/-- `A238315(Δ[n²])` -/
def P16616117947313636280.Spec : Prop :=
  ∀ n, P16616117947313636280.a n = A239367 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16616117947313636280.correct : P16616117947313636280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239367] [A239367.P16616117947313636280.f1, A239367.P16616117947313636280.a, A239367.P2814063726413799169.f2, A239367.P2814063726413799169.f1, A239367.P2814063726413799169.a] [A238315, A238315.P830381701898597956.a]

end A239367

/-! ## A239367.P5068529318467208315

`(4^(n+1)+(6*n)²+60*n+23)/27`
-/

namespace A239367.P5068529318467208315
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 1) + (6 * n) ^ 2 + 60 * n + 23 : ℚ) / 27

end

end A239367.P5068529318467208315

namespace A239367

/-- `(4^(n+1)+(6*n)²+60*n+23)/27` -/
def P5068529318467208315.Spec : Prop :=
  ∀ n, P5068529318467208315.a n = (A239367 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5068529318467208315.correct : P5068529318467208315.Spec := by
  sequence_tactic Tactics.offset_window_closers [A239367] [A239367.P5068529318467208315.a, A239367.P2814063726413799169.f2, A239367.P2814063726413799169.f1, A239367.P2814063726413799169.a] []

end A239367

/-!
# A239368: Number of words of length n over the alphabet {0,...,n-1} that avoid the pattern 1111.

The programs for A239368, there is no canonical definition to state claims against.
-/

/-! ## A239368.P9586157456712449709

`A306800(A052905(1+n)+1)`
-/

namespace A239368.P9586157456712449709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306800 (A052905 (1 + n) + 1).toNat

end

end A239368.P9586157456712449709

/-!
# A239369: Words of length n over the alphabet {0,...,n-1} that avoid the pattern 1112.

The programs for A239369, there is no canonical definition to state claims against.
-/

/-! ## A239369.P16344839641790518495

`A004526(A212559(n)+A000312(n))`
-/

namespace A239369.P16344839641790518495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A212559 n + A000312 n).toNat

end

end A239369.P16344839641790518495

/-! ## A239369.P586973557689786254

`A160357(n)+A023443(A239371(n))`
-/

namespace A239369.P586973557689786254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160357 n + A023443 (A239371 n).toNat

end

end A239369.P586973557689786254

/-!
# A239370: Words of length n over the alphabet {0,...,n-1} that avoid the pattern 1122.

The programs for A239370, there is no canonical definition to state claims against.
-/

/-! ## A239370.P5666123094092535598

`A239372(comp[lcm(6, n)+n-1])`
-/

namespace A239370.P5666123094092535598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 6 n : ℤ) + ((n : ℤ) - 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239372 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A239370.P5666123094092535598

/-! ## A239370.P9755411193633235312

`A210436(3*n*a(n-1))-(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A239370.P9755411193633235312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A210436 (3 * ((n : ℤ) * a (n - 1))).toNat - ((n : ℤ) - 1)

end

end A239370.P9755411193633235312

/-!
# A239371: Words of length n over the alphabet {0,...,n-1} that avoid the pattern 1123.

The programs for A239371, there is no canonical definition to state claims against.
-/

/-! ## A239371.P16803597180087259873

`or(A230254(A159609(n)), A239373(n))`
-/

namespace A239371.P16803597180087259873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A230254 (A159609 n).toNat) (A239373 n)

end

end A239371.P16803597180087259873

/-! ## A239371.P5834044656441258607

`or(A230254(A159609(n)), A239376(n))`
-/

namespace A239371.P5834044656441258607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A230254 (A159609 n).toNat) (A239376 n)

end

end A239371.P5834044656441258607

/-! ## A239371.P10070932614209362554

`or(A199588(A006784(n+1)), A239373(n))`
-/

namespace A239371.P10070932614209362554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A199588 (A006784 (n + 1)).toNat) (A239373 n)

end

end A239371.P10070932614209362554

/-!
# A239373: Words of length n over the alphabet {0,...,n-1} that avoid the pattern 1213.

The programs for A239373, there is no canonical definition to state claims against.
-/

/-! ## A239373.P17357859002803173092

`A239376(n)+8*A308953(n)`
-/

namespace A239373.P17357859002803173092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239376 n + 8 * A308953 n

end

end A239373.P17357859002803173092

/-! ## A239373.P4983881708792483865

`A239376(n)+A193928(A199523(n+1))`
-/

namespace A239373.P4983881708792483865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239376 n + A193928 (A199523 (n + 1)).toNat

end

end A239373.P4983881708792483865

/-! ## A239373.P5200801160892010900

`A239376(n)+lcm(A005349(n+1), A308953(n))`
-/

namespace A239373.P5200801160892010900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239376 n + (Int.lcm (A005349 (n + 1)) (A308953 n) : ℤ)

end

end A239373.P5200801160892010900

/-! ## A239373.P16305884491082248658

`xor(A000071(n+1)*A055955(n), A239376(n))`
-/

namespace A239373.P16305884491082248658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000071 (n + 1) * A055955 n) (A239376 n)

end

end A239373.P16305884491082248658

/-!
# A239374: Smallest product of consecutive distinct prime factors of t = prime(n)^2 - 1 in ascending order that provides more than 1/3 factored parts for Brillhart-Lehmer-Selfridge primality test for prime(n).

The programs for A239374, the canonical program `A239374.P6541949643793011432` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239374 has offset 2).

The definition of A239374 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239374.P6541949643793011432

`A088519(row(A088519(n+1))+1)!`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A239374

/-- `A088519(row(A088519(n+1))+1)!` -/
def P6541949643793011432.Spec : Prop :=
  ∀ n, (P6541949643793011432.a n : ℤ) = A239374 (n + 2)

theorem P6541949643793011432.correct : P6541949643793011432.Spec := by
  intro n
  simp only [A239374, Nat.add_sub_cancel]

end A239374

/-! ## A239374.P17342933294121331632

`gcd(6, A000118(A379354(2*n+1)))`
-/

namespace A239374.P17342933294121331632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A000118 (A379354 (2 * n + 1)).toNat)

end

end A239374.P17342933294121331632

namespace A239374

/-- `gcd(6, A000118(A379354(2*n+1)))` -/
def P17342933294121331632.Spec : Prop :=
  ∀ n, (P17342933294121331632.a n : ℤ) = A239374 (n + 2)

end A239374

/-! ## A239374.P17170739683201501269

`A061292(floor(A373070(n+2)/(n+1)))`
-/

namespace A239374.P17170739683201501269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061292 ⌊(A373070 (n + 2) : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A239374.P17170739683201501269

namespace A239374

/-- `A061292(floor(A373070(n+2)/(n+1)))` -/
def P17170739683201501269.Spec : Prop :=
  ∀ n, P17170739683201501269.a n = A239374 (n + 2)

end A239374

/-! ## A239374.P4760210234587788386

`A071356(ceil(A324743(n)/A078370(3*n+2)))`
-/

namespace A239374.P4760210234587788386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071356 ⌈(A324743 n : ℚ) / (A078370 (3 * n + 2) : ℚ)⌉.toNat

end

end A239374.P4760210234587788386

namespace A239374

/-- `A071356(ceil(A324743(n)/A078370(3*n+2)))` -/
def P4760210234587788386.Spec : Prop :=
  ∀ n, P4760210234587788386.a n = A239374 (n + 2)

end A239374

/-! ## A239374.P13837064543217391611

`A000372(C(A076885(n+2), 28))!`
-/

namespace A239374.P13837064543217391611
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A000372 (Nat.choose (A076885 (n + 2)).toNat 28)).toNat

end

end A239374.P13837064543217391611

namespace A239374

/-- `A000372(C(A076885(n+2), 28))!` -/
def P13837064543217391611.Spec : Prop :=
  ∀ n, (P13837064543217391611.a n : ℤ) = A239374 (n + 2)

end A239374

/-! ## A239374.P15301540277921674380

`A368038(C(A388986(n+1), A393914(n+3))+1)`
-/

namespace A239374.P15301540277921674380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368038 (Nat.choose (A388986 (n + 1)).toNat (A393914 (n + 3)).toNat + 1)

end

end A239374.P15301540277921674380

namespace A239374

/-- `A368038(C(A388986(n+1), A393914(n+3))+1)` -/
def P15301540277921674380.Spec : Prop :=
  ∀ n, P15301540277921674380.a n = A239374 (n + 2)

end A239374

/-! ## A239374.P10610469557002853537

`A080397(ceil(A318747(n+1)/A396761(3*n+5)))`
-/

namespace A239374.P10610469557002853537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080397 ⌈(A318747 (n + 1) : ℚ) / (A396761 (3 * n + 5) : ℚ)⌉.toNat

end

end A239374.P10610469557002853537

namespace A239374

/-- `A080397(ceil(A318747(n+1)/A396761(3*n+5)))` -/
def P10610469557002853537.Spec : Prop :=
  ∀ n, P10610469557002853537.a n = A239374 (n + 2)

end A239374

/-!
# A239376: Words of length n over the alphabet {0,...,n-1} that avoid the pattern 1223.

The programs for A239376, there is no canonical definition to state claims against.
-/

/-! ## A239376.P12075574279475384206

`A239373(n)-8*A308953(n)`
-/

namespace A239376.P12075574279475384206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239373 n - 8 * A308953 n

end

end A239376.P12075574279475384206

/-! ## A239376.P4965631715421676724

`A239373(n)-A193928(A199523(n+1))`
-/

namespace A239376.P4965631715421676724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239373 n - A193928 (A199523 (n + 1)).toNat

end

end A239376.P4965631715421676724

/-! ## A239376.P16092328853634207526

`A239373(n)-lcm(A005349(n+1), A308953(n))`
-/

namespace A239376.P16092328853634207526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239373 n - (Int.lcm (A005349 (n + 1)) (A308953 n) : ℤ)

end

end A239376.P16092328853634207526

/-! ## A239376.P13072240514247617318

`xor(A000071(n+1)*A055955(n), A239373(n))`
-/

namespace A239376.P13072240514247617318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000071 (n + 1) * A055955 n) (A239373 n)

end

end A239376.P13072240514247617318

/-!
# A239377: Words of length n over the alphabet {0,...,n-1} that avoid the pattern 1231.

The programs for A239377, there is no canonical definition to state claims against.
-/

/-! ## A239377.P8568498336659536753

`A007531(A098929(n+1))+A000027(A239376(n))`
-/

namespace A239377.P8568498336659536753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (A098929 (n + 1)).toNat + A000027 (A239376 n).toNat

end

end A239377.P8568498336659536753

/-! ## A239377.P7801255900104363869

`A007531(A319522(n+1))+A000027(A239376(n))`
-/

namespace A239377.P7801255900104363869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (A319522 (n + 1)).toNat + A000027 (A239376 n).toNat

end

end A239377.P7801255900104363869

/-!
# A239379: Words of length n over the alphabet {0,...,n-1} that avoid the pattern 1423.

The programs for A239379, there is no canonical definition to state claims against.
-/

/-! ## A239379.P1141487828886923751

`xor(A055955(n)², A239298(n))`
-/

namespace A239379.P1141487828886923751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A055955 n ^ 2) (A239298 n)

end

end A239379.P1141487828886923751

/-! ## A239379.P9780481969321947999

`A239298(n)-4*A308953(n)`
-/

namespace A239379.P9780481969321947999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239298 n - 4 * A308953 n

end

end A239379.P9780481969321947999

/-! ## A239379.P8938739790038736847

`A239298(n)-28%A199523(n+1)`
-/

namespace A239379.P8938739790038736847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239298 n - Int.tmod 28 (A199523 (n + 1))

end

end A239379.P8938739790038736847

/-! ## A239379.P240965336993605448

`A239298(n)-A000217(A308953(n))`
-/

namespace A239379.P240965336993605448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239298 n - A000217 (A308953 n).toNat

end

end A239379.P240965336993605448

/-!
# A239380: Words of length n over the alphabet {0,...,n-1} that avoid the pattern 2413.

The programs for A239380, there is no canonical definition to state claims against.
-/

/-! ## A239380.P18180224304522008016

`A239298(n)-A185036(A038503(n))`
-/

namespace A239380.P18180224304522008016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239298 n - A185036 (A038503 n).toNat

end

end A239380.P18180224304522008016

/-! ## A239380.P17120310551084817555

`A239298(n)-A353504(A320529(n+1))`
-/

namespace A239380.P17120310551084817555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239298 n - A353504 (A320529 (n + 1)).toNat

end

end A239380.P17120310551084817555

/-!
# A239381: a(0) = 3, the least length of a Primitive Pythagorean Triangle (PPT). a(n) is the least hypotenuse of a PPT which has a(n-1) as one of its legs.

The programs for A239381, there is no canonical definition to state claims against.
-/

/-! ## A239381.P8123968823904153189

`sqrt(∑[A307077(n+1)²])`
-/

namespace A239381.P8123968823904153189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307077 (n + 1) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ)

end

end A239381.P8123968823904153189

/-!
# A239389: The record values of d for the n in A239388.

The programs for A239389, there is no canonical definition to state claims against.
-/

/-! ## A239389.P1582018929202106794

`record[A069003(n+1)]`
-/

namespace A239389.P1582018929202106794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069003 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239389.P1582018929202106794

/-! ## A239389.P1346554899431163141

`A069003(A239388(n+1))`
-/

namespace A239389.P1346554899431163141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069003 (A239388 (n + 1)).toNat

end

end A239389.P1346554899431163141

/-! ## A239389.P18019244216133346135

`record[A069003(A028310(n))%A051698(n)]`
-/

namespace A239389.P18019244216133346135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069003 (A028310 n).toNat) (A051698 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239389.P18019244216133346135

/-! ## A239389.P17042130940547229858

`A133388(record[A068486(n+1)-A005563(n)])`
-/

namespace A239389.P17042130940547229858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068486 (n + 1) - A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133388 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A239389.P17042130940547229858

/-! ## A239389.P15524255159912937815

`A000196(record[A068486(n+1)-A005563(n)])`
-/

namespace A239389.P15524255159912937815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068486 (n + 1) - A005563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A239389.P15524255159912937815

/-!
# A239391: The record values of d for the n in A239390.

The programs for A239391, there is no canonical definition to state claims against.
-/

/-! ## A239391.P4577798816356017026

`record[A069002(n+2)]`
-/

namespace A239391.P4577798816356017026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069002 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239391.P4577798816356017026

/-! ## A239391.P17378168351751028989

`A069002(A239390(n+1))`
-/

namespace A239391.P17378168351751028989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069002 (A239390 (n + 1)).toNat

end

end A239391.P17378168351751028989

/-! ## A239391.P13569160178343590523

`∑[A005361(A275401(n+1)²)]`
-/

namespace A239391.P13569160178343590523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A275401 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239391.P13569160178343590523

/-! ## A239391.P10960449931285630402

`∑[A005361(A275504(n+1)²)]`
-/

namespace A239391.P10960449931285630402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A275504 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239391.P10960449931285630402

/-! ## A239391.P14443599569984677775

`∑[A286324(A275401(n+1)²)]`
-/

namespace A239391.P14443599569984677775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286324 (A275401 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239391.P14443599569984677775

/-!
# A239392: Numbers n that have record value of prime p such that p + 2n is another prime.

The programs for A239392, there is no canonical definition to state claims against.
-/

/-! ## A239392.P15014932026342513089

`A370998(A371069(n+1))`
-/

namespace A239392.P15014932026342513089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370998 (A371069 (n + 1)).toNat

end

end A239392.P15014932026342513089

/-! ## A239392.P12515699135318803826

`record[A370998(A007947(n+1))]`
-/

namespace A239392.P12515699135318803826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370998 (A007947 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239392.P12515699135318803826

/-! ## A239392.P11725647894325924783

`record[A370998(A106612(n+1))]`
-/

namespace A239392.P11725647894325924783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370998 (A106612 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239392.P11725647894325924783

/-! ## A239392.P17352981013620213230

`record[A370998(A351030(n+1))]`
-/

namespace A239392.P17352981013620213230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370998 (A351030 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239392.P17352981013620213230

/-! ## A239392.P16375082159032630090

`record[A370998(A351033(n+1))]`
-/

namespace A239392.P16375082159032630090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370998 (A351033 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239392.P16375082159032630090

/-!
# A239393: Nonnegative prime Lipschitz quaternions shown as 4-vectors sorted by norm and then (1,i,j,k) components.

The programs for A239393, there is no canonical definition to state claims against.
-/

/-! ## A239393.P9745684288095752672

`A043545(A079735(n)*A239395(n+1))`
-/

namespace A239393.P9745684288095752672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (A079735 n * A239395 (n + 1)).toNat

end

end A239393.P9745684288095752672

/-! ## A239393.P5064371499701083029

`A205574(C(A322393(3*n+2), A239395(n+1)))`
-/

namespace A239393.P5064371499701083029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205574 (Nat.choose (A322393 (3 * n + 2)).toNat (A239395 (n + 1)).toNat)

end

end A239393.P5064371499701083029

/-! ## A239393.P9920815080428592557

`A322369(C(A322393(3*n+2), A239395(n+1)))`
-/

namespace A239393.P9920815080428592557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322369 (Nat.choose (A322393 (3 * n + 2)).toNat (A239395 (n + 1)).toNat)

end

end A239393.P9920815080428592557

/-! ## A239393.P16908854296550622518

`A125999(A313479(n+1))`
-/

namespace A239393.P16908854296550622518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125999 (A313479 (n + 1)).toNat

end

end A239393.P16908854296550622518

/-! ## A239393.P11101753197420921880

`A011681(A340765(n+1))`
-/

namespace A239393.P11101753197420921880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011681 (A340765 (n + 1)).toNat

end

end A239393.P11101753197420921880

/-!
# A239394: Number of prime nonnegative Lipschitz quaternions having norm prime(n).

The programs for A239394, there is no canonical definition to state claims against.
-/

/-! ## A239394.P14416853482271829265

`A014110(p?[comp[n²]])`
-/

namespace A239394.P14416853482271829265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014110 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A239394.P14416853482271829265

/-!
# A239395: Twice prime nonnegative Hurwitz quaternions shown as 4-vectors sorted by norm and then (1,i,j,k) components.

The programs for A239395, there is no canonical definition to state claims against.
-/

/-! ## A239395.P507450055720605977

`2*A011681(A340765(n+1))`
-/

namespace A239395.P507450055720605977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011681 (A340765 (n + 1)).toNat

end

end A239395.P507450055720605977

/-! ## A239395.P4688908528200482870

`2*A117872(A343158(2*(n+1)))`
-/

namespace A239395.P4688908528200482870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A117872 (A343158 (2 * (n + 1))).toNat

end

end A239395.P4688908528200482870

/-! ## A239395.P8672731320977875395

`A109043(A239393(n+1)^A075951(n))`
-/

namespace A239395.P8672731320977875395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109043 (SequenceMachineLib.roundAway ((A239393 (n + 1) : ℚ) ^ (A075951 n : ℤ))).toNat

end

end A239395.P8672731320977875395

/-! ## A239395.P9725112360066774809

`A254969(A067562(n+2))`
-/

namespace A239395.P9725112360066774809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254969 (A067562 (n + 2)).toNat

end

end A239395.P9725112360066774809

/-!
# A239396: Number of prime nonnegative Hurwitz quaternions having norm prime(n).

The programs for A239396, there is no canonical definition to state claims against.
-/

/-! ## A239396.P2733866283427234568

`A014110(A001749(n+1))`
-/

namespace A239396.P2733866283427234568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014110 (A001749 (n + 1)).toNat

end

end A239396.P2733866283427234568

/-!
# A239397: Prime Gaussian integers x + y*i sorted by norm and increasing y, with x and y nonnegative.

The programs for A239397, there is no canonical definition to state claims against.
-/

/-! ## A239397.P18289029194872686561

`A277327(n)+A063050(A034801(n))`
-/

namespace A239397.P18289029194872686561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277327 n + A063050 (A034801 n).toNat

end

end A239397.P18289029194872686561

/-! ## A239397.P4941968947914143449

`A277328(n)+A063050(A034801(n))`
-/

namespace A239397.P4941968947914143449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277328 n + A063050 (A034801 n).toNat

end

end A239397.P4941968947914143449

/-! ## A239397.P672210892377006741

`A284948(A056449(n))+A277327(n)`
-/

namespace A239397.P672210892377006741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284948 (A056449 n).toNat + A277327 n

end

end A239397.P672210892377006741

/-! ## A239397.P17477246994427266586

`A284948(A056449(n))+A277328(n)`
-/

namespace A239397.P17477246994427266586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284948 (A056449 n).toNat + A277328 n

end

end A239397.P17477246994427266586

/-! ## A239397.P2477114129635822063

`A277327(n)+A088911(A230739(n+1))`
-/

namespace A239397.P2477114129635822063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277327 n + A088911 (A230739 (n + 1)).toNat

end

end A239397.P2477114129635822063

/-!
# A239398: Number of n X n 0..3 arrays with no element equal to one plus the sum of elements to its left or two plus the sum of the elements above it, modulo 4.

The programs for A239398, there is no canonical definition to state claims against.
-/

/-! ## A239398.P6538855851150901516

`A239405((n+1)²+n²)`
-/

namespace A239398.P6538855851150901516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239405 ((n + 1) ^ 2 + n ^ 2)

end

end A239398.P6538855851150901516

/-!
# A239399: Number of n X 2 0..3 arrays with no element equal to one plus the sum of elements to its left or two plus the sum of elements above it, modulo 4.

The programs for A239399, there is no canonical definition to state claims against.
-/

/-! ## A239399.P3044435682880265685

`A239405(∑[n+2])`
-/

namespace A239399.P3044435682880265685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239405 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A239399.P3044435682880265685

/-! ## A239399.P17424187330655163130

`record[A239405(A000096(A257213(n)))]`
-/

namespace A239399.P17424187330655163130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239405 (A000096 (A257213 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239399.P17424187330655163130

/-! ## A239399.P5306719338778358607

`record[A239405(A000096(A324347(n)))]`
-/

namespace A239399.P5306719338778358607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239405 (A000096 (A324347 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239399.P5306719338778358607

/-! ## A239399.P3724240597127631070

`record[A239405(A000096(A328399(n)))]`
-/

namespace A239399.P3724240597127631070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239405 (A000096 (A328399 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239399.P3724240597127631070

/-! ## A239399.P9283635392595616084

`record[A239405(A000096(A344180(n)))]`
-/

namespace A239399.P9283635392595616084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239405 (A000096 (A344180 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239399.P9283635392595616084

