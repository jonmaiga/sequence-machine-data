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
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B002.C003
import Seq.B002.C006
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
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
import Seq.Opaque.C024
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A266000: Numbers k such that the symmetric representation of sigma(k) has at least two parts of distinct size.

The programs for A266000, there is no canonical definition to state claims against.
-/

/-! ## A266000.P9189100964804255202

`comp[A265999(n+1)-1]+1`
-/

namespace A266000.P9189100964804255202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265999 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A266000.P9189100964804255202

/-! ## A266000.P13602150641375105858

`∩[A171581(n+1), comp[A265999(n+1)]]`
-/

namespace A266000.P13602150641375105858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265999 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A266000.P13602150641375105858

/-! ## A266000.P7752481945282897205

`lt[A332297(n), A237271(n+1)]+1`
-/

namespace A266000.P7752481945282897205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332297 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A266000.P7752481945282897205

/-! ## A266000.P6582682458168829435

`A293754(lt[A250068(n+1), A060763(n+1)])`
-/

namespace A266000.P6582682458168829435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250068 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293754 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A266000.P6582682458168829435

/-! ## A266000.P3385889103414149568

`lt[A241558(n+1), A241559(n+1)]+1`
-/

namespace A266000.P3385889103414149568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241558 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241559 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A266000.P3385889103414149568

/-!
# A266001: Numbers with no 0's in their base 3 and base 4 expansions.

The programs for A266001, the canonical program `A266001.P9707974125563261164` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266001 has offset 1).

The definition of A266001 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 297 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266001.P9707974125563261164

`∩[A023705(n+1), A032924(n+1)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A266001

/-- `∩[A023705(n+1), A032924(n+1)]` -/
def P9707974125563261164.Spec : Prop :=
  ∀ n, (P9707974125563261164.a n : ℤ) = A266001 (n + 1)

theorem P9707974125563261164.correct : P9707974125563261164.Spec := by
  intro n
  simp only [A266001, Nat.add_sub_cancel]

end A266001

/-! ## A266001.P6642955562061964358

`eq[exp(A077267(n)), A277872(n)]`
-/

namespace A266001.P6642955562061964358
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (A077267 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277872 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A266001.P6642955562061964358

namespace A266001

/-- `eq[exp(A077267(n)), A277872(n)]` -/
def P6642955562061964358.Spec : Prop :=
  ∀ n, (P6642955562061964358.a n : ℤ) = A266001 (n + 1)

end A266001

/-! ## A266001.P10493649600063008806

`eq[tan(A077267(n)), A160380(n)]`
-/

namespace A266001.P10493649600063008806
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tan (A077267 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A266001.P10493649600063008806

namespace A266001

/-- `eq[tan(A077267(n)), A160380(n)]` -/
def P10493649600063008806.Spec : Prop :=
  ∀ n, (P10493649600063008806.a n : ℤ) = A266001 (n + 1)

end A266001

/-! ## A266001.P13543130074294825638

`eq[tanh(A077267(n)), A292370(n)]`
-/

namespace A266001.P13543130074294825638
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tanh (A077267 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292370 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A266001.P13543130074294825638

namespace A266001

/-- `eq[tanh(A077267(n)), A292370(n)]` -/
def P13543130074294825638.Spec : Prop :=
  ∀ n, (P13543130074294825638.a n : ℤ) = A266001 (n + 1)

end A266001

/-! ## A266001.P4844973309028886528

`lt[A292370(n)+A212193(n), 1]`
-/

namespace A266001.P4844973309028886528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292370 n + A212193 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A266001.P4844973309028886528

namespace A266001

/-- `lt[A292370(n)+A212193(n), 1]` -/
def P4844973309028886528.Spec : Prop :=
  ∀ n, (P4844973309028886528.a n : ℤ) = A266001 (n + 1)

end A266001

/-! ## A266001.P10763924018866347329

`lt[A212193(n), A000007(A292370(n))]`
-/

namespace A266001.P10763924018866347329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212193 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A292370 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A266001.P10763924018866347329

namespace A266001

/-- `lt[A212193(n), A000007(A292370(n))]` -/
def P10763924018866347329.Spec : Prop :=
  ∀ n, (P10763924018866347329.a n : ℤ) = A266001 (n + 1)

end A266001

/-! ## A266001.P1736883144538556977

`record[A348706(A023705(n+1))]`
-/

namespace A266001.P1736883144538556977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348706 (A023705 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266001.P1736883144538556977

namespace A266001

/-- `record[A348706(A023705(n+1))]` -/
def P1736883144538556977.Spec : Prop :=
  ∀ n, P1736883144538556977.a n = A266001 (n + 1)

end A266001

/-! ## A266001.P16035498150001581088

`eq[exp(A077267(n)), A160380(4*n)]`
-/

namespace A266001.P16035498150001581088
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (A077267 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160380 (4 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A266001.P16035498150001581088

namespace A266001

/-- `eq[exp(A077267(n)), A160380(4*n)]` -/
def P16035498150001581088.Spec : Prop :=
  ∀ n, (P16035498150001581088.a n : ℤ) = A266001 (n + 1)

end A266001

/-! ## A266001.P9734717921809985355

`eq[sinh(A077267(n)), A160380(4*n+1)]`
-/

namespace A266001.P9734717921809985355
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sinh (A077267 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160380 (4 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A266001.P9734717921809985355

namespace A266001

/-- `eq[sinh(A077267(n)), A160380(4*n+1)]` -/
def P9734717921809985355.Spec : Prop :=
  ∀ n, (P9734717921809985355.a n : ℤ) = A266001 (n + 1)

end A266001

/-!
# A266002: Positions in Pi, e, and the Golden Ratio indicate a common digit.

The programs for A266002, there is no canonical definition to state claims against.
-/

/-! ## A266002.P6435777540872694714

`A090230(n)+1`
-/

namespace A266002.P6435777540872694714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090230 n + 1

end

end A266002.P6435777540872694714

/-! ## A266002.P7500098924606553381

`A020725(A090230(n))`
-/

namespace A266002.P7500098924606553381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A090230 n).toNat

end

end A266002.P7500098924606553381

/-! ## A266002.P13383364172429797704

`A028242(2*A090230(n))`
-/

namespace A266002.P13383364172429797704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A090230 n).toNat

end

end A266002.P13383364172429797704

/-!
# A266003: Least nonnegative integer y such that n = x^4 - y^3 + z^2 for some nonnegative integers x and z, or -1 if no such y exists.

The programs for A266003, there is no canonical definition to state claims against.
-/

/-! ## A266003.P17300798703463681206

`A326783(and(n, 2*n)!)`
-/

namespace A266003.P17300798703463681206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326783 (Nat.factorial (Nat.land n (2 * n)))

end

end A266003.P17300798703463681206

/-! ## A266003.P17316304507394611058

`A181391(n^and(n, 2*n))`
-/

namespace A266003.P17316304507394611058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181391 (n ^ Nat.land n (2 * n))

end

end A266003.P17316304507394611058

/-! ## A266003.P8998631585862156104

`A138358(2+a(n-1))` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=0, a(5)=0`
-/

namespace A266003.P8998631585862156104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 0, 0] fun n a =>
  A138358 (2 + a (n - 1)).toNat

end

end A266003.P8998631585862156104

/-!
# A266005: Numbers n = p_1^s_1...p_m^s_m such that (p_i^s_i - 1) | n for all 0<i<=m.

The programs for A266005, there is no canonical definition to state claims against.
-/

/-! ## A266005.P4999297610994273552

`∩[A375590(n+1), A377950(n+1)]`
-/

namespace A266005.P4999297610994273552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375590 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266005.P4999297610994273552

/-! ## A266005.P11213581140770874505

`∩[A174873(n+1), A341858(n+1)]`
-/

namespace A266005.P11213581140770874505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341858 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266005.P11213581140770874505

/-! ## A266005.P8218718203431333360

`∩[A325706(n+1), A341858(n+1)]`
-/

namespace A266005.P8218718203431333360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341858 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266005.P8218718203431333360

/-!
# A266006: Number of n X n integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266006, there is no canonical definition to state claims against.
-/

/-! ## A266006.P17472105388015499811

`A266012(∑[4*n]+1)`
-/

namespace A266006.P17472105388015499811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266006.P17472105388015499811

/-!
# A266007: Number of n X 3 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266007, the canonical program `A266007.P14972565227588360910` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266007 has offset 1).

The definition of A266007 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266007.P14972565227588360910

`ogf((2+4x^2)/(1-x-4x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266007

/-- `ogf((2+4x^2)/(1-x-4x^3))` -/
def P14972565227588360910.Spec : Prop :=
  ∀ n, P14972565227588360910.a n = A266007 (n + 1)

theorem P14972565227588360910.correct : P14972565227588360910.Spec := by
  intro n
  simp only [A266007, Nat.add_sub_cancel]

end A266007

/-! ## A266007.P14819523112823370925

`a(n-1)+4*a(n-3)` with `a(0)=2, a(1)=2, a(2)=6`
-/

namespace A266007.P14819523112823370925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 6] fun n a =>
  a (n - 1) + 4 * a (n - 3)

end

end A266007.P14819523112823370925

namespace A266007

/-- `a(n-1)+4*a(n-3)` -/
def P14819523112823370925.Spec : Prop :=
  ∀ n, (P14819523112823370925.a n : ℤ) = A266007 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14819523112823370925.correct : P14819523112823370925.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266007, Nat.add_sub_cancel, A266007.P14819523112823370925.a, A266007.P14972565227588360910.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266007

/-! ## A266007.P3286964309667695417

`a(n-1)+lcm(8, a(n-3))` with `a(0)=2, a(1)=2, a(2)=6`
-/

namespace A266007.P3286964309667695417
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 6] fun n a =>
  a (n - 1) + Nat.lcm 8 (a (n - 3))

end

end A266007.P3286964309667695417

namespace A266007

/-- `a(n-1)+lcm(8, a(n-3))` -/
def P3286964309667695417.Spec : Prop :=
  ∀ n, (P3286964309667695417.a n : ℤ) = A266007 (n + 1)

end A266007

/-! ## A266007.P9135011531316849632

`2^(n+1)-A122946(n+1)`
-/

namespace A266007.P9135011531316849632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A122946 (n + 1)

end

end A266007.P9135011531316849632

namespace A266007

/-- `2^(n+1)-A122946(n+1)` -/
def P9135011531316849632.Spec : Prop :=
  ∀ n, P9135011531316849632.a n = A266007 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9135011531316849632.correct : P9135011531316849632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266007] [A266007.P9135011531316849632.a, A266007.P14972565227588360910.a] [A122946, A122946.P4360769733323283658.a]

end A266007

/-! ## A266007.P13511244408742983727

`2*(a(n-1)-A001607(n))` with `a(0)=2`
-/

namespace A266007.P13511244408742983727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * (a (n - 1) - A001607 n)

end

end A266007.P13511244408742983727

namespace A266007

/-- `2*(a(n-1)-A001607(n))` -/
def P13511244408742983727.Spec : Prop :=
  ∀ n, P13511244408742983727.a n = A266007 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13511244408742983727.correct : P13511244408742983727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266007] [A266007.P13511244408742983727.a, A266007.P14972565227588360910.a] [A001607, A001607.P10841151072452066061.a]

end A266007

/-! ## A266007.P9017077701715412711

`A089977(n+1)+A089977(n)`
-/

namespace A266007.P9017077701715412711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089977 (n + 1) + A089977 n

end

end A266007.P9017077701715412711

namespace A266007

/-- `A089977(n+1)+A089977(n)` -/
def P9017077701715412711.Spec : Prop :=
  ∀ n, P9017077701715412711.a n = A266007 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9017077701715412711.correct : P9017077701715412711.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266007, Nat.add_sub_cancel, A266007.P9017077701715412711.a, A266007.P14972565227588360910.a, A089977, A089977.P8813238022205222858.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, 0, 4] [1, -1, 0, -4] [1] [1, -1, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -1, 0, -4] [1] [1, -1, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -1, 0, -4] [1] [1, -1, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266007

/-! ## A266007.P5032891891012228018

`abs(Δ[A033999(n)*A089977(n)])`
-/

namespace A266007.P5032891891012228018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A089977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A266007.P5032891891012228018

namespace A266007

/-- `abs(Δ[A033999(n)*A089977(n)])` -/
def P5032891891012228018.Spec : Prop :=
  ∀ n, P5032891891012228018.a n = A266007 (n + 1)

end A266007

/-! ## A266007.P3685667278673337370

`A083318(n+1)-(A122946(n+1)+1)`
-/

namespace A266007.P3685667278673337370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 (n + 1) - (A122946 (n + 1) + 1)

end

end A266007.P3685667278673337370

namespace A266007

/-- `A083318(n+1)-(A122946(n+1)+1)` -/
def P3685667278673337370.Spec : Prop :=
  ∀ n, P3685667278673337370.a n = A266007 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3685667278673337370.correct : P3685667278673337370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266007] [A266007.P3685667278673337370.a, A266007.P14972565227588360910.a] [A083318, A083318.P12261063635234226654.a, A122946, A122946.P4360769733323283658.a]

end A266007

/-! ## A266007.P6417418127255017080

`A097334(n+1)+A122946(n+1)-A097334(n)`
-/

namespace A266007.P6417418127255017080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097334 (n + 1) + (A122946 (n + 1) - A097334 n)

end

end A266007.P6417418127255017080

namespace A266007

/-- `A097334(n+1)+A122946(n+1)-A097334(n)` -/
def P6417418127255017080.Spec : Prop :=
  ∀ n, P6417418127255017080.a n = A266007 (n + 1)

end A266007

/-! ## A266007.P611597961556237124

`Δ[A000051(n)+A097334(n)/2]`
-/

namespace A266007.P611597961556237124
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000051 n : ℚ) + (A097334 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266007.P611597961556237124

namespace A266007

/-- `Δ[A000051(n)+A097334(n)/2]` -/
def P611597961556237124.Spec : Prop :=
  ∀ n, P611597961556237124.a n = (A266007 (n + 1) : ℚ)

end A266007

/-! ## A266007.P4283212925338883678

`Δ[A000079(n)+A097334(n)/2]`
-/

namespace A266007.P4283212925338883678
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) + (A097334 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266007.P4283212925338883678

namespace A266007

/-- `Δ[A000079(n)+A097334(n)/2]` -/
def P4283212925338883678.Spec : Prop :=
  ∀ n, P4283212925338883678.a n = (A266007 (n + 1) : ℚ)

end A266007

/-! ## A266007.P17619151215127775725

`Δ[A052548(n)+A097334(n)/2]`
-/

namespace A266007.P17619151215127775725
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052548 n : ℚ) + (A097334 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266007.P17619151215127775725

namespace A266007

/-- `Δ[A052548(n)+A097334(n)/2]` -/
def P17619151215127775725.Spec : Prop :=
  ∀ n, P17619151215127775725.a n = (A266007 (n + 1) : ℚ)

end A266007

/-!
# A266008: Number of n X 4 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266008, the canonical program `A266008.P4738884288798729973` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266008 has offset 1).

The definition of A266008 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 449 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266008.P16034606247493295655

`ogf((1+5x+5x^2-2x^3)/(1+x-3x^2-3x^3+x^4))`
-/

namespace A266008.P16034606247493295655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 5, -2] [1, 1, -3, -3, 1] n

end

end A266008.P16034606247493295655

namespace A266008

/-- `ogf((1+5x+5x^2-2x^3)/(1+x-3x^2-3x^3+x^4))` -/
def P16034606247493295655.Spec : Prop :=
  ∀ n, P16034606247493295655.a n = A266008 (n + 1)

end A266008

/-! ## A266008.P4738884288798729973

`Δ[A180046(2*n+3)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A266008

/-- `Δ[A180046(2*n+3)]` -/
def P4738884288798729973.Spec : Prop :=
  ∀ n, P4738884288798729973.a n = A266008 (n + 1)

theorem P4738884288798729973.correct : P4738884288798729973.Spec := by
  intro n
  simp only [A266008, Nat.add_sub_cancel]

end A266008

/-! ## A266008.P4024604132198189998

`A266012(∑[n+4]+3)`
-/

namespace A266008.P4024604132198189998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A266008.P4024604132198189998

namespace A266008

/-- `A266012(∑[n+4]+3)` -/
def P4024604132198189998.Spec : Prop :=
  ∀ n, P4024604132198189998.a n = A266008 (n + 1)

end A266008

/-!
# A266009: Number of n X 5 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266009, the canonical program `A266009.P9981227741064313148` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266009 has offset 1).

The definition of A266009 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266009.P9981227741064313148

`ogf((1+2x+x^2-2x^3-4x^4-6x^5-3x^6+4x^7-5x^8+2x^9-x^10+x^11)/(1-2x-2x^2+x^3-2x^4+3x^5+x^6))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266009

/-- `ogf((1+2x+x^2-2x^3-4x^4-6x^5-3x^6+4x^7-5x^8+2x^9-x^10+x^11)/(1-2x-2x^2+x^3-2x^4+3x^5+x^6))` -/
def P9981227741064313148.Spec : Prop :=
  ∀ n, P9981227741064313148.a n = A266009 (n + 1)

theorem P9981227741064313148.correct : P9981227741064313148.Spec := by
  intro n
  simp only [A266009, Nat.add_sub_cancel]

end A266009

/-! ## A266009.P16697525042302213987

`A266012(∑[n+5]+6)`
-/

namespace A266009.P16697525042302213987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A266009.P16697525042302213987

namespace A266009

/-- `A266012(∑[n+5]+6)` -/
def P16697525042302213987.Spec : Prop :=
  ∀ n, P16697525042302213987.a n = A266009 (n + 1)

end A266009

/-!
# A266010: Number of nX6 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266010, there is no canonical definition to state claims against.
-/

/-! ## A266010.P5004567410835703275

`A266012(∑[a(n-1)+1]+7)` with `a(0)=9, a(1)=7`
-/

namespace A266010.P5004567410835703275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [9, 7] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A266010.P5004567410835703275

/-!
# A266011: Number of n X 7 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266011, there is no canonical definition to state claims against.
-/

/-! ## A266011.P6414106389652412417

`A266012(A055999(n+4))`
-/

namespace A266011.P6414106389652412417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (A055999 (n + 4)).toNat

end

end A266011.P6414106389652412417

/-!
# A266012: T(n,k)=Number of nXk integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266012, there is no canonical definition to state claims against.
-/

/-! ## A266012.P12211836981582528381

`(A265991(n+1)^A069010(n))%p?[A153249(n)]`
-/

namespace A266012.P12211836981582528381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153249 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A265991 (n + 1) : ℚ) ^ (A069010 n : ℤ))) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A266012.P12211836981582528381

/-! ## A266012.P104616460854706045

`A265991(n+1)^A009194(A111314(n))`
-/

namespace A266012.P104616460854706045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A265991 (n + 1) : ℚ) ^ (A009194 (A111314 n).toNat : ℤ)

end

end A266012.P104616460854706045

/-!
# A266013: Number of 3Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266013, there is no canonical definition to state claims against.
-/

/-! ## A266013.P5962725826769145850

`A266012(∑[n+2]+4)`
-/

namespace A266013.P5962725826769145850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A266013.P5962725826769145850

/-!
# A266014: Number of 4Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266014, there is no canonical definition to state claims against.
-/

/-! ## A266014.P8060212481166958904

`A266012(∑[a(n-1)+1]+7)` with `a(0)=3`
-/

namespace A266014.P8060212481166958904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A266014.P8060212481166958904

/-!
# A266015: Number of 5Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266015, there is no canonical definition to state claims against.
-/

/-! ## A266015.P4567657054181670229

`A266012(∑[a(n-1)+1]+7)` with `a(0)=4, a(1)=9, a(2)=6`
-/

namespace A266015.P4567657054181670229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 9, 6] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A266015.P4567657054181670229

/-!
# A266016: Number of 6 X n integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266016, there is no canonical definition to state claims against.
-/

/-! ## A266016.P16996190800158944519

`A266012(∑[n+5]+16)`
-/

namespace A266016.P16996190800158944519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A266016.P16996190800158944519

/-!
# A266017: Number of 7 X n integer arrays with each element equal to the number of horizontal and antidiagonal neighbors equal to itself.

The programs for A266017, there is no canonical definition to state claims against.
-/

/-! ## A266017.P15754574064768718763

`A266012(A167487(n+5))`
-/

namespace A266017.P15754574064768718763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266012 (A167487 (n + 5)).toNat

end

end A266017.P15754574064768718763

/-!
# A266018: Number of n X n integer arrays with each element equal to the number of horizontal, vertical and antidiagonal neighbors exactly one smaller than itself.

The programs for A266018, there is no canonical definition to state claims against.
-/

/-! ## A266018.P11572565319896423148

`A266025(∑[4*n]+1)`
-/

namespace A266018.P11572565319896423148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266018.P11572565319896423148

/-! ## A266018.P15340357612786606752

`record[A266025(Δ[A235355(n)])]`
-/

namespace A266018.P15340357612786606752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266018.P15340357612786606752

/-! ## A266018.P6572612333935707353

`record[A003982(n)*A266025(n+1)]`
-/

namespace A266018.P6572612333935707353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A266025 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266018.P6572612333935707353

/-!
# A266019: Number of nX2 integer arrays with each element equal to the number of horizontal, vertical and antidiagonal neighbors exactly one smaller than itself.

The programs for A266019, there is no canonical definition to state claims against.
-/

/-! ## A266019.P6454817220525883333

`A266025(∑[1+n]+2)`
-/

namespace A266019.P6454817220525883333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A266019.P6454817220525883333

/-! ## A266019.P18040406712008155376

`record[A266025(n+3)/A159841(n)]`
-/

namespace A266019.P18040406712008155376
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266025 (n + 3) : ℚ) / (A159841 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266019.P18040406712008155376

/-! ## A266019.P8254350297059261919

`record[A266025(n+3)/A266033(n+1)]`
-/

namespace A266019.P8254350297059261919
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266025 (n + 3) : ℚ) / (A266033 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266019.P8254350297059261919

/-! ## A266019.P7235424250365950910

`record[A266025(n+3)/A266101(n+1)]`
-/

namespace A266019.P7235424250365950910
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266025 (n + 3) : ℚ) / (A266101 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266019.P7235424250365950910

/-! ## A266019.P1748099590093565226

`record[gcd(A256117(n+1), A266025(n+3))]`
-/

namespace A266019.P1748099590093565226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A256117 (n + 1)) (A266025 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266019.P1748099590093565226

/-!
# A266020: Number of nX3 integer arrays with each element equal to the number of horizontal, vertical and antidiagonal neighbors exactly one smaller than itself.

The programs for A266020, there is no canonical definition to state claims against.
-/

/-! ## A266020.P8108092050693531890

`A266025(∑[n+2]+4)`
-/

namespace A266020.P8108092050693531890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A266020.P8108092050693531890

/-! ## A266020.P2891179553614142470

`record[A266025(A130270(n+1)+3)]`
-/

namespace A266020.P2891179553614142470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (A130270 (n + 1) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266020.P2891179553614142470

/-!
# A266021: Number of nX4 integer arrays with each element equal to the number of horizontal, vertical and antidiagonal neighbors exactly one smaller than itself.

The programs for A266021, there is no canonical definition to state claims against.
-/

/-! ## A266021.P17503566029186713692

`A266025(A141214(n)+7)`
-/

namespace A266021.P17503566029186713692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (A141214 n + 7).toNat

end

end A266021.P17503566029186713692

/-! ## A266021.P2475574203450418903

`A266025(A141214(n+1))`
-/

namespace A266021.P2475574203450418903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (A141214 (n + 1)).toNat

end

end A266021.P2475574203450418903

/-!
# A266022: Number of nX5 integer arrays with each element equal to the number of horizontal, vertical and antidiagonal neighbors exactly one smaller than itself.

The programs for A266022, there is no canonical definition to state claims against.
-/

/-! ## A266022.P11649410281485384514

`A266025(∑[n+4]+11)`
-/

namespace A266022.P11649410281485384514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A266022.P11649410281485384514

/-!
# A266023: Number of nX6 integer arrays with each element equal to the number of horizontal, vertical and antidiagonal neighbors exactly one smaller than itself.

The programs for A266023, there is no canonical definition to state claims against.
-/

/-! ## A266023.P8818513709467389098

`A266025(A166136(n+4))`
-/

namespace A266023.P8818513709467389098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (A166136 (n + 4)).toNat

end

end A266023.P8818513709467389098

/-! ## A266023.P14305930125187662302

`A266025(A374007(n+1))`
-/

namespace A266023.P14305930125187662302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (A374007 (n + 1)).toNat

end

end A266023.P14305930125187662302

/-!
# A266024: Number of nX7 integer arrays with each element equal to the number of horizontal, vertical and antidiagonal neighbors exactly one smaller than itself.

The programs for A266024, there is no canonical definition to state claims against.
-/

/-! ## A266024.P18094226899487700523

`A266025(A056119(n)+28)`
-/

namespace A266024.P18094226899487700523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (A056119 n + 28).toNat

end

end A266024.P18094226899487700523

/-! ## A266024.P9275407196132861085

`A266025(A374008(n+1))`
-/

namespace A266024.P9275407196132861085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266025 (A374008 (n + 1)).toNat

end

end A266024.P9275407196132861085

/-!
# A266025: T(n,k)=Number of nXk integer arrays with each element equal to the number of horizontal, vertical and antidiagonal neighbors exactly one smaller than itself.

The programs for A266025, there is no canonical definition to state claims against.
-/

/-! ## A266025.P3204430530967371767

`∑{d}[A295943(A088153(n)!+n), A006530(#)]`
-/

namespace A266025.P3204430530967371767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295943 (Nat.factorial (A088153 n).toNat + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A006530 d

end

end A266025.P3204430530967371767

/-!
# A266026: Number of n X n integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266026, there is no canonical definition to state claims against.
-/

/-! ## A266026.P3331613498435501908

`A266033(∑[4*n]+1)`
-/

namespace A266026.P3331613498435501908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266026.P3331613498435501908

/-!
# A266027: Number of n X 2 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266027, the canonical program `A266027.P10363229441075989749` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266027 has offset 1).

The definition of A266027 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266027.P10670732755705670022

`ogf((3+2x+x^2)/(1-3x-7x^2-7x^3+x^4))`
-/

namespace A266027.P10670732755705670022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2, 1] [1, -3, -7, -7, 1] n

end

end A266027.P10670732755705670022

namespace A266027

/-- `ogf((3+2x+x^2)/(1-3x-7x^2-7x^3+x^4))` -/
def P10670732755705670022.Spec : Prop :=
  ∀ n, P10670732755705670022.a n = A266027 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10670732755705670022.correct : P10670732755705670022.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266027, Nat.add_sub_cancel, A266027.P10670732755705670022.a, A266027.P10363229441075989749.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266027

/-! ## A266027.P10363229441075989749

`3*a(n-1)+7*a(n-2)+7*a(n-3)-a(n-4)` with `a(0)=3, a(1)=11, a(2)=55, a(3)=263`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266027

/-- `3*a(n-1)+7*a(n-2)+7*a(n-3)-a(n-4)` -/
def P10363229441075989749.Spec : Prop :=
  ∀ n, P10363229441075989749.a n = A266027 (n + 1)

theorem P10363229441075989749.correct : P10363229441075989749.Spec := by
  intro n
  simp only [A266027, Nat.add_sub_cancel]

end A266027

/-! ## A266027.P6128361173486802985

`A196423(2*(1+n))`
-/

namespace A266027.P6128361173486802985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196423 (2 * (1 + n))

end

end A266027.P6128361173486802985

namespace A266027

/-- `A196423(2*(1+n))` -/
def P6128361173486802985.Spec : Prop :=
  ∀ n, P6128361173486802985.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P17717823798786585068

`record[A196423(abs(xor(n, -2)))]`
-/

namespace A266027.P17717823798786585068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196423 |Int.xor (n : ℤ) (-2)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266027.P17717823798786585068

namespace A266027

/-- `record[A196423(abs(xor(n, -2)))]` -/
def P17717823798786585068.Spec : Prop :=
  ∀ n, P17717823798786585068.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P4592689468484872558

`record[A196423(A003417(n))]`
-/

namespace A266027.P4592689468484872558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196423 (A003417 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266027.P4592689468484872558

namespace A266027

/-- `record[A196423(A003417(n))]` -/
def P4592689468484872558.Spec : Prop :=
  ∀ n, P4592689468484872558.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P13054115146168758896

`record[A196423(A133265(n))]`
-/

namespace A266027.P13054115146168758896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196423 (A133265 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266027.P13054115146168758896

namespace A266027

/-- `record[A196423(A133265(n))]` -/
def P13054115146168758896.Spec : Prop :=
  ∀ n, P13054115146168758896.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P7725550700772268664

`record[A196423(Δ[A236453(n)])]`
-/

namespace A266027.P7725550700772268664
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236453 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196423 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266027.P7725550700772268664

namespace A266027

/-- `record[A196423(Δ[A236453(n)])]` -/
def P7725550700772268664.Spec : Prop :=
  ∀ n, P7725550700772268664.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P3742288206917171540

`record[A196423(A014681(n+1))]`
-/

namespace A266027.P3742288206917171540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196423 (A014681 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266027.P3742288206917171540

namespace A266027

/-- `record[A196423(A014681(n+1))]` -/
def P3742288206917171540.Spec : Prop :=
  ∀ n, P3742288206917171540.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P6375717286784548775

`record[A196423(A103889(n+1))]`
-/

namespace A266027.P6375717286784548775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196423 (A103889 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266027.P6375717286784548775

namespace A266027

/-- `record[A196423(A103889(n+1))]` -/
def P6375717286784548775.Spec : Prop :=
  ∀ n, P6375717286784548775.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P1874983585592939401

`A232162(2*(n+1))+A214663(2*n+1)`
-/

namespace A266027.P1874983585592939401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232162 (2 * (n + 1)) + A214663 (2 * n + 1)

end

end A266027.P1874983585592939401

namespace A266027

/-- `A232162(2*(n+1))+A214663(2*n+1)` -/
def P1874983585592939401.Spec : Prop :=
  ∀ n, P1874983585592939401.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P9932418578300684277

`A232164(2*(n+1))+A232162(2*(n+1))`
-/

namespace A266027.P9932418578300684277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232164 (2 * (n + 1)) + A232162 (2 * (n + 1))

end

end A266027.P9932418578300684277

namespace A266027

/-- `A232164(2*(n+1))+A232162(2*(n+1))` -/
def P9932418578300684277.Spec : Prop :=
  ∀ n, P9932418578300684277.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P15024663636574145516

`A232165(2*n+1)+A232165(2*(n+1))`
-/

namespace A266027.P15024663636574145516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232165 (2 * n + 1) + A232165 (2 * (n + 1))

end

end A266027.P15024663636574145516

namespace A266027

/-- `A232165(2*n+1)+A232165(2*(n+1))` -/
def P15024663636574145516.Spec : Prop :=
  ∀ n, P15024663636574145516.a n = A266027 (n + 1)

end A266027

/-! ## A266027.P4095986670625959396

`A196423(A103517(n))+A000038(n)`
-/

namespace A266027.P4095986670625959396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196423 (A103517 n).toNat + A000038 n

end

end A266027.P4095986670625959396

namespace A266027

/-- `A196423(A103517(n))+A000038(n)` -/
def P4095986670625959396.Spec : Prop :=
  ∀ n, P4095986670625959396.a n = A266027 (n + 1)

end A266027

/-!
# A266028: Number of n X 3 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266028, the canonical program `A266028.P7723647992248461995` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266028 has offset 1).

The definition of A266028 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266028.P7723647992248461995

`ogf((5+25x+x^2-76x^3)/(1-5x-46x^2-6x^3+72x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266028

/-- `ogf((5+25x+x^2-76x^3)/(1-5x-46x^2-6x^3+72x^4))` -/
def P7723647992248461995.Spec : Prop :=
  ∀ n, P7723647992248461995.a n = A266028 (n + 1)

theorem P7723647992248461995.correct : P7723647992248461995.Spec := by
  intro n
  simp only [A266028, Nat.add_sub_cancel]

end A266028

/-! ## A266028.P12179061235291968599

`A266033(∑[n+3]+1)`
-/

namespace A266028.P12179061235291968599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266028.P12179061235291968599

namespace A266028

/-- `A266033(∑[n+3]+1)` -/
def P12179061235291968599.Spec : Prop :=
  ∀ n, P12179061235291968599.a n = A266028 (n + 1)

end A266028

/-! ## A266028.P16756627240106199048

`record[ratio[A266033(A130297(n+1))]]`
-/

namespace A266028.P16756627240106199048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (A130297 (n + 1)).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266028.P16756627240106199048

namespace A266028

/-- `record[ratio[A266033(A130297(n+1))]]` -/
def P16756627240106199048.Spec : Prop :=
  ∀ n, P16756627240106199048.a n = (A266028 (n + 1) : ℚ)

end A266028

/-!
# A266029: Number of nX4 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266029, there is no canonical definition to state claims against.
-/

/-! ## A266029.P1467710371609497209

`A266033(∑[n+3]+n+4)`
-/

namespace A266029.P1467710371609497209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 4))

end

end A266029.P1467710371609497209

/-!
# A266030: Number of nX5 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266030, there is no canonical definition to state claims against.
-/

/-! ## A266030.P7565563813820213191

`A266033(eq[4, A193592(n)])`
-/

namespace A266030.P7565563813820213191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266030.P7565563813820213191

/-!
# A266031: Number of nX6 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266031, there is no canonical definition to state claims against.
-/

/-! ## A266031.P8719131870976030394

`A266033(A052905(n+3))`
-/

namespace A266031.P8719131870976030394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (A052905 (n + 3)).toNat

end

end A266031.P8719131870976030394

/-!
# A266032: Number of nX7 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266032, there is no canonical definition to state claims against.
-/

/-! ## A266032.P3491567117481586142

`A266033(A055999(n+4))`
-/

namespace A266032.P3491567117481586142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (A055999 (n + 4)).toNat

end

end A266032.P3491567117481586142

/-!
# A266034: Number of 2Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266034, there is no canonical definition to state claims against.
-/

/-! ## A266034.P16158513603080407845

`A266033(∑[n+1]+2)`
-/

namespace A266034.P16158513603080407845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A266034.P16158513603080407845

/-! ## A266034.P15254165387803589544

`record[gcd(A097230(n), A266033(n+1))]`
-/

namespace A266034.P15254165387803589544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097230 n) (A266033 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266034.P15254165387803589544

/-!
# A266035: Number of 3Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266035, there is no canonical definition to state claims against.
-/

/-! ## A266035.P643514893544221445

`A266033(∑[n+2]+4)`
-/

namespace A266035.P643514893544221445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A266035.P643514893544221445

/-!
# A266036: Number of 4Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266036, there is no canonical definition to state claims against.
-/

/-! ## A266036.P6408638775898936018

`A266033(A141214(n)+7)`
-/

namespace A266036.P6408638775898936018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (A141214 n + 7).toNat

end

end A266036.P6408638775898936018

/-!
# A266037: Number of 5 X n integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266037, there is no canonical definition to state claims against.
-/

/-! ## A266037.P16805866557130542044

`A266033(A167499(3+n))`
-/

namespace A266037.P16805866557130542044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (A167499 (3 + n)).toNat

end

end A266037.P16805866557130542044

/-!
# A266038: Number of 6Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266038, there is no canonical definition to state claims against.
-/

/-! ## A266038.P14919173993718600668

`A266033(A166136(n+4))`
-/

namespace A266038.P14919173993718600668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (A166136 (n + 4)).toNat

end

end A266038.P14919173993718600668

/-!
# A266039: Number of 7Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than itself.

The programs for A266039, there is no canonical definition to state claims against.
-/

/-! ## A266039.P4053730097962451011

`A266033(eq[11, A066657(n)])`
-/

namespace A266039.P4053730097962451011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266033 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266039.P4053730097962451011

/-!
# A266040: Number of nX2 arrays containing 2 copies of 0..n-1 with no element plus any vertical or antidiagonal neighbor equal to n-1.

The programs for A266040, there is no canonical definition to state claims against.
-/

/-! ## A266040.P17003850862674087481

`A266042(∑[n+2])`
-/

namespace A266040.P17003850862674087481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266042 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266040.P17003850862674087481

/-!
# A266041: Number of nX3 arrays containing 3 copies of 0..n-1 with no element plus any vertical or antidiagonal neighbor equal to n-1.

The programs for A266041, there is no canonical definition to state claims against.
-/

/-! ## A266041.P9471443401126136021

`A266042(∑[n+3]+1)`
-/

namespace A266041.P9471443401126136021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266042 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266041.P9471443401126136021

/-!
# A266042: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with no element plus any vertical or antidiagonal neighbor equal to n-1.

The programs for A266042, there is no canonical definition to state claims against.
-/

/-! ## A266042.P8485674166659494805

`A351846(A266291(n+1)²*A193734(n))`
-/

namespace A266042.P8485674166659494805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351846 (A266291 (n + 1) ^ 2 * A193734 n).toNat

end

end A266042.P8485674166659494805

/-! ## A266042.P2595476958545341719

`A177886(A193734(n))`
-/

namespace A266042.P2595476958545341719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177886 (A193734 n).toNat

end

end A266042.P2595476958545341719

/-! ## A266042.P8681890845858085875

`A274710(n*A131689(n))`
-/

namespace A266042.P8681890845858085875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274710 ((n : ℤ) * A131689 n).toNat

end

end A266042.P8681890845858085875

/-! ## A266042.P15741425276829500203

`A379305(A135313(n))+A010054(n)`
-/

namespace A266042.P15741425276829500203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379305 (A135313 n).toNat + A010054 n

end

end A266042.P15741425276829500203

/-! ## A266042.P9353397871766988832

`A357641(A103438(n)^A330942(n))`
-/

namespace A266042.P9353397871766988832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357641 (SequenceMachineLib.roundAway ((A103438 n : ℚ) ^ (A330942 n : ℤ))).toNat

end

end A266042.P9353397871766988832

/-!
# A266043: Number of 3Xn arrays containing n copies of 0..3-1 with no element plus any vertical or antidiagonal neighbor equal to 3-1.

The programs for A266043, there is no canonical definition to state claims against.
-/

/-! ## A266043.P17542135411438914653

`A266042(∑[n+2]+4)`
-/

namespace A266043.P17542135411438914653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266042 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A266043.P17542135411438914653

/-!
# A266044: Number of 4Xn arrays containing n copies of 0..4-1 with no element plus any vertical or antidiagonal neighbor equal to 4-1.

The programs for A266044, there is no canonical definition to state claims against.
-/

/-! ## A266044.P9551234611261112889

`A266042(∑[n+3]+7)`
-/

namespace A266044.P9551234611261112889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266042 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A266044.P9551234611261112889

/-!
# A266045: Number of 5Xn arrays containing n copies of 0..5-1 with no element plus any vertical or antidiagonal neighbor equal to 5-1.

The programs for A266045, there is no canonical definition to state claims against.
-/

/-! ## A266045.P13375800023743731297

`A266042(A167499(n+3))`
-/

namespace A266045.P13375800023743731297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266042 (A167499 (n + 3)).toNat

end

end A266045.P13375800023743731297

/-!
# A266046: Real part of Q^n, where Q is the quaternion 2 + j + k.

The programs for A266046, the canonical program `A266046.P18004011919526208187` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266046 has offset 0).

The definition of A266046 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266046.P10838287539630166453

`ogf((1-2x)/(1-4x+6x^2))`
-/

namespace A266046.P10838287539630166453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -4, 6] n

end

end A266046.P10838287539630166453

namespace A266046

/-- `ogf((1-2x)/(1-4x+6x^2))` -/
def P10838287539630166453.Spec : Prop :=
  ∀ n, P10838287539630166453.a n = A266046 n

/-- Found by the tactic `generating_function`. -/
theorem P10838287539630166453.correct : P10838287539630166453.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266046, Nat.add_sub_cancel, A266046.P10838287539630166453.a, A266046.P18004011919526208187.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266046

/-! ## A266046.P18004011919526208187

`4*a(n-1)-6*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266046

/-- `4*a(n-1)-6*a(n-2)` -/
def P18004011919526208187.Spec : Prop :=
  ∀ n, P18004011919526208187.a n = A266046 n

theorem P18004011919526208187.correct : P18004011919526208187.Spec := by
  intro n
  simp only [A266046]

end A266046

/-! ## A266046.P11934574081576274753

`Δ[A190965(n)]-A190965(n)`
-/

namespace A266046.P11934574081576274753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190965 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A190965 n

end

end A266046.P11934574081576274753

namespace A266046

/-- `Δ[A190965(n)]-A190965(n)` -/
def P11934574081576274753.Spec : Prop :=
  ∀ n, P11934574081576274753.a n = A266046 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11934574081576274753.correct : P11934574081576274753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266046] [A266046.P11934574081576274753.f1, A266046.P11934574081576274753.a, A266046.P18004011919526208187.a] [A190965, A190965.P3443584317203578192.a]

end A266046

/-! ## A266046.P14014423553395312798

`A190965(n+1)-2*A190965(n)`
-/

namespace A266046.P14014423553395312798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190965 (n + 1) - 2 * A190965 n

end

end A266046.P14014423553395312798

namespace A266046

/-- `A190965(n+1)-2*A190965(n)` -/
def P14014423553395312798.Spec : Prop :=
  ∀ n, P14014423553395312798.a n = A266046 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14014423553395312798.correct : P14014423553395312798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266046] [A266046.P14014423553395312798.a, A266046.P18004011919526208187.a] [A190965, A190965.P3443584317203578192.a]

end A266046

/-! ## A266046.P15470448255765847359

`Δ[A190965(n+1)/3]`
-/

namespace A266046.P15470448255765847359
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190965 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266046.P15470448255765847359

namespace A266046

/-- `Δ[A190965(n+1)/3]` -/
def P15470448255765847359.Spec : Prop :=
  ∀ n, P15470448255765847359.a n = (A266046 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15470448255765847359.correct : P15470448255765847359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266046] [A266046.P15470448255765847359.f1, A266046.P15470448255765847359.a, A266046.P18004011919526208187.a] [A190965, A190965.P3443584317203578192.a]

end A266046

/-! ## A266046.P10472037723068495060

`∑{#}[n, C(n, #)*A087455(#)]`
-/

namespace A266046.P10472037723068495060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A087455 k

end

end A266046.P10472037723068495060

namespace A266046

/-- `∑{#}[n, C(n, #)*A087455(#)]` -/
def P10472037723068495060.Spec : Prop :=
  ∀ n, P10472037723068495060.a n = A266046 n

end A266046

/-!
# A266047: Smallest integers of each prime signature of prime factorization palindromes (A265640).

The programs for A266047, there is no canonical definition to state claims against.
-/

/-! ## A266047.P539120262810798948

`filter[A265640(n+1), A322585(#)]`
-/

namespace A266047.P539120262810798948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A266047.P539120262810798948

/-! ## A266047.P13843255891717233337

`∩[A025487(n+1), A265640(n+1)]`
-/

namespace A266047.P13843255891717233337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266047.P13843255891717233337

/-! ## A266047.P10968189384029265046

`∩[A265640(n+1), A333964(n+1)]`
-/

namespace A266047.P10968189384029265046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266047.P10968189384029265046

/-! ## A266047.P10125786595526043839

`∩[A265640(n+1), A178799(n)+a(n-1)]` with `a(0)=1`
-/

namespace A266047.P10125786595526043839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A178799 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266047.P10125786595526043839

/-! ## A266047.P9090058678134464618

`record[A328479(A265640(n+1))]`
-/

namespace A266047.P9090058678134464618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328479 (A265640 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266047.P9090058678134464618

/-!
# A266048: Number of n X n integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266048, there is no canonical definition to state claims against.
-/

/-! ## A266048.P15045804209659335883

`A266055(∑[4*n]+1)`
-/

namespace A266048.P15045804209659335883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266048.P15045804209659335883

/-! ## A266048.P14648500581241080531

`record[A266055(A330613(n+1))]`
-/

namespace A266048.P14648500581241080531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266048.P14648500581241080531

/-! ## A266048.P10844318905320238917

`record[A003982(n)*A266055(n+1)]`
-/

namespace A266048.P10844318905320238917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A266055 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266048.P10844318905320238917

/-!
# A266049: Number of n X 2 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266049, the canonical program `A266049.P10051631971625544704` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266049 has offset 1).

The definition of A266049 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 148 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266049.P2266140769849630063

`ogf((3-2x-7x^2+x^3)/(1-3x-7x^2-7x^3+x^4))`
-/

namespace A266049.P2266140769849630063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2, -7, 1] [1, -3, -7, -7, 1] n

end

end A266049.P2266140769849630063

namespace A266049

/-- `ogf((3-2x-7x^2+x^3)/(1-3x-7x^2-7x^3+x^4))` -/
def P2266140769849630063.Spec : Prop :=
  ∀ n, P2266140769849630063.a n = A266049 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2266140769849630063.correct : P2266140769849630063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266049, Nat.add_sub_cancel, A266049.P2266140769849630063.a, A266049.P10051631971625544704.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266049

/-! ## A266049.P10051631971625544704

`3*a(n-1)+7*a(n-2)+7*a(n-3)-a(n-4)` with `a(0)=3, a(1)=7, a(2)=35, a(3)=176`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266049

/-- `3*a(n-1)+7*a(n-2)+7*a(n-3)-a(n-4)` -/
def P10051631971625544704.Spec : Prop :=
  ∀ n, P10051631971625544704.a n = A266049 (n + 1)

theorem P10051631971625544704.correct : P10051631971625544704.Spec := by
  intro n
  simp only [A266049, Nat.add_sub_cancel]

end A266049

/-! ## A266049.P4760533021122507458

`A196537(2*(1+n))`
-/

namespace A266049.P4760533021122507458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196537 (2 * (1 + n))

end

end A266049.P4760533021122507458

namespace A266049

/-- `A196537(2*(1+n))` -/
def P4760533021122507458.Spec : Prop :=
  ∀ n, P4760533021122507458.a n = A266049 (n + 1)

end A266049

/-! ## A266049.P12870711028672748924

`record[A196537(A003417(n))]`
-/

namespace A266049.P12870711028672748924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196537 (A003417 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266049.P12870711028672748924

namespace A266049

/-- `record[A196537(A003417(n))]` -/
def P12870711028672748924.Spec : Prop :=
  ∀ n, P12870711028672748924.a n = A266049 (n + 1)

end A266049

/-! ## A266049.P18290019607866186081

`record[A196537(A014681(n+1))]`
-/

namespace A266049.P18290019607866186081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196537 (A014681 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266049.P18290019607866186081

namespace A266049

/-- `record[A196537(A014681(n+1))]` -/
def P18290019607866186081.Spec : Prop :=
  ∀ n, P18290019607866186081.a n = A266049 (n + 1)

end A266049

/-! ## A266049.P16247739561029397205

`record[A196537(A093178(n)+1)]`
-/

namespace A266049.P16247739561029397205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196537 (A093178 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266049.P16247739561029397205

namespace A266049

/-- `record[A196537(A093178(n)+1)]` -/
def P16247739561029397205.Spec : Prop :=
  ∀ n, P16247739561029397205.a n = A266049 (n + 1)

end A266049

/-! ## A266049.P13951447858554493074

`A196537(A103517(n))+A000038(n)`
-/

namespace A266049.P13951447858554493074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196537 (A103517 n).toNat + A000038 n

end

end A266049.P13951447858554493074

namespace A266049

/-- `A196537(A103517(n))+A000038(n)` -/
def P13951447858554493074.Spec : Prop :=
  ∀ n, P13951447858554493074.a n = A266049 (n + 1)

end A266049

/-! ## A266049.P14418384648370132490

`A243094(2*(n+1))-A214663(2*(n+1))`
-/

namespace A266049.P14418384648370132490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243094 (2 * (n + 1)) - A214663 (2 * (n + 1))

end

end A266049.P14418384648370132490

namespace A266049

/-- `A243094(2*(n+1))-A214663(2*(n+1))` -/
def P14418384648370132490.Spec : Prop :=
  ∀ n, P14418384648370132490.a n = A266049 (n + 1)

end A266049

/-! ## A266049.P10042230889194586755

`A243094(2*(n+1))-A232164(2*n+3)`
-/

namespace A266049.P10042230889194586755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243094 (2 * (n + 1)) - A232164 (2 * n + 3)

end

end A266049.P10042230889194586755

namespace A266049

/-- `A243094(2*(n+1))-A232164(2*n+3)` -/
def P10042230889194586755.Spec : Prop :=
  ∀ n, P10042230889194586755.a n = A266049 (n + 1)

end A266049

/-!
# A266050: Number of n X 3 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266050, the canonical program `A266050.P1614792401432881873` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266050 has offset 1).

The definition of A266050 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 271 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266050.P7346356145204020851

`ogf((2+8x-8x^2-6x^3)/(1-2x-2x^2+2x^3+2x^4))`
-/

namespace A266050.P7346356145204020851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 8, -8, -6] [1, -2, -2, 2, 2] n

end

end A266050.P7346356145204020851

namespace A266050

/-- `ogf((2+8x-8x^2-6x^3)/(1-2x-2x^2+2x^3+2x^4))` -/
def P7346356145204020851.Spec : Prop :=
  ∀ n, P7346356145204020851.a n = A266050 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7346356145204020851.correct : P7346356145204020851.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266050, Nat.add_sub_cancel, A266050.P7346356145204020851.a, A266050.P1614792401432881873.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266050

/-! ## A266050.P1614792401432881873

`2*a(n-1)+2*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=2, a(1)=12, a(2)=20, a(3)=54`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266050

/-- `2*a(n-1)+2*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P1614792401432881873.Spec : Prop :=
  ∀ n, P1614792401432881873.a n = A266050 (n + 1)

theorem P1614792401432881873.correct : P1614792401432881873.Spec := by
  intro n
  simp only [A266050, Nat.add_sub_cancel]

end A266050

/-! ## A266050.P14622988103900373998

`A266055(∑[n+3]+1)`
-/

namespace A266050.P14622988103900373998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266050.P14622988103900373998

namespace A266050

/-- `A266055(∑[n+3]+1)` -/
def P14622988103900373998.Spec : Prop :=
  ∀ n, P14622988103900373998.a n = A266050 (n + 1)

end A266050

/-!
# A266051: Number of nX4 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266051, there is no canonical definition to state claims against.
-/

/-! ## A266051.P17744081628527027389

`A266055(A141214(n+1))`
-/

namespace A266051.P17744081628527027389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A141214 (n + 1)).toNat

end

end A266051.P17744081628527027389

/-!
# A266052: Number of nX5 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266052, there is no canonical definition to state claims against.
-/

/-! ## A266052.P13800901409895951778

`A266055(A046691(n+3))`
-/

namespace A266052.P13800901409895951778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A046691 (n + 3)).toNat

end

end A266052.P13800901409895951778

/-!
# A266053: Number of nX6 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266053, there is no canonical definition to state claims against.
-/

/-! ## A266053.P2802802143604156874

`A266055(A052905(n+3))`
-/

namespace A266053.P2802802143604156874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A052905 (n + 3)).toNat

end

end A266053.P2802802143604156874

/-!
# A266054: Number of nX7 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266054, there is no canonical definition to state claims against.
-/

/-! ## A266054.P2630608619857324760

`A266055(A055999(n+4))`
-/

namespace A266054.P2630608619857324760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A055999 (n + 4)).toNat

end

end A266054.P2630608619857324760

/-!
# A266056: Number of 2Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266056, there is no canonical definition to state claims against.
-/

/-! ## A266056.P9022777803487244716

`A266055(∑[n+1]+2)`
-/

namespace A266056.P9022777803487244716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A266056.P9022777803487244716

/-! ## A266056.P15476948305659693333

`record[A266055(A135223(n+1)+2)]`
-/

namespace A266056.P15476948305659693333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A135223 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266056.P15476948305659693333

/-! ## A266056.P15836971296582519083

`record[gcd(A097854(n), A266055(n+1))]`
-/

namespace A266056.P15836971296582519083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097854 n) (A266055 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266056.P15836971296582519083

/-! ## A266056.P980518351318860650

`record[gcd(A086810(n), A266055(n+2))]`
-/

namespace A266056.P980518351318860650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A086810 n) (A266055 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266056.P980518351318860650

/-!
# A266057: Number of 3Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266057, there is no canonical definition to state claims against.
-/

/-! ## A266057.P7749746549257798764

`A266055(∑[n+2]+4)`
-/

namespace A266057.P7749746549257798764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A266057.P7749746549257798764

/-!
# A266058: Number of 4Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266058, there is no canonical definition to state claims against.
-/

/-! ## A266058.P17432188127483183966

`A266055(A141214(n)+7)`
-/

namespace A266058.P17432188127483183966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A141214 n + 7).toNat

end

end A266058.P17432188127483183966

/-!
# A266059: Number of 5Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266059, there is no canonical definition to state claims against.
-/

/-! ## A266059.P14468927218834510684

`A266055(A167499(n+3))`
-/

namespace A266059.P14468927218834510684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A167499 (n + 3)).toNat

end

end A266059.P14468927218834510684

/-!
# A266060: Number of 6Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266060, there is no canonical definition to state claims against.
-/

/-! ## A266060.P16317075648493625050

`A266055(A056115(n)+21)`
-/

namespace A266060.P16317075648493625050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (A056115 n + 21).toNat

end

end A266060.P16317075648493625050

/-!
# A266061: Number of 7Xn integer arrays with each element equal to the number of horizontal and antidiagonal neighbors less than or equal to itself.

The programs for A266061, there is no canonical definition to state claims against.
-/

/-! ## A266061.P15174339499255616900

`A266055(eq[11, A066657(n)])`
-/

namespace A266061.P15174339499255616900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266055 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266061.P15174339499255616900

/-!
# A266062: Number of nX2 integer arrays with each element equal to the number of horizontal, vertical, diagonal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266062, there is no canonical definition to state claims against.
-/

/-! ## A266062.P2330239285148090336

`A266067(∑[n+1]+2)`
-/

namespace A266062.P2330239285148090336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266067 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A266062.P2330239285148090336

/-! ## A266062.P8445028559689795677

`record[A266067(n+3)/A125694(n)]`
-/

namespace A266062.P8445028559689795677
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266067 (n + 3) : ℚ) / (A125694 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266062.P8445028559689795677

/-! ## A266062.P396011054764610108

`record[A266067(n+3)/A266033(n+1)]`
-/

namespace A266062.P396011054764610108
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266067 (n + 3) : ℚ) / (A266033 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266062.P396011054764610108

/-! ## A266062.P9665730469897346126

`record[A266067(n+3)/A266055(n+1)]`
-/

namespace A266062.P9665730469897346126
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266067 (n + 3) : ℚ) / (A266055 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266062.P9665730469897346126

/-! ## A266062.P3823536043557062302

`record[A266067(n+3)/A266101(n+1)]`
-/

namespace A266062.P3823536043557062302
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266067 (n + 3) : ℚ) / (A266101 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266062.P3823536043557062302

/-!
# A266063: Number of nX3 integer arrays with each element equal to the number of horizontal, vertical, diagonal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266063, there is no canonical definition to state claims against.
-/

/-! ## A266063.P4278271146295649116

`A266067(∑[n+2]+4)`
-/

namespace A266063.P4278271146295649116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266067 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A266063.P4278271146295649116

/-!
# A266064: Number of nX4 integer arrays with each element equal to the number of horizontal, vertical, diagonal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266064, there is no canonical definition to state claims against.
-/

/-! ## A266064.P13716593011907083830

`A266067(A374004(n+1))`
-/

namespace A266064.P13716593011907083830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266067 (A374004 (n + 1)).toNat

end

end A266064.P13716593011907083830

/-! ## A266064.P9047529940469977470

`A266067(A141214(n+1))`
-/

namespace A266064.P9047529940469977470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266067 (A141214 (n + 1)).toNat

end

end A266064.P9047529940469977470

/-!
# A266065: Number of n X 5 integer arrays with each element equal to the number of horizontal, vertical, diagonal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266065, there is no canonical definition to state claims against.
-/

/-! ## A266065.P14423295589109566484

`A266067(∑[n+4]+11)`
-/

namespace A266065.P14423295589109566484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266067 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A266065.P14423295589109566484

/-!
# A266066: Number of nX6 integer arrays with each element equal to the number of horizontal, vertical, diagonal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266066, there is no canonical definition to state claims against.
-/

/-! ## A266066.P10142780909498820247

`A266067(A374007(n+1))`
-/

namespace A266066.P10142780909498820247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266067 (A374007 (n + 1)).toNat

end

end A266066.P10142780909498820247

/-!
# A266068: Binary representation of the n-th iteration of the "Rule 3" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266068, there is no canonical definition to state claims against.
-/

/-! ## A266068.P15004631964079099162

`A266460(n)-A007088(Δ[A016116(n)])`
-/

namespace A266068.P15004631964079099162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266460 n - A007088 (f1 (n + 1) - f1 n).toNat

end

end A266068.P15004631964079099162

/-! ## A266068.P1564202926561741606

`A007088(A266069(n))`
-/

namespace A266068.P1564202926561741606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A266069 n).toNat

end

end A266068.P1564202926561741606

/-!
# A266069: Decimal representation of the n-th iteration of the "Rule 3" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266069, the canonical program `A266069.P179253139550451969` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266069 has offset 0).

The definition of A266069 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266069.P179253139550451969

`ogf((1+4x-17x^2+45x^3+16x^4-64x^5)/(1-19x^2+50x^4-32x^6))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266069

/-- `ogf((1+4x-17x^2+45x^3+16x^4-64x^5)/(1-19x^2+50x^4-32x^6))` -/
def P179253139550451969.Spec : Prop :=
  ∀ n, P179253139550451969.a n = A266069 n

theorem P179253139550451969.correct : P179253139550451969.Spec := by
  intro n
  simp only [A266069]

end A266069

/-! ## A266069.P2566806973001176226

`and(A266461(n), A266607(n))`
-/

namespace A266069.P2566806973001176226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266461 n) (A266607 n)

end

end A266069.P2566806973001176226

namespace A266069

/-- `and(A266461(n), A266607(n))` -/
def P2566806973001176226.Spec : Prop :=
  ∀ n, P2566806973001176226.a n = A266069 n

end A266069

/-! ## A266069.P9081254094214926491

`and(A266607(n), A266718(n))`
-/

namespace A266069.P9081254094214926491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266607 n) (A266718 n)

end

end A266069.P9081254094214926491

namespace A266069

/-- `and(A266607(n), A266718(n))` -/
def P9081254094214926491.Spec : Prop :=
  ∀ n, P9081254094214926491.a n = A266069 n

end A266069

/-! ## A266069.P8697731859720180460

`A266461(n)-Δ[A016116(n)]`
-/

namespace A266069.P8697731859720180460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266461 n - (f1 (n + 1) - f1 n)

end

end A266069.P8697731859720180460

namespace A266069

/-- `A266461(n)-Δ[A016116(n)]` -/
def P8697731859720180460.Spec : Prop :=
  ∀ n, P8697731859720180460.a n = A266069 n

end A266069

/-! ## A266069.P11012782839575636037

`A266607(n)-Δ[A052551(n)]`
-/

namespace A266069.P11012782839575636037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266607 n - (f1 (n + 1) - f1 n)

end

end A266069.P11012782839575636037

namespace A266069

/-- `A266607(n)-Δ[A052551(n)]` -/
def P11012782839575636037.Spec : Prop :=
  ∀ n, P11012782839575636037.a n = A266069 n

end A266069

/-! ## A266069.P11363075881109547594

`A266607(n)-A077957(n+1)`
-/

namespace A266069.P11363075881109547594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266607 n - A077957 (n + 1)

end

end A266069.P11363075881109547594

namespace A266069

/-- `A266607(n)-A077957(n+1)` -/
def P11363075881109547594.Spec : Prop :=
  ∀ n, P11363075881109547594.a n = A266069 n

end A266069

/-! ## A266069.P4492620421547490562

`A266607(n)-Δ[A016116(n+2)]`
-/

namespace A266069.P4492620421547490562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266607 n - (f1 (n + 1) - f1 n)

end

end A266069.P4492620421547490562

namespace A266069

/-- `A266607(n)-Δ[A016116(n+2)]` -/
def P4492620421547490562.Spec : Prop :=
  ∀ n, P4492620421547490562.a n = A266069 n

end A266069

/-! ## A266069.P10841980048066211708

`A266607(n)-Δ[2*A016116(n)]`
-/

namespace A266069.P10841980048066211708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266607 n - (f1 (n + 1) - f1 n)

end

end A266069.P10841980048066211708

namespace A266069

/-- `A266607(n)-Δ[2*A016116(n)]` -/
def P10841980048066211708.Spec : Prop :=
  ∀ n, P10841980048066211708.a n = A266069 n

end A266069

/-! ## A266069.P219074583569738758

`xor(A266607(n)-A131572(n), A131572(n))`
-/

namespace A266069.P219074583569738758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A266607 n - A131572 n) (A131572 n)

end

end A266069.P219074583569738758

namespace A266069

/-- `xor(A266607(n)-A131572(n), A131572(n))` -/
def P219074583569738758.Spec : Prop :=
  ∀ n, P219074583569738758.a n = A266069 n

end A266069

/-!
# A266070: Middle column of the "Rule 3" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266070, the canonical program `A266070.P2868112456838637551` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266070 has offset 0).

The definition of A266070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266070.P2868112456838637551

`ogf((1-x^2+x^3)/(1-x^2))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266070

/-- `ogf((1-x^2+x^3)/(1-x^2))` -/
def P2868112456838637551.Spec : Prop :=
  ∀ n, P2868112456838637551.a n = A266070 n

theorem P2868112456838637551.correct : P2868112456838637551.Spec := by
  intro n
  simp only [A266070]

end A266070

/-!
# A266071: Binary representation of the middle column of the "Rule 3" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266071, the canonical program `A266071.P2209691443513624466` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266071 has offset 0).

The definition of A266071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266071.P1023967621939063448

`ogf((1-x^2+x^3)/(1-10x-x^2+10x^3))`
-/

namespace A266071.P1023967621939063448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 1] [1, -10, -1, 10] n

end

end A266071.P1023967621939063448

namespace A266071

/-- `ogf((1-x^2+x^3)/(1-10x-x^2+10x^3))` -/
def P1023967621939063448.Spec : Prop :=
  ∀ n, P1023967621939063448.a n = A266071 n

end A266071

/-! ## A266071.P2209691443513624466

`floor(991*10^n/990)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266071

/-- `floor(991*10^n/990)` -/
def P2209691443513624466.Spec : Prop :=
  ∀ n, P2209691443513624466.a n = A266071 n

theorem P2209691443513624466.correct : P2209691443513624466.Spec := by
  intro n
  simp only [A266071]

end A266071

/-! ## A266071.P6063528543460850704

`n%2+10*a(n-1)` with `a(0)=1, a(1)=10`
-/

namespace A266071.P6063528543460850704
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n a =>
  n % 2 + 10 * a (n - 1)

end

end A266071.P6063528543460850704

namespace A266071

/-- `n%2+10*a(n-1)` -/
def P6063528543460850704.Spec : Prop :=
  ∀ n, (P6063528543460850704.a n : ℤ) = A266071 n

end A266071

/-! ## A266071.P16956716599926916899

`and(1, n)+10*a(n-1)` with `a(0)=1, a(1)=10`
-/

namespace A266071.P16956716599926916899
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n a =>
  Nat.land 1 n + 10 * a (n - 1)

end

end A266071.P16956716599926916899

namespace A266071

/-- `and(1, n)+10*a(n-1)` -/
def P16956716599926916899.Spec : Prop :=
  ∀ n, (P16956716599926916899.a n : ℤ) = A266071 n

end A266071

/-! ## A266071.P15533149513059504580

`or(10*a(n-1), and(1, n))` with `a(0)=1, a(1)=10`
-/

namespace A266071.P15533149513059504580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n a =>
  Nat.lor (10 * a (n - 1)) (Nat.land 1 n)

end

end A266071.P15533149513059504580

namespace A266071

/-- `or(10*a(n-1), and(1, n))` -/
def P15533149513059504580.Spec : Prop :=
  ∀ n, (P15533149513059504580.a n : ℤ) = A266071 n

end A266071

/-! ## A266071.P8252780534924870227

`10*a(n-1)+1-char[2*n]` with `a(0)=1, a(1)=10`
-/

namespace A266071.P8252780534924870227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  10 * a (n - 1) + 1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266071.P8252780534924870227

namespace A266071

/-- `10*a(n-1)+1-char[2*n]` -/
def P8252780534924870227.Spec : Prop :=
  ∀ n, P8252780534924870227.a n = A266071 n

end A266071

/-! ## A266071.P18228626921667718789

`A266680(n)-a(n-1)` with `a(0)=1`
-/

namespace A266071.P18228626921667718789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266680 n - a (n - 1)

end

end A266071.P18228626921667718789

namespace A266071

/-- `A266680(n)-a(n-1)` -/
def P18228626921667718789.Spec : Prop :=
  ∀ n, P18228626921667718789.a n = A266071 n

end A266071

/-! ## A266071.P7278033345748056540

`or(10*a(n-1), A000035(n))` with `a(0)=1, a(1)=10`
-/

namespace A266071.P7278033345748056540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  Int.lor (10 * a (n - 1)) (A000035 n)

end

end A266071.P7278033345748056540

namespace A266071

/-- `or(10*a(n-1), A000035(n))` -/
def P7278033345748056540.Spec : Prop :=
  ∀ n, P7278033345748056540.a n = A266071 n

end A266071

/-! ## A266071.P1584798975116302090

`∑[A055996(n)+A015585(n)]`
-/

namespace A266071.P1584798975116302090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055996 n + A015585 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266071.P1584798975116302090

namespace A266071

/-- `∑[A055996(n)+A015585(n)]` -/
def P1584798975116302090.Spec : Prop :=
  ∀ n, P1584798975116302090.a n = A266071 n

end A266071

/-!
# A266072: Number of ON (black) cells in the n-th iteration of the "Rule 3" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266072, the canonical program `A266072.P13092745171473262961` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266072 has offset 0).

The definition of A266072 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266072.P12059034790506702175

`n-(-1)^n*(n-1)`
-/

namespace A266072.P12059034790506702175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n * ((n : ℤ) - 1)

end

end A266072.P12059034790506702175

namespace A266072

/-- `n-(-1)^n*(n-1)` -/
def P12059034790506702175.Spec : Prop :=
  ∀ n, P12059034790506702175.a n = A266072 n

end A266072

/-! ## A266072.P16671157462162451598

`ogf((1+x-x^2+3x^3)/(1-2x^2+x^4))`
-/

namespace A266072.P16671157462162451598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 3] [1, 0, -2, 0, 1] n

end

end A266072.P16671157462162451598

namespace A266072

/-- `ogf((1+x-x^2+3x^3)/(1-2x^2+x^4))` -/
def P16671157462162451598.Spec : Prop :=
  ∀ n, P16671157462162451598.a n = A266072 n

end A266072

/-! ## A266072.P4118119872099269974

`2*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5`
-/

namespace A266072.P4118119872099269974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 5] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A266072.P4118119872099269974

namespace A266072

/-- `2*a(n-2)-a(n-4)` -/
def P4118119872099269974.Spec : Prop :=
  ∀ n, P4118119872099269974.a n = A266072 n

end A266072

/-! ## A266072.P6464588196169188220

`comp[or(2, n)]^(n%2)`
-/

namespace A266072.P6464588196169188220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n ^ (n % 2)

end

end A266072.P6464588196169188220

namespace A266072

/-- `comp[or(2, n)]^(n%2)` -/
def P6464588196169188220.Spec : Prop :=
  ∀ n, (P6464588196169188220.a n : ℤ) = A266072 n

end A266072

/-! ## A266072.P13680870334074278355

`comp[or(2, n)]^and(1, n)`
-/

namespace A266072.P13680870334074278355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n ^ Nat.land 1 n

end

end A266072.P13680870334074278355

namespace A266072

/-- `comp[or(2, n)]^and(1, n)` -/
def P13680870334074278355.Spec : Prop :=
  ∀ n, (P13680870334074278355.a n : ℤ) = A266072 n

end A266072

/-! ## A266072.P13092745171473262961

`xor(-n, (-1)^n)+n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266072

/-- `xor(-n, (-1)^n)+n` -/
def P13092745171473262961.Spec : Prop :=
  ∀ n, P13092745171473262961.a n = A266072 n

theorem P13092745171473262961.correct : P13092745171473262961.Spec := by
  intro n
  simp only [A266072]

end A266072

/-! ## A266072.P12821061441546033833

`2*n^and(1, n)-1`
-/

namespace A266072.P12821061441546033833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ Nat.land 1 n : ℤ) - 1

end

end A266072.P12821061441546033833

namespace A266072

/-- `2*n^and(1, n)-1` -/
def P12821061441546033833.Spec : Prop :=
  ∀ n, P12821061441546033833.a n = A266072 n

end A266072

/-! ## A266072.P1640678058199265564

`2*gcd(or(1, n), n)-1`
-/

namespace A266072.P1640678058199265564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.gcd (Nat.lor 1 n) n : ℤ) - 1

end

end A266072.P1640678058199265564

namespace A266072

/-- `2*gcd(or(1, n), n)-1` -/
def P1640678058199265564.Spec : Prop :=
  ∀ n, P1640678058199265564.a n = A266072 n

end A266072

/-! ## A266072.P2449838523495077315

`2*C(n, and(1, n))-1`
-/

namespace A266072.P2449838523495077315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose n (Nat.land 1 n) : ℤ) - 1

end

end A266072.P2449838523495077315

namespace A266072

/-- `2*C(n, and(1, n))-1` -/
def P2449838523495077315.Spec : Prop :=
  ∀ n, P2449838523495077315.a n = A266072 n

end A266072

/-! ## A266072.P5709072915242546143

`lcm(2, n^and(1, n))-1`
-/

namespace A266072.P5709072915242546143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (n ^ Nat.land 1 n) : ℤ) - 1

end

end A266072.P5709072915242546143

namespace A266072

/-- `lcm(2, n^and(1, n))-1` -/
def P5709072915242546143.Spec : Prop :=
  ∀ n, P5709072915242546143.a n = A266072 n

end A266072

/-! ## A266072.P14356596476018786662

`xor(3, 2*n)^and(1, n)`
-/

namespace A266072.P14356596476018786662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (2 * n) ^ Nat.land 1 n

end

end A266072.P14356596476018786662

namespace A266072

/-- `xor(3, 2*n)^and(1, n)` -/
def P14356596476018786662.Spec : Prop :=
  ∀ n, (P14356596476018786662.a n : ℤ) = A266072 n

end A266072

/-! ## A266072.P2341597206791881335

`(n-1+n)^and(1, n)`
-/

namespace A266072.P2341597206791881335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1 + (n : ℤ)) ^ Nat.land 1 n

end

end A266072.P2341597206791881335

namespace A266072

/-- `(n-1+n)^and(1, n)` -/
def P2341597206791881335.Spec : Prop :=
  ∀ n, P2341597206791881335.a n = A266072 n

end A266072

/-! ## A266072.P1708576758614773990

`abs(1-2*n*and(1, n))`
-/

namespace A266072.P1708576758614773990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 * (n * Nat.land 1 n) : ℤ)|

end

end A266072.P1708576758614773990

namespace A266072

/-- `abs(1-2*n*and(1, n))` -/
def P1708576758614773990.Spec : Prop :=
  ∀ n, P1708576758614773990.a n = A266072 n

end A266072

/-! ## A266072.P7484009418964237930

`and((-1)^n, Δ[(n-1)²])`
-/

namespace A266072.P7484009418964237930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((-1) ^ n) (f1 (n + 1) - f1 n)

end

end A266072.P7484009418964237930

namespace A266072

/-- `and((-1)^n, Δ[(n-1)²])` -/
def P7484009418964237930.Spec : Prop :=
  ∀ n, P7484009418964237930.a n = A266072 n

end A266072

/-! ## A266072.P12436109115399560210

`gcd(1-2*n, (n+1)%2)`
-/

namespace A266072.P12436109115399560210
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - (2 * n : ℤ)) (((n + 1) % 2 : ℕ) : ℤ)

end

end A266072.P12436109115399560210

namespace A266072

/-- `gcd(1-2*n, (n+1)%2)` -/
def P12436109115399560210.Spec : Prop :=
  ∀ n, (P12436109115399560210.a n : ℤ) = A266072 n

end A266072

/-! ## A266072.P584691483686834995

`or(1, (n-1)*(2*n)%4)`
-/

namespace A266072.P584691483686834995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (((n : ℤ) - 1) * ((2 * n % 4 : ℕ) : ℤ))

end

end A266072.P584691483686834995

namespace A266072

/-- `or(1, (n-1)*(2*n)%4)` -/
def P584691483686834995.Spec : Prop :=
  ∀ n, P584691483686834995.a n = A266072 n

end A266072

/-! ## A266072.P7842974844145499479

`xor(3, 2*n)%(2*(n+1))`
-/

namespace A266072.P7842974844145499479
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (2 * n) % (2 * (n + 1))

end

end A266072.P7842974844145499479

namespace A266072

/-- `xor(3, 2*n)%(2*(n+1))` -/
def P7842974844145499479.Spec : Prop :=
  ∀ n, (P7842974844145499479.a n : ℤ) = A266072 n

end A266072

/-! ## A266072.P5761779564934404085

`or(1, (n-1)*2*and(1, n))`
-/

namespace A266072.P5761779564934404085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (((n : ℤ) - 1) * (2 * Nat.land 1 n : ℤ))

end

end A266072.P5761779564934404085

namespace A266072

/-- `or(1, (n-1)*2*and(1, n))` -/
def P5761779564934404085.Spec : Prop :=
  ∀ n, P5761779564934404085.a n = A266072 n

end A266072

/-! ## A266072.P6925313253912920026

`xor(1, (n-1)*2*and(1, n))`
-/

namespace A266072.P6925313253912920026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (((n : ℤ) - 1) * (2 * Nat.land 1 n : ℤ))

end

end A266072.P6925313253912920026

namespace A266072

/-- `xor(1, (n-1)*2*and(1, n))` -/
def P6925313253912920026.Spec : Prop :=
  ∀ n, P6925313253912920026.a n = A266072 n

end A266072

/-! ## A266072.P18197775236193984534

`gcd((n-1)%2, xor(3, 2*n))`
-/

namespace A266072.P18197775236193984534
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.tmod ((n : ℤ) - 1) 2) (Nat.xor 3 (2 * n) : ℤ)

end

end A266072.P18197775236193984534

namespace A266072

/-- `gcd((n-1)%2, xor(3, 2*n))` -/
def P18197775236193984534.Spec : Prop :=
  ∀ n, (P18197775236193984534.a n : ℤ) = A266072 n

end A266072

/-!
# A266073: Number of OFF (white) cells in the n-th iteration of the "Rule 3" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266073, the canonical program `A266073.P10884207028844328179` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266073 has offset 0).

The definition of A266073 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266073.P11129107075924189356

`ogf((2x+4x^2-2x^3)/(1-2x^2+x^4))`
-/

namespace A266073.P11129107075924189356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 4, -2] [1, 0, -2, 0, 1] n

end

end A266073.P11129107075924189356

namespace A266073

/-- `ogf((2x+4x^2-2x^3)/(1-2x^2+x^4))` -/
def P11129107075924189356.Spec : Prop :=
  ∀ n, P11129107075924189356.a n = A266073 n

end A266073

/-! ## A266073.P14496903078500526631

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=2`
-/

namespace A266073.P14496903078500526631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4, 2] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A266073.P14496903078500526631

namespace A266073

/-- `2*a(n-2)-a(n-4)` -/
def P14496903078500526631.Spec : Prop :=
  ∀ n, P14496903078500526631.a n = A266073 n

end A266073

/-! ## A266073.P14325822107365289582

`(-1)^n*n+n-(-1)^n+1`
-/

namespace A266073.P14325822107365289582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (n : ℤ) + (n : ℤ) - (-1) ^ n + 1

end

end A266073.P14325822107365289582

namespace A266073

/-- `(-1)^n*n+n-(-1)^n+1` -/
def P14325822107365289582.Spec : Prop :=
  ∀ n, P14325822107365289582.a n = A266073 n

end A266073

/-! ## A266073.P10884207028844328179

`2*gcd(n%2, n)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266073

/-- `2*gcd(n%2, n)` -/
def P10884207028844328179.Spec : Prop :=
  ∀ n, (P10884207028844328179.a n : ℤ) = A266073 n

theorem P10884207028844328179.correct : P10884207028844328179.Spec := by
  intro n
  simp only [A266073]

end A266073

/-! ## A266073.P17569535121902591809

`gcd(2*n, Δ[or(1, n)])`
-/

namespace A266073.P17569535121902591809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A266073.P17569535121902591809

namespace A266073

/-- `gcd(2*n, Δ[or(1, n)])` -/
def P17569535121902591809.Spec : Prop :=
  ∀ n, (P17569535121902591809.a n : ℤ) = A266073 n

end A266073

/-! ## A266073.P2435478226463948064

`and(Δ[xor(1, n)], 2*n)`
-/

namespace A266073.P2435478226463948064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (2 * n : ℤ)

end

end A266073.P2435478226463948064

namespace A266073

/-- `and(Δ[xor(1, n)], 2*n)` -/
def P2435478226463948064.Spec : Prop :=
  ∀ n, P2435478226463948064.a n = A266073 n

end A266073

/-! ## A266073.P12021422021687175107

`and(n+n, Δ[xor(1, n)])`
-/

namespace A266073.P12021422021687175107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A266073.P12021422021687175107

namespace A266073

/-- `and(n+n, Δ[xor(1, n)])` -/
def P12021422021687175107.Spec : Prop :=
  ∀ n, P12021422021687175107.a n = A266073 n

end A266073

/-! ## A266073.P14708059427762726275

`2*and(n, -(-1)^n)`
-/

namespace A266073.P14708059427762726275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.land (n : ℤ) (-((-1) ^ n))

end

end A266073.P14708059427762726275

namespace A266073

/-- `2*and(n, -(-1)^n)` -/
def P14708059427762726275.Spec : Prop :=
  ∀ n, P14708059427762726275.a n = A266073 n

end A266073

/-! ## A266073.P12531882173797070448

`2*n/n^and(1, n)`
-/

namespace A266073.P12531882173797070448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (n ^ Nat.land 1 n : ℚ)

end

end A266073.P12531882173797070448

namespace A266073

/-- `2*n/n^and(1, n)` -/
def P12531882173797070448.Spec : Prop :=
  ∀ n, P12531882173797070448.a n = (A266073 n : ℚ)

end A266073

/-! ## A266073.P7562112701215196465

`2*n/C(n, and(1, n))`
-/

namespace A266073.P7562112701215196465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (Nat.choose n (Nat.land 1 n) : ℚ)

end

end A266073.P7562112701215196465

namespace A266073

/-- `2*n/C(n, and(1, n))` -/
def P7562112701215196465.Spec : Prop :=
  ∀ n, P7562112701215196465.a n = (A266073 n : ℚ)

end A266073

/-! ## A266073.P7485249316485410942

`xor(2, a(n-2))+2` with `a(0)=0, a(1)=2`
-/

namespace A266073.P7485249316485410942
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  Nat.xor 2 (a (n - 2)) + 2

end

end A266073.P7485249316485410942

namespace A266073

/-- `xor(2, a(n-2))+2` -/
def P7485249316485410942.Spec : Prop :=
  ∀ n, (P7485249316485410942.a n : ℤ) = A266073 n

end A266073

/-! ## A266073.P883636584576969412

`-xor(-4, a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A266073.P883636584576969412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  -Int.xor (-4) (a (n - 2))

end

end A266073.P883636584576969412

namespace A266073

/-- `-xor(-4, a(n-2))` -/
def P883636584576969412.Spec : Prop :=
  ∀ n, P883636584576969412.a n = A266073 n

end A266073

/-! ## A266073.P11507809943731672084

`2*n/n^(n²%2)`
-/

namespace A266073.P11507809943731672084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (n ^ (n ^ 2 % 2) : ℚ)

end

end A266073.P11507809943731672084

namespace A266073

/-- `2*n/n^(n²%2)` -/
def P11507809943731672084.Spec : Prop :=
  ∀ n, P11507809943731672084.a n = (A266073 n : ℚ)

end A266073

/-! ## A266073.P6682004066509077304

`2*or(1, n)-a(n-1)` with `a(0)=0`
-/

namespace A266073.P6682004066509077304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (2 * Nat.lor 1 n : ℤ) - a (n - 1)

end

end A266073.P6682004066509077304

namespace A266073

/-- `2*or(1, n)-a(n-1)` -/
def P6682004066509077304.Spec : Prop :=
  ∀ n, P6682004066509077304.a n = A266073 n

end A266073

/-! ## A266073.P14139285432105672524

`2*n^C(2, a(n-1))` with `a(0)=0`
-/

namespace A266073.P14139285432105672524
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  2 * n ^ Nat.choose 2 (a (n - 1))

end

end A266073.P14139285432105672524

namespace A266073

/-- `2*n^C(2, a(n-1))` -/
def P14139285432105672524.Spec : Prop :=
  ∀ n, (P14139285432105672524.a n : ℤ) = A266073 n

end A266073

/-! ## A266073.P868686177999394684

`2*C(n, C(2, a(n-1)))` with `a(0)=0`
-/

namespace A266073.P868686177999394684
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  2 * Nat.choose n (Nat.choose 2 (a (n - 1)))

end

end A266073.P868686177999394684

namespace A266073

/-- `2*C(n, C(2, a(n-1)))` -/
def P868686177999394684.Spec : Prop :=
  ∀ n, (P868686177999394684.a n : ℤ) = A266073 n

end A266073

/-! ## A266073.P4831222132067070947

`2*n^∑[-a(n-1)]` with `a(0)=1`
-/

namespace A266073.P4831222132067070947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A266073.P4831222132067070947

namespace A266073

/-- `2*n^∑[-a(n-1)]` -/
def P4831222132067070947.Spec : Prop :=
  ∀ n, P4831222132067070947.a n = (A266073 n : ℚ)

end A266073

/-! ## A266073.P1245945042861112461

`and((2*and(1, n))²-1, 2*n)`
-/

namespace A266073.P1245945042861112461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (((2 * Nat.land 1 n) ^ 2 : ℤ) - 1) (2 * n : ℤ)

end

end A266073.P1245945042861112461

namespace A266073

/-- `and((2*and(1, n))²-1, 2*n)` -/
def P1245945042861112461.Spec : Prop :=
  ∀ n, P1245945042861112461.a n = A266073 n

end A266073

/-! ## A266073.P18293374330876027927

`floor(4*n/a(n-1))` with `a(0)=0, a(1)=2, a(2)=4, a(3)=2`
-/

namespace A266073.P18293374330876027927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4, 2] fun n a =>
  ⌊4 * ((n : ℚ) / (a (n - 1) : ℚ))⌋

end

end A266073.P18293374330876027927

namespace A266073

/-- `floor(4*n/a(n-1))` -/
def P18293374330876027927.Spec : Prop :=
  ∀ n, P18293374330876027927.a n = A266073 n

end A266073

/-! ## A266073.P13543389654976045572

`(n-1)*a(n-1)%4+2` with `a(0)=0`
-/

namespace A266073.P13543389654976045572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((n : ℤ) - 1) * Int.tmod (a (n - 1)) 4 + 2

end

end A266073.P13543389654976045572

namespace A266073

/-- `(n-1)*a(n-1)%4+2` -/
def P13543389654976045572.Spec : Prop :=
  ∀ n, P13543389654976045572.a n = A266073 n

end A266073

/-!
# A266074: Total number of OFF (white) cells after n iterations of the "Rule 3" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266074, the canonical program `A266074.P13498364541412967355` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266074 has offset 0).

The definition of A266074 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266074.P13498364541412967355

`2*A135276(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A266074

/-- `2*A135276(n)` -/
def P13498364541412967355.Spec : Prop :=
  ∀ n, P13498364541412967355.a n = A266074 n

theorem P13498364541412967355.correct : P13498364541412967355.Spec := by
  intro n
  simp only [A266074]

end A266074

/-! ## A266074.P15950551311786464788

`ogf((2x+4x^2-2x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266074.P15950551311786464788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 4, -2] [1, -1, -2, 2, 1, -1] n

end

end A266074.P15950551311786464788

namespace A266074

/-- `ogf((2x+4x^2-2x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P15950551311786464788.Spec : Prop :=
  ∀ n, P15950551311786464788.a n = A266074 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15950551311786464788.correct : P15950551311786464788.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266074, Nat.add_sub_cancel, A266074.P15950551311786464788.a, A266074.P13498364541412967355.a, A135276, A135276.P8884026556354225096.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 2, 4, -2] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266074

/-! ## A266074.P8235148246953328846

`1/4*(2*n²+2*(-1)^n*n+6*n-(-1)^n+1)`
-/

namespace A266074.P8235148246953328846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * ((2 * n ^ 2 : ℤ) + 2 * (-1) ^ n * (n : ℤ) + (6 * n : ℤ) - (-1) ^ n + 1 : ℚ)

end

end A266074.P8235148246953328846

namespace A266074

/-- `1/4*(2*n²+2*(-1)^n*n+6*n-(-1)^n+1)` -/
def P8235148246953328846.Spec : Prop :=
  ∀ n, P8235148246953328846.a n = (A266074 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8235148246953328846.correct : P8235148246953328846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266074] [A266074.P8235148246953328846.a, A266074.P13498364541412967355.a] [A135276, A135276.P8884026556354225096.a]

end A266074

/-! ## A266074.P17870779981785199563

`∑[2*gcd(n%2, n)]`
-/

namespace A266074.P17870779981785199563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.gcd (n % 2) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P17870779981785199563

namespace A266074

/-- `∑[2*gcd(n%2, n)]` -/
def P17870779981785199563.Spec : Prop :=
  ∀ n, (P17870779981785199563.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P1914366298497408167

`∑[gcd(2*n, Δ[or(1, n)])]`
-/

namespace A266074.P1914366298497408167
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P1914366298497408167

namespace A266074

/-- `∑[gcd(2*n, Δ[or(1, n)])]` -/
def P1914366298497408167.Spec : Prop :=
  ∀ n, (P1914366298497408167.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P4269962607583541525

`∑[and(2*n, Δ[xor(1, n)])]`
-/

namespace A266074.P4269962607583541525
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P4269962607583541525

namespace A266074

/-- `∑[and(2*n, Δ[xor(1, n)])]` -/
def P4269962607583541525.Spec : Prop :=
  ∀ n, P4269962607583541525.a n = A266074 n

end A266074

/-! ## A266074.P18374801787779709554

`∑[2*n^((n+1)%2)]`
-/

namespace A266074.P18374801787779709554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ ((n + 1) % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P18374801787779709554

namespace A266074

/-- `∑[2*n^((n+1)%2)]` -/
def P18374801787779709554.Spec : Prop :=
  ∀ n, (P18374801787779709554.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P2578147846715673102

`∑[2*n^and(1, n+1)]`
-/

namespace A266074.P2578147846715673102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ Nat.land 1 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P2578147846715673102

namespace A266074

/-- `∑[2*n^and(1, n+1)]` -/
def P2578147846715673102.Spec : Prop :=
  ∀ n, (P2578147846715673102.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P3938841854465843685

`∑[2*C(n, and(1, n+1))]`
-/

namespace A266074.P3938841854465843685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n (Nat.land 1 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P3938841854465843685

namespace A266074

/-- `∑[2*C(n, and(1, n+1))]` -/
def P3938841854465843685.Spec : Prop :=
  ∀ n, (P3938841854465843685.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P5657019922436788117

`∑[2*n/n^and(1, n)]`
-/

namespace A266074.P5657019922436788117
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (n ^ Nat.land 1 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P5657019922436788117

namespace A266074

/-- `∑[2*n/n^and(1, n)]` -/
def P5657019922436788117.Spec : Prop :=
  ∀ n, P5657019922436788117.a n = (A266074 n : ℚ)

end A266074

/-! ## A266074.P8885493288657550043

`∑[2*n/C(n, and(1, n))]`
-/

namespace A266074.P8885493288657550043
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (Nat.choose n (Nat.land 1 n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P8885493288657550043

namespace A266074

/-- `∑[2*n/C(n, and(1, n))]` -/
def P8885493288657550043.Spec : Prop :=
  ∀ n, P8885493288657550043.a n = (A266074 n : ℚ)

end A266074

/-! ## A266074.P17715952320485494641

`∑[xor(2, a(n-2))+2]` with `a(0)=0, a(1)=2`
-/

namespace A266074.P17715952320485494641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  Nat.xor 2 (f1 (n - 2)) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P17715952320485494641

namespace A266074

/-- `∑[xor(2, a(n-2))+2]` -/
def P17715952320485494641.Spec : Prop :=
  ∀ n, (P17715952320485494641.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P17518664444147528985

`∑[2*C(n, and(1, n-1)²)]`
-/

namespace A266074.P17518664444147528985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n (Int.land 1 ((n : ℤ) - 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P17518664444147528985

namespace A266074

/-- `∑[2*C(n, and(1, n-1)²)]` -/
def P17518664444147528985.Spec : Prop :=
  ∀ n, (P17518664444147528985.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P14884700669444600695

`a(or(1, n-2))+2*n` with `a(0)=0, a(1)=2`
-/

namespace A266074.P14884700669444600695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (Int.lor 1 ((n : ℤ) - 2)).toNat + 2 * n

end

end A266074.P14884700669444600695

namespace A266074

/-- `a(or(1, n-2))+2*n` -/
def P14884700669444600695.Spec : Prop :=
  ∀ n, (P14884700669444600695.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P8295996018036208787

`∑[2*xor(1, n+1)%(n+1)]`
-/

namespace A266074.P8295996018036208787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.xor 1 (n + 1) % (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P8295996018036208787

namespace A266074

/-- `∑[2*xor(1, n+1)%(n+1)]` -/
def P8295996018036208787.Spec : Prop :=
  ∀ n, (P8295996018036208787.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P10647760144728490784

`∑[and(4*and(1, n)-1, 2*n)]`
-/

namespace A266074.P10647760144728490784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((4 * Nat.land 1 n : ℤ) - 1) (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P10647760144728490784

namespace A266074

/-- `∑[and(4*and(1, n)-1, 2*n)]` -/
def P10647760144728490784.Spec : Prop :=
  ∀ n, P10647760144728490784.a n = A266074 n

end A266074

/-! ## A266074.P14672181520151997266

`2*∑[floor(n/a(n-1))]` with `a(0)=0, a(1)=1`
-/

namespace A266074.P14672181520151997266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  ⌊(n : ℚ) / (f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266074.P14672181520151997266

namespace A266074

/-- `2*∑[floor(n/a(n-1))]` -/
def P14672181520151997266.Spec : Prop :=
  ∀ n, P14672181520151997266.a n = A266074 n

end A266074

/-! ## A266074.P6829447813608871532

`∪[2*n², (n+2)*2*n]`
-/

namespace A266074.P6829447813608871532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n

end

end A266074.P6829447813608871532

namespace A266074

/-- `∪[2*n², (n+2)*2*n]` -/
def P6829447813608871532.Spec : Prop :=
  ∀ n, (P6829447813608871532.a n : ℤ) = A266074 n

end A266074

/-! ## A266074.P4325779207734239312

`∑[ogf((2x+4x^2-2x^3)/(1-2x^2+x^4))]`
-/

namespace A266074.P4325779207734239312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 4, -2] [1, 0, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P4325779207734239312

namespace A266074

/-- `∑[ogf((2x+4x^2-2x^3)/(1-2x^2+x^4))]` -/
def P4325779207734239312.Spec : Prop :=
  ∀ n, P4325779207734239312.a n = A266074 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4325779207734239312.correct : P4325779207734239312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266074] [A266074.P4325779207734239312.f1, A266074.P4325779207734239312.a, A266074.P13498364541412967355.a] [A135276, A135276.P8884026556354225096.a]

end A266074

/-! ## A266074.P9156234169680927863

`∑[(2*n)%a(n-2)²]` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A266074.P9156234169680927863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 4] fun n f1 =>
  2 * n % f1 (n - 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266074.P9156234169680927863

namespace A266074

/-- `∑[(2*n)%a(n-2)²]` -/
def P9156234169680927863.Spec : Prop :=
  ∀ n, (P9156234169680927863.a n : ℤ) = A266074 n

end A266074

/-!
# A266075: Number of n X n integer arrays with each element equal to the number of horizontal and vertical neighbors differing from itself by exactly one.

The programs for A266075, there is no canonical definition to state claims against.
-/

/-! ## A266075.P17236508807441059463

`A266081(∑[4*n]+1)`
-/

namespace A266075.P17236508807441059463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266075.P17236508807441059463

/-!
# A266076: Number of n X 3 integer arrays with each element equal to the number of horizontal and vertical neighbors differing from itself by exactly one.

The programs for A266076, the canonical program `A266076.P9651517374421518601` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266076 has offset 1).

The definition of A266076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 603 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266076.P2930769335324799208

`ogf((2+2x-5x^4+3x^5-10x^6-x^7-7x^8)/(1-x-x^3-x^6+x^7+x^9))`
-/

namespace A266076.P2930769335324799208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, 0, 0, -5, 3, -10, -1, -7] [1, -1, 0, -1, 0, 0, -1, 1, 0, 1] n

end

end A266076.P2930769335324799208

namespace A266076

/-- `ogf((2+2x-5x^4+3x^5-10x^6-x^7-7x^8)/(1-x-x^3-x^6+x^7+x^9))` -/
def P2930769335324799208.Spec : Prop :=
  ∀ n, P2930769335324799208.a n = A266076 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2930769335324799208.correct : P2930769335324799208.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266076, Nat.add_sub_cancel, A266076.P2930769335324799208.a, A266076.P9651517374421518601.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266076

/-! ## A266076.P9651517374421518601

`a(n-1)+a(n-3)+a(n-6)-a(n-7)-a(n-9)` with `a(0)=2, a(1)=4, a(2)=4, a(3)=6, a(4)=5, a(5)=12, a(6)=10, a(7)=16, a(8)=21`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266076

/-- `a(n-1)+a(n-3)+a(n-6)-a(n-7)-a(n-9)` -/
def P9651517374421518601.Spec : Prop :=
  ∀ n, P9651517374421518601.a n = A266076 (n + 1)

theorem P9651517374421518601.correct : P9651517374421518601.Spec := by
  intro n
  simp only [A266076, Nat.add_sub_cancel]

end A266076

/-! ## A266076.P14047793410715436988

`A266081(∑[n+2]+4)`
-/

namespace A266076.P14047793410715436988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A266076.P14047793410715436988

namespace A266076

/-- `A266081(∑[n+2]+4)` -/
def P14047793410715436988.Spec : Prop :=
  ∀ n, P14047793410715436988.a n = A266076 (n + 1)

end A266076

/-!
# A266077: Number of nX4 integer arrays with each element equal to the number of horizontal and vertical neighbors differing from itself by exactly one.

The programs for A266077, there is no canonical definition to state claims against.
-/

/-! ## A266077.P17293269144443447892

`A266081(A374004(n+1))`
-/

namespace A266077.P17293269144443447892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (A374004 (n + 1)).toNat

end

end A266077.P17293269144443447892

/-! ## A266077.P16019778922573596045

`A266081(A141214(n+1))`
-/

namespace A266077.P16019778922573596045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (A141214 (n + 1)).toNat

end

end A266077.P16019778922573596045

/-!
# A266078: Number of nX5 integer arrays with each element equal to the number of horizontal and vertical neighbors differing from itself by exactly one.

The programs for A266078, there is no canonical definition to state claims against.
-/

/-! ## A266078.P15234932351590973295

`A266081(A374005(n+1))`
-/

namespace A266078.P15234932351590973295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (A374005 (n + 1)).toNat

end

end A266078.P15234932351590973295

/-!
# A266079: Number of nX6 integer arrays with each element equal to the number of horizontal and vertical neighbors differing from itself by exactly one.

The programs for A266079, there is no canonical definition to state claims against.
-/

/-! ## A266079.P1343763843238260828

`A266081(A374007(n+1))`
-/

namespace A266079.P1343763843238260828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (A374007 (n + 1)).toNat

end

end A266079.P1343763843238260828

/-! ## A266079.P18216855981283359211

`record[A266081(A000124(n)+5)]`
-/

namespace A266079.P18216855981283359211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (A000124 n + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266079.P18216855981283359211

/-! ## A266079.P13967781774698345828

`record[A266081(A000217(n)+6)]`
-/

namespace A266079.P13967781774698345828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (A000217 n + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266079.P13967781774698345828

/-!
# A266080: Number of nX7 integer arrays with each element equal to the number of horizontal and vertical neighbors differing from itself by exactly one.

The programs for A266080, there is no canonical definition to state claims against.
-/

/-! ## A266080.P16670544865188699497

`A266081(A374008(n+1))`
-/

namespace A266080.P16670544865188699497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266081 (A374008 (n + 1)).toNat

end

end A266080.P16670544865188699497

/-! ## A266080.P10398726283909967435

`A394329(A369547(n+2))`
-/

namespace A266080.P10398726283909967435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394329 (A369547 (n + 2)).toNat

end

end A266080.P10398726283909967435

/-!
# A266081: T(n,k)=Number of nXk integer arrays with each element equal to the number of horizontal and vertical neighbors differing from itself by exactly one.

The programs for A266081, there is no canonical definition to state claims against.
-/

/-! ## A266081.P14762613575021021729

`A126131(A196544(n+1)%A339645(3*n+4))`
-/

namespace A266081.P14762613575021021729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126131 (Int.tmod (A196544 (n + 1)) (A339645 (3 * n + 4))).toNat

end

end A266081.P14762613575021021729

/-! ## A266081.P5845060735898733820

`A040586(A222853(n+1))`
-/

namespace A266081.P5845060735898733820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040586 (A222853 (n + 1)).toNat

end

end A266081.P5845060735898733820

/-! ## A266081.P11940464753429199041

`A126131(A196544(n+1))`
-/

namespace A266081.P11940464753429199041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126131 (A196544 (n + 1)).toNat

end

end A266081.P11940464753429199041

/-! ## A266081.P8866365136740078816

`gcd(A197047(n+1), A386480(A055499(n+1)))`
-/

namespace A266081.P8866365136740078816
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A197047 (n + 1)) (A386480 (A055499 (n + 1)).toNat)

end

end A266081.P8866365136740078816

/-! ## A266081.P12147445373652420685

`A211999(A296588(n+1))`
-/

namespace A266081.P12147445373652420685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211999 (A296588 (n + 1)).toNat

end

end A266081.P12147445373652420685

/-!
# A266082: Length of shortest Fibonacci addition chain for n.

The programs for A266082, there is no canonical definition to state claims against.
-/

/-! ## A266082.P13245742128775233690

`A105195(and(A173419(3*(n+1))*A191797(n), 1)+1+n)`
-/

namespace A266082.P13245742128775233690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105195 (Int.land (A173419 (3 * (n + 1)) * A191797 n) 1 + 1 + (n : ℤ)).toNat

end

end A266082.P13245742128775233690

/-! ## A266082.P17074067444562144256

`A000195(A067323(n)+A046815(n+1))`
-/

namespace A266082.P17074067444562144256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000195 (A067323 n + A046815 (n + 1)).toNat

end

end A266082.P17074067444562144256

/-! ## A266082.P3135030520894575140

`A077429(A272556(n)+A248851(n))`
-/

namespace A266082.P3135030520894575140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077429 (A272556 n + A248851 n).toNat

end

end A266082.P3135030520894575140

/-! ## A266082.P2030664925626004744

`A105195(n+1)-A122180(A329002(n))`
-/

namespace A266082.P2030664925626004744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105195 (n + 1) - A122180 (A329002 n).toNat

end

end A266082.P2030664925626004744

/-! ## A266082.P13711764933510779767

`A029837(A334965(2*(n+1))-A334965(n+1))`
-/

namespace A266082.P13711764933510779767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A334965 (2 * (n + 1)) - A334965 (n + 1)).toNat

end

end A266082.P13711764933510779767

/-!
# A266083: a(n) = Sum_{k = 0..n - 1} (a(n - 1) + k) for n>0, a(0) = 1.

The programs for A266083, the canonical program `A266083.P4065445321454144771` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266083 has offset 0).

The definition of A266083 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266083.P4065445321454144771

`n*a(n-1)+C(n, 2)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266083

/-- `n*a(n-1)+C(n, 2)` -/
def P4065445321454144771.Spec : Prop :=
  ∀ n, (P4065445321454144771.a n : ℤ) = A266083 n

theorem P4065445321454144771.correct : P4065445321454144771.Spec := by
  intro n
  simp only [A266083]

end A266083

/-! ## A266083.P10960532505926385024

`(a(n-1)-1)*n+∑[n]` with `a(0)=1`
-/

namespace A266083.P10960532505926385024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) - 1) * (n : ℤ) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A266083.P10960532505926385024

namespace A266083

/-- `(a(n-1)-1)*n+∑[n]` -/
def P10960532505926385024.Spec : Prop :=
  ∀ n, P10960532505926385024.a n = A266083 n

end A266083

/-! ## A266083.P17121526464737788828

`∑[n]-n*(1-a(n-1))` with `a(0)=1`
-/

namespace A266083.P17121526464737788828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ) * (1 - a (n - 1))

end

end A266083.P17121526464737788828

namespace A266083

/-- `∑[n]-n*(1-a(n-1))` -/
def P17121526464737788828.Spec : Prop :=
  ∀ n, P17121526464737788828.a n = A266083 n

end A266083

/-! ## A266083.P4441122834854552426

`((n-1)/2+a(n-1))*n` with `a(0)=1`
-/

namespace A266083.P4441122834854552426
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (((n : ℤ) - 1 : ℚ) / 2 + a (n - 1)) * (n : ℚ)

end

end A266083.P4441122834854552426

namespace A266083

/-- `((n-1)/2+a(n-1))*n` -/
def P4441122834854552426.Spec : Prop :=
  ∀ n, P4441122834854552426.a n = (A266083 n : ℚ)

end A266083

/-! ## A266083.P273500104319836553

`floor(n*(a(n-1)-(1-n)/2))` with `a(0)=1`
-/

namespace A266083.P273500104319836553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(n : ℚ) * ((a (n - 1) : ℚ) - (1 - (n : ℤ) : ℚ) / 2)⌋

end

end A266083.P273500104319836553

namespace A266083

/-- `floor(n*(a(n-1)-(1-n)/2))` -/
def P273500104319836553.Spec : Prop :=
  ∀ n, P273500104319836553.a n = A266083 n

end A266083

/-! ## A266083.P8783436817010134348

`(2*a(n-1)-(1-n))*n/2` with `a(0)=1`
-/

namespace A266083.P8783436817010134348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 * a (n - 1) - (1 - (n : ℤ) : ℚ)) * ((n : ℚ) / 2)

end

end A266083.P8783436817010134348

namespace A266083

/-- `(2*a(n-1)-(1-n))*n/2` -/
def P8783436817010134348.Spec : Prop :=
  ∀ n, P8783436817010134348.a n = (A266083 n : ℚ)

end A266083

/-! ## A266083.P14460451358084648092

`(n-1+a(n-1)+a(n-2))*(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A266083.P14460451358084648092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ((n : ℤ) - 1 + (a (n - 1) + a (n - 2))) * ((n : ℤ) - 1)

end

end A266083.P14460451358084648092

namespace A266083

/-- `(n-1+a(n-1)+a(n-2))*(n-1)` -/
def P14460451358084648092.Spec : Prop :=
  ∀ n, P14460451358084648092.a n = A266083 n

end A266083

/-! ## A266083.P16842028293067803255

`A038155(n)+n!`
-/

namespace A266083.P16842028293067803255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038155 n + (Nat.factorial n : ℤ)

end

end A266083.P16842028293067803255

namespace A266083

/-- `A038155(n)+n!` -/
def P16842028293067803255.Spec : Prop :=
  ∀ n, P16842028293067803255.a n = A266083 n

end A266083

/-! ## A266083.P8736135200295864306

`(A019465(2*n)-n)/2`
-/

namespace A266083.P8736135200295864306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019465 (2 * n) - (n : ℤ) : ℚ) / 2

end

end A266083.P8736135200295864306

namespace A266083

/-- `(A019465(2*n)-n)/2` -/
def P8736135200295864306.Spec : Prop :=
  ∀ n, P8736135200295864306.a n = (A266083 n : ℚ)

end A266083

/-!
# A266084: Expansion of (5 - x - x^2 - x^3 - x^4 + 4*x^5)/( x^6 - x^5 - x + 1).

The programs for A266084, the canonical program `A266084.P11990452410958323871` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266084 has offset 0).

The definition of A266084 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((5-x-x^2-x^3-x^4+4x^5)/(1-x-x^5+x^6))` (program `A266084.P11990452410958323871`, by `A266084.P11990452410958323871.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266084.P5003406606837295002

`5+5*floor(n/5)-n%5`
-/

namespace A266084.P5003406606837295002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 + 5 * ⌊(n : ℚ) / 5⌋ - ((n % 5 : ℕ) : ℤ)

end

end A266084.P5003406606837295002

namespace A266084

/-- `5+5*floor(n/5)-n%5` -/
def P5003406606837295002.Spec : Prop :=
  ∀ n, P5003406606837295002.a n = A266084 n

end A266084

/-! ## A266084.P11990452410958323871

`ogf((5-x-x^2-x^3-x^4+4x^5)/(1-x-x^5+x^6))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266084

/-- `ogf((5-x-x^2-x^3-x^4+4x^5)/(1-x-x^5+x^6))` -/
def P11990452410958323871.Spec : Prop :=
  ∀ n, P11990452410958323871.a n = A266084 n

theorem P11990452410958323871.correct : P11990452410958323871.Spec := by
  intro n
  simp only [A266084]

end A266084

/-! ## A266084.P7663220104866632691

`a(n-1)+a(n-5)-a(n-6)` with `a(0)=5, a(1)=4, a(2)=3, a(3)=2, a(4)=1, a(5)=10`
-/

namespace A266084.P7663220104866632691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 4, 3, 2, 1, 10] fun n a =>
  a (n - 1) + a (n - 5) - a (n - 6)

end

end A266084.P7663220104866632691

namespace A266084

/-- `a(n-1)+a(n-5)-a(n-6)` -/
def P7663220104866632691.Spec : Prop :=
  ∀ n, P7663220104866632691.a n = A266084 n

/-- Found by the tactic `generating_function`. -/
theorem P7663220104866632691.correct : P7663220104866632691.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266084, Nat.add_sub_cancel, A266084.P7663220104866632691.a, A266084.P11990452410958323871.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266084

/-! ## A266084.P14719066397970301726

`n+1+2*A257145(n+3)`
-/

namespace A266084.P14719066397970301726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + 2 * A257145 (n + 3)

end

end A266084.P14719066397970301726

namespace A266084

/-- `n+1+2*A257145(n+3)` -/
def P14719066397970301726.Spec : Prop :=
  ∀ n, P14719066397970301726.a n = A266084 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14719066397970301726.correct : P14719066397970301726.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266084, Nat.add_sub_cancel, A266084.P14719066397970301726.a, A266084.P11990452410958323871.a, A257145, A257145.P12255667364261543170.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [5, -1, -1, -1, -1, 4] [1, -1, 0, 0, 0, -1, 1] [1] [1, -1, 0, 0, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 0, -2, 0, 1] [1, 1, 1, 1, 1] [1, -2, 1] [1, -1, 0, 0, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266084

/-! ## A266084.P197580630016159860

`5-2*n%5+n`
-/

namespace A266084.P197580630016159860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ((2 * (n % 5) : ℕ) : ℤ) + (n : ℤ)

end

end A266084.P197580630016159860

namespace A266084

/-- `5-2*n%5+n` -/
def P197580630016159860.Spec : Prop :=
  ∀ n, P197580630016159860.a n = A266084 n

/-- Found by the tactic `generating_function`. -/
theorem P197580630016159860.correct : P197580630016159860.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266084, Nat.add_sub_cancel, A266084.P197580630016159860.a, A266084.P11990452410958323871.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266084

/-! ## A266084.P2933387626062756242

`5-((2*n)%10-n)`
-/

namespace A266084.P2933387626062756242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (((2 * n % 10 : ℕ) : ℤ) - (n : ℤ))

end

end A266084.P2933387626062756242

namespace A266084

/-- `5-((2*n)%10-n)` -/
def P2933387626062756242.Spec : Prop :=
  ∀ n, P2933387626062756242.a n = A266084 n

/-- Found by the tactic `generating_function`. -/
theorem P2933387626062756242.correct : P2933387626062756242.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266084, Nat.add_sub_cancel, A266084.P2933387626062756242.a, A266084.P11990452410958323871.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266084

/-! ## A266084.P17686178207635352406

`5-(n+n)%10+n`
-/

namespace A266084.P17686178207635352406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (((n + n) % 10 : ℕ) : ℤ) + (n : ℤ)

end

end A266084.P17686178207635352406

namespace A266084

/-- `5-(n+n)%10+n` -/
def P17686178207635352406.Spec : Prop :=
  ∀ n, P17686178207635352406.a n = A266084 n

/-- Found by the tactic `generating_function`. -/
theorem P17686178207635352406.correct : P17686178207635352406.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266084, Nat.add_sub_cancel, A266084.P17686178207635352406.a, A266084.P11990452410958323871.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266084

/-! ## A266084.P16620698715788136250

`a(n-5)+5` with `a(0)=5, a(1)=4, a(2)=3, a(3)=2, a(4)=1`
-/

namespace A266084.P16620698715788136250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 4, 3, 2, 1] fun n a =>
  a (n - 5) + 5

end

end A266084.P16620698715788136250

namespace A266084

/-- `a(n-5)+5` -/
def P16620698715788136250.Spec : Prop :=
  ∀ n, (P16620698715788136250.a n : ℤ) = A266084 n

/-- Found by the tactic `generating_function`. -/
theorem P16620698715788136250.correct : P16620698715788136250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266084, Nat.add_sub_cancel, A266084.P16620698715788136250.a, A266084.P11990452410958323871.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266084

/-! ## A266084.P13161979290517542609

`5*(2*floor(n/5)+1)-n`
-/

namespace A266084.P13161979290517542609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (2 * ⌊(n : ℚ) / 5⌋ + 1) - (n : ℤ)

end

end A266084.P13161979290517542609

namespace A266084

/-- `5*(2*floor(n/5)+1)-n` -/
def P13161979290517542609.Spec : Prop :=
  ∀ n, P13161979290517542609.a n = A266084 n

end A266084

/-! ## A266084.P8145088512083293875

`A065186(A065186(A277618(A065187(n+1))))`
-/

namespace A266084.P8145088512083293875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065186 (A065186 (A277618 (A065187 (n + 1)).toNat).toNat).toNat

end

end A266084.P8145088512083293875

namespace A266084

/-- `A065186(A065186(A277618(A065187(n+1))))` -/
def P8145088512083293875.Spec : Prop :=
  ∀ n, P8145088512083293875.a n = A266084 n

end A266084

/-! ## A266084.P14826921289812625054

`A023446(A096230(n+1)+n)`
-/

namespace A266084.P14826921289812625054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A096230 (n + 1) + (n : ℤ)).toNat

end

end A266084.P14826921289812625054

namespace A266084

/-- `A023446(A096230(n+1)+n)` -/
def P14826921289812625054.Spec : Prop :=
  ∀ n, P14826921289812625054.a n = A266084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14826921289812625054.correct : P14826921289812625054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266084] [A266084.P14826921289812625054.a, A266084.P11990452410958323871.a] [A023446, A023446.P16124919383851026186.a, A096230, A096230.P4193051261336428112.a]

end A266084

/-! ## A266084.P6604618014100286981

`A277618(A065187(A277618(A277618(n+1))))`
-/

namespace A266084.P6604618014100286981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277618 (A065187 (A277618 (A277618 (n + 1)).toNat).toNat).toNat

end

end A266084.P6604618014100286981

namespace A266084

/-- `A277618(A065187(A277618(A277618(n+1))))` -/
def P6604618014100286981.Spec : Prop :=
  ∀ n, P6604618014100286981.a n = A266084 n

end A266084

/-! ## A266084.P7826462202668167049

`A065258(A277618(A277618(A065257(n+1))))`
-/

namespace A266084.P7826462202668167049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065258 (A277618 (A277618 (A065257 (n + 1)).toNat).toNat).toNat

end

end A266084.P7826462202668167049

namespace A266084

/-- `A065258(A277618(A277618(A065257(n+1))))` -/
def P7826462202668167049.Spec : Prop :=
  ∀ n, P7826462202668167049.a n = A266084 n

end A266084

/-! ## A266084.P1526893747254270765

`Δ[∑[n]-A145924(2*n)]`
-/

namespace A266084.P1526893747254270765
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A145924 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266084.P1526893747254270765

namespace A266084

/-- `Δ[∑[n]-A145924(2*n)]` -/
def P1526893747254270765.Spec : Prop :=
  ∀ n, P1526893747254270765.a n = A266084 n

end A266084

/-! ## A266084.P4652215714966291496

`A065257(A065186(A277618(A065258(n+1))))`
-/

namespace A266084.P4652215714966291496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065257 (A065186 (A277618 (A065258 (n + 1)).toNat).toNat).toNat

end

end A266084.P4652215714966291496

namespace A266084

/-- `A065257(A065186(A277618(A065258(n+1))))` -/
def P4652215714966291496.Spec : Prop :=
  ∀ n, P4652215714966291496.a n = A266084 n

end A266084

/-!
# A266085: Alternating sum of heptagonal numbers.

The programs for A266085, the canonical program `A266085.P16460548113928175687` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266085 has offset 0).

The definition of A266085 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266085.P16460548113928175687

`ogf((-x+4x^2)/(1+2x-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266085

/-- `ogf((-x+4x^2)/(1+2x-2x^3-x^4))` -/
def P16460548113928175687.Spec : Prop :=
  ∀ n, P16460548113928175687.a n = A266085 n

theorem P16460548113928175687.correct : P16460548113928175687.Spec := by
  intro n
  simp only [A266085]

end A266085

/-! ## A266085.P8934070150528959644

`((10*n²+4*n-3)*(-1)^n+3)/8`
-/

namespace A266085.P8934070150528959644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((10 * n ^ 2 + 4 * n : ℤ) - 3) * (-1) ^ n + 3 : ℚ) / 8

end

end A266085.P8934070150528959644

namespace A266085

/-- `((10*n²+4*n-3)*(-1)^n+3)/8` -/
def P8934070150528959644.Spec : Prop :=
  ∀ n, P8934070150528959644.a n = (A266085 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8934070150528959644.correct : P8934070150528959644.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266085, Nat.add_sub_cancel, A266085.P8934070150528959644.a, A266085.P16460548113928175687.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266085

/-! ## A266085.P17311948633606759950

`∑[ogf((-x+4x^2)/(1+3x+3x^2+x^3))]`
-/

namespace A266085.P17311948633606759950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 4] [1, 3, 3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266085.P17311948633606759950

namespace A266085

/-- `∑[ogf((-x+4x^2)/(1+3x+3x^2+x^3))]` -/
def P17311948633606759950.Spec : Prop :=
  ∀ n, P17311948633606759950.a n = A266085 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17311948633606759950.correct : P17311948633606759950.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266085, Nat.add_sub_cancel, A266085.P17311948633606759950.f1, A266085.P17311948633606759950.a, A266085.P16460548113928175687.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 4] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 4] [1, 3, 3, 1] [1] [1, 3, 3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266085

/-! ## A266085.P10041638884746449700

`∑[(5*C(n, 2)+n)*(-1)^n]`
-/

namespace A266085.P10041638884746449700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * Nat.choose n 2 + n : ℤ) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266085.P10041638884746449700

namespace A266085

/-- `∑[(5*C(n, 2)+n)*(-1)^n]` -/
def P10041638884746449700.Spec : Prop :=
  ∀ n, P10041638884746449700.a n = A266085 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10041638884746449700.correct : P10041638884746449700.Spec := by
  sequence_tactic Tactics.keepers_merged [A266085] [A266085.P10041638884746449700.f1, A266085.P10041638884746449700.a, A266085.P16460548113928175687.a] []

end A266085

/-! ## A266085.P4993721448720902707

`(-1)^n*∑[∑[gcd(2, n)²]-4]`
-/

namespace A266085.P4993721448720902707
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266085.P4993721448720902707

namespace A266085

/-- `(-1)^n*∑[∑[gcd(2, n)²]-4]` -/
def P4993721448720902707.Spec : Prop :=
  ∀ n, P4993721448720902707.a n = A266085 n

end A266085

/-! ## A266085.P16198713157492452552

`(-1)^n*∑[A008851(n+1)]`
-/

namespace A266085.P16198713157492452552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008851 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266085.P16198713157492452552

namespace A266085

/-- `(-1)^n*∑[A008851(n+1)]` -/
def P16198713157492452552.Spec : Prop :=
  ∀ n, P16198713157492452552.a n = A266085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16198713157492452552.correct : P16198713157492452552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266085] [A266085.P16198713157492452552.f1, A266085.P16198713157492452552.a, A266085.P16460548113928175687.a] [A008851, A008851.P13943248388909222760.a]

end A266085

/-! ## A266085.P2309798191162276052

`∑[A000566(n)*A033999(n)]`
-/

namespace A266085.P2309798191162276052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266085.P2309798191162276052

namespace A266085

/-- `∑[A000566(n)*A033999(n)]` -/
def P2309798191162276052.Spec : Prop :=
  ∀ n, P2309798191162276052.a n = A266085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2309798191162276052.correct : P2309798191162276052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266085] [A266085.P2309798191162276052.f1, A266085.P2309798191162276052.a, A266085.P16460548113928175687.a] [A000566, A000566.P16729495925051193587.a, A033999, A033999.P17703899380244199787.a]

end A266085

/-! ## A266085.P14424654096843730286

`A152032(n)-A131386(n+1)`
-/

namespace A266085.P14424654096843730286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152032 n - A131386 (n + 1)

end

end A266085.P14424654096843730286

namespace A266085

/-- `A152032(n)-A131386(n+1)` -/
def P14424654096843730286.Spec : Prop :=
  ∀ n, P14424654096843730286.a n = A266085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14424654096843730286.correct : P14424654096843730286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266085] [A266085.P14424654096843730286.a, A266085.P16460548113928175687.a] [A131386, A131386.P9761448446445103520.a, A152032, A152032.P6895717649852512229.f2, A152032.P6895717649852512229.f1, A152032.P6895717649852512229.a]

end A266085

/-! ## A266085.P7017488770178497071

`2*A266086(n)-A266087(n)`
-/

namespace A266085.P7017488770178497071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A266086 n - A266087 n

end

end A266085.P7017488770178497071

namespace A266085

/-- `2*A266086(n)-A266087(n)` -/
def P7017488770178497071.Spec : Prop :=
  ∀ n, P7017488770178497071.a n = A266085 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7017488770178497071.correct : P7017488770178497071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266085, Nat.add_sub_cancel, A266085.P7017488770178497071.a, A266085.P16460548113928175687.a, A266086, A266086.P18116509135981871084.a, A266087, A266087.P18367616208135977504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 4] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 8] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 6] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266085

/-! ## A266085.P14896490140898478206

`1/A280560(n)*A195015(n)`
-/

namespace A266085.P14896490140898478206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A280560 n : ℚ) * (A195015 n : ℚ)

end

end A266085.P14896490140898478206

namespace A266085

/-- `1/A280560(n)*A195015(n)` -/
def P14896490140898478206.Spec : Prop :=
  ∀ n, P14896490140898478206.a n = (A266085 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14896490140898478206.correct : P14896490140898478206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266085] [A266085.P14896490140898478206.a, A266085.P16460548113928175687.a] [A195015, A195015.P8608883659910228174.a, A280560, A280560.P9369232891189533004.a]

end A266085

/-! ## A266085.P16356560373161706989

`∑[(A004442(n)-n)*A000566(n)]`
-/

namespace A266085.P16356560373161706989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004442 n - (n : ℤ)) * A000566 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266085.P16356560373161706989

namespace A266085

/-- `∑[(A004442(n)-n)*A000566(n)]` -/
def P16356560373161706989.Spec : Prop :=
  ∀ n, P16356560373161706989.a n = A266085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16356560373161706989.correct : P16356560373161706989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266085] [A266085.P16356560373161706989.f1, A266085.P16356560373161706989.a, A266085.P16460548113928175687.a] [A000566, A000566.P16729495925051193587.a, A004442, A004442.P2439415777187857398.a]

end A266085

/-! ## A266085.P8954408931838190291

`(A198442(n+1)+n²)*A033999(n)`
-/

namespace A266085.P8954408931838190291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A198442 (n + 1) + (n ^ 2 : ℤ)) * A033999 n

end

end A266085.P8954408931838190291

namespace A266085

/-- `(A198442(n+1)+n²)*A033999(n)` -/
def P8954408931838190291.Spec : Prop :=
  ∀ n, P8954408931838190291.a n = A266085 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8954408931838190291.correct : P8954408931838190291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266085] [A266085.P8954408931838190291.a, A266085.P16460548113928175687.a] [A033999, A033999.P17703899380244199787.a, A198442, A198442.P1653336753655397072.a]

end A266085

/-! ## A266085.P10117932073748508801

`∑[A008851(n+1)]*A187307(3*n)`
-/

namespace A266085.P10117932073748508801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008851 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A187307 (3 * n)

end

end A266085.P10117932073748508801

namespace A266085

/-- `∑[A008851(n+1)]*A187307(3*n)` -/
def P10117932073748508801.Spec : Prop :=
  ∀ n, P10117932073748508801.a n = A266085 n

end A266085

/-!
# A266086: Alternating sum of 9-gonal (or nonagonal) numbers.

The programs for A266086, the canonical program `A266086.P18116509135981871084` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266086 has offset 0).

The definition of A266086 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266086.P18116509135981871084

`ogf((-x+6x^2)/(1+2x-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266086

/-- `ogf((-x+6x^2)/(1+2x-2x^3-x^4))` -/
def P18116509135981871084.Spec : Prop :=
  ∀ n, P18116509135981871084.a n = A266086 n

theorem P18116509135981871084.correct : P18116509135981871084.Spec := by
  intro n
  simp only [A266086]

end A266086

/-! ## A266086.P15089936574538687383

`((14*n²+4*n-5)*(-1)^n+5)/8`
-/

namespace A266086.P15089936574538687383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((14 * n ^ 2 + 4 * n : ℤ) - 5) * (-1) ^ n + 5 : ℚ) / 8

end

end A266086.P15089936574538687383

namespace A266086

/-- `((14*n²+4*n-5)*(-1)^n+5)/8` -/
def P15089936574538687383.Spec : Prop :=
  ∀ n, P15089936574538687383.a n = (A266086 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15089936574538687383.correct : P15089936574538687383.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266086, Nat.add_sub_cancel, A266086.P15089936574538687383.a, A266086.P18116509135981871084.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266086

/-! ## A266086.P14068149995672188035

`∑[ogf((-x+6x^2)/(1+3x+3x^2+x^3))]`
-/

namespace A266086.P14068149995672188035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 6] [1, 3, 3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266086.P14068149995672188035

namespace A266086

/-- `∑[ogf((-x+6x^2)/(1+3x+3x^2+x^3))]` -/
def P14068149995672188035.Spec : Prop :=
  ∀ n, P14068149995672188035.a n = A266086 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14068149995672188035.correct : P14068149995672188035.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266086, Nat.add_sub_cancel, A266086.P14068149995672188035.f1, A266086.P14068149995672188035.a, A266086.P18116509135981871084.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 6] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 6] [1, 3, 3, 1] [1] [1, 3, 3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266086

/-! ## A266086.P3664486075405991085

`∑[7+a(n-2)]*(-1)^n` with `a(0)=0, a(1)=1`
-/

namespace A266086.P3664486075405991085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  7 + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * (-1) ^ n

end

end A266086.P3664486075405991085

namespace A266086

/-- `∑[7+a(n-2)]*(-1)^n` -/
def P3664486075405991085.Spec : Prop :=
  ∀ n, P3664486075405991085.a n = A266086 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3664486075405991085.correct : P3664486075405991085.Spec := by
  sequence_tactic Tactics.keepers_merged [A266086] [A266086.P3664486075405991085.f1, A266086.P3664486075405991085.a, A266086.P18116509135981871084.a] []

end A266086

/-! ## A266086.P2420458635887936264

`∑[(-1)^n*A001106(n)]`
-/

namespace A266086.P2420458635887936264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A001106 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266086.P2420458635887936264

namespace A266086

/-- `∑[(-1)^n*A001106(n)]` -/
def P2420458635887936264.Spec : Prop :=
  ∀ n, P2420458635887936264.a n = A266086 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2420458635887936264.correct : P2420458635887936264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266086] [A266086.P2420458635887936264.f1, A266086.P2420458635887936264.a, A266086.P18116509135981871084.a] [A001106, A001106.P14394773760670510598.a]

end A266086

/-! ## A266086.P4768688928057862975

`∑[A001106(n)*A033999(n)]`
-/

namespace A266086.P4768688928057862975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001106 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266086.P4768688928057862975

namespace A266086

/-- `∑[A001106(n)*A033999(n)]` -/
def P4768688928057862975.Spec : Prop :=
  ∀ n, P4768688928057862975.a n = A266086 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4768688928057862975.correct : P4768688928057862975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266086] [A266086.P4768688928057862975.f1, A266086.P4768688928057862975.a, A266086.P18116509135981871084.a] [A001106, A001106.P14394773760670510598.a, A033999, A033999.P17703899380244199787.a]

end A266086

/-! ## A266086.P16628112761637139260

`∑[A047274(n+1)]*A033999(n)`
-/

namespace A266086.P16628112761637139260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047274 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A266086.P16628112761637139260

namespace A266086

/-- `∑[A047274(n+1)]*A033999(n)` -/
def P16628112761637139260.Spec : Prop :=
  ∀ n, P16628112761637139260.a n = A266086 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16628112761637139260.correct : P16628112761637139260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266086] [A266086.P16628112761637139260.f1, A266086.P16628112761637139260.a, A266086.P18116509135981871084.a] [A033999, A033999.P17703899380244199787.a, A047274, A047274.P7752692210425031981.a]

end A266086

/-! ## A266086.P6104838787710399227

`∑[A047274(n+1)]*A009001(2*n)`
-/

namespace A266086.P6104838787710399227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047274 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A009001 (2 * n)

end

end A266086.P6104838787710399227

namespace A266086

/-- `∑[A047274(n+1)]*A009001(2*n)` -/
def P6104838787710399227.Spec : Prop :=
  ∀ n, P6104838787710399227.a n = A266086 n

end A266086

/-! ## A266086.P16228324789741991018

`∑[(7*n-5)*n/2*A131556(3*n)]`
-/

namespace A266086.P16228324789741991018
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((7 * n : ℤ) - 5) * (n : ℤ) : ℚ) / 2 * (A131556 (3 * n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266086.P16228324789741991018

namespace A266086

/-- `∑[(7*n-5)*n/2*A131556(3*n)]` -/
def P16228324789741991018.Spec : Prop :=
  ∀ n, P16228324789741991018.a n = (A266086 n : ℚ)

end A266086

/-! ## A266086.P5948984860270362238

`A008619(14*A004526(n))*A130472(n)`
-/

namespace A266086.P5948984860270362238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (14 * A004526 n).toNat * A130472 n

end

end A266086.P5948984860270362238

namespace A266086

/-- `A008619(14*A004526(n))*A130472(n)` -/
def P5948984860270362238.Spec : Prop :=
  ∀ n, P5948984860270362238.a n = A266086 n

end A266086

/-! ## A266086.P6054447905558126341

`∑[A001106(n)/A033999(n²)]`
-/

namespace A266086.P6054447905558126341
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001106 n : ℚ) / (A033999 (n ^ 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266086.P6054447905558126341

namespace A266086

/-- `∑[A001106(n)/A033999(n²)]` -/
def P6054447905558126341.Spec : Prop :=
  ∀ n, P6054447905558126341.a n = (A266086 n : ℚ)

end A266086

/-!
# A266087: Alternating sum of 11-gonal (or hendecagonal) numbers.

The programs for A266087, the canonical program `A266087.P18367616208135977504` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266087 has offset 0).

The definition of A266087 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266087.P18367616208135977504

`ogf((-x+8x^2)/(1+2x-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266087

/-- `ogf((-x+8x^2)/(1+2x-2x^3-x^4))` -/
def P18367616208135977504.Spec : Prop :=
  ∀ n, P18367616208135977504.a n = A266087 n

theorem P18367616208135977504.correct : P18367616208135977504.Spec := by
  intro n
  simp only [A266087]

end A266087

/-! ## A266087.P138332667262037751

`((18*n²+4*n-7)*(-1)^n+7)/8`
-/

namespace A266087.P138332667262037751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((18 * n ^ 2 + 4 * n : ℤ) - 7) * (-1) ^ n + 7 : ℚ) / 8

end

end A266087.P138332667262037751

namespace A266087

/-- `((18*n²+4*n-7)*(-1)^n+7)/8` -/
def P138332667262037751.Spec : Prop :=
  ∀ n, P138332667262037751.a n = (A266087 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P138332667262037751.correct : P138332667262037751.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266087, Nat.add_sub_cancel, A266087.P138332667262037751.a, A266087.P18367616208135977504.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266087

/-! ## A266087.P14472982041872710867

`∑[ogf((-x+8x^2)/(1+3x+3x^2+x^3))]`
-/

namespace A266087.P14472982041872710867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 8] [1, 3, 3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266087.P14472982041872710867

namespace A266087

/-- `∑[ogf((-x+8x^2)/(1+3x+3x^2+x^3))]` -/
def P14472982041872710867.Spec : Prop :=
  ∀ n, P14472982041872710867.a n = A266087 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14472982041872710867.correct : P14472982041872710867.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266087, Nat.add_sub_cancel, A266087.P14472982041872710867.f1, A266087.P14472982041872710867.a, A266087.P18367616208135977504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 8] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 8] [1, 3, 3, 1] [1] [1, 3, 3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266087

/-! ## A266087.P4908203223900515294

`∑[(-1)^n*A051682(n)]`
-/

namespace A266087.P4908203223900515294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A051682 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266087.P4908203223900515294

namespace A266087

/-- `∑[(-1)^n*A051682(n)]` -/
def P4908203223900515294.Spec : Prop :=
  ∀ n, P4908203223900515294.a n = A266087 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4908203223900515294.correct : P4908203223900515294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266087] [A266087.P4908203223900515294.f1, A266087.P4908203223900515294.a, A266087.P18367616208135977504.a] [A051682, A051682.P17765818912879362649.a]

end A266087

/-! ## A266087.P12177429254401738929

`∑[(C(3*n, 2)-2*n)*A033999(n)]`
-/

namespace A266087.P12177429254401738929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (3 * n) 2 : ℤ) - (2 * n : ℤ)) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266087.P12177429254401738929

namespace A266087

/-- `∑[(C(3*n, 2)-2*n)*A033999(n)]` -/
def P12177429254401738929.Spec : Prop :=
  ∀ n, P12177429254401738929.a n = A266087 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12177429254401738929.correct : P12177429254401738929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266087] [A266087.P12177429254401738929.f1, A266087.P12177429254401738929.a, A266087.P18367616208135977504.a] [A033999, A033999.P17703899380244199787.a]

end A266087

/-! ## A266087.P2012917617497965338

`∑[A051682(n)/A033999(n)]`
-/

namespace A266087.P2012917617497965338
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051682 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266087.P2012917617497965338

namespace A266087

/-- `∑[A051682(n)/A033999(n)]` -/
def P2012917617497965338.Spec : Prop :=
  ∀ n, P2012917617497965338.a n = (A266087 n : ℚ)

end A266087

/-! ## A266087.P4083543924476243882

`2*A266085(n)-A083392(n)`
-/

namespace A266087.P4083543924476243882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A266085 n - A083392 n

end

end A266087.P4083543924476243882

namespace A266087

/-- `2*A266085(n)-A083392(n)` -/
def P4083543924476243882.Spec : Prop :=
  ∀ n, P4083543924476243882.a n = A266087 n

end A266087

/-! ## A266087.P1446934574404903156

`2*A266086(n)-A266085(n)`
-/

namespace A266087.P1446934574404903156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A266086 n - A266085 n

end

end A266087.P1446934574404903156

namespace A266087

/-- `2*A266086(n)-A266085(n)` -/
def P1446934574404903156.Spec : Prop :=
  ∀ n, P1446934574404903156.a n = A266087 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1446934574404903156.correct : P1446934574404903156.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266087, Nat.add_sub_cancel, A266087.P1446934574404903156.a, A266087.P18367616208135977504.a, A266085, A266085.P16460548113928175687.a, A266086, A266086.P18116509135981871084.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 8] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 6] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 4] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266087

/-! ## A266087.P16176580067480810948

`∑[((3*n-2)*4*n-A152773(n))*A033999(n)]`
-/

namespace A266087.P16176580067480810948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((3 * n : ℤ) - 2) * (4 * n : ℤ) - A152773 n) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266087.P16176580067480810948

namespace A266087

/-- `∑[((3*n-2)*4*n-A152773(n))*A033999(n)]` -/
def P16176580067480810948.Spec : Prop :=
  ∀ n, P16176580067480810948.a n = A266087 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16176580067480810948.correct : P16176580067480810948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266087] [A266087.P16176580067480810948.f1, A266087.P16176580067480810948.a, A266087.P18367616208135977504.a] [A033999, A033999.P17703899380244199787.a, A152773, A152773.P4356461927346527955.a]

end A266087

/-!
# A266088: Alternating sum of 12-gonal (or dodecagonal) numbers.

The programs for A266088, the canonical program `A266088.P319188263494154783` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266088 has offset 0).

The definition of A266088 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266088.P319188263494154783

`ogf((-x+9x^2)/(1+2x-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266088

/-- `ogf((-x+9x^2)/(1+2x-2x^3-x^4))` -/
def P319188263494154783.Spec : Prop :=
  ∀ n, P319188263494154783.a n = A266088 n

theorem P319188263494154783.correct : P319188263494154783.Spec := by
  intro n
  simp only [A266088]

end A266088

/-! ## A266088.P3493175022002876960

`1+(-1)^n*(5*n²+n-2)/2`
-/

namespace A266088.P3493175022002876960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + ((-1) ^ n * ((5 * n ^ 2 + n : ℤ) - 2) : ℚ) / 2

end

end A266088.P3493175022002876960

namespace A266088

/-- `1+(-1)^n*(5*n²+n-2)/2` -/
def P3493175022002876960.Spec : Prop :=
  ∀ n, P3493175022002876960.a n = (A266088 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3493175022002876960.correct : P3493175022002876960.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266088, Nat.add_sub_cancel, A266088.P3493175022002876960.a, A266088.P319188263494154783.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266088

/-! ## A266088.P16685853459341875049

`∑[ogf((-x+9x^2)/(1+3x+3x^2+x^3))]`
-/

namespace A266088.P16685853459341875049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 9] [1, 3, 3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266088.P16685853459341875049

namespace A266088

/-- `∑[ogf((-x+9x^2)/(1+3x+3x^2+x^3))]` -/
def P16685853459341875049.Spec : Prop :=
  ∀ n, P16685853459341875049.a n = A266088 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16685853459341875049.correct : P16685853459341875049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266088, Nat.add_sub_cancel, A266088.P16685853459341875049.f1, A266088.P16685853459341875049.a, A266088.P319188263494154783.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 9] [1, 2, 0, -2, -1] [1] [1, 2, 0, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1, 9] [1, 3, 3, 1] [1] [1, 3, 3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266088

/-! ## A266088.P3253608602650890234

`∑[(-1)^n*A051624(n)]`
-/

namespace A266088.P3253608602650890234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A051624 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266088.P3253608602650890234

namespace A266088

/-- `∑[(-1)^n*A051624(n)]` -/
def P3253608602650890234.Spec : Prop :=
  ∀ n, P3253608602650890234.a n = A266088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3253608602650890234.correct : P3253608602650890234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266088] [A266088.P3253608602650890234.f1, A266088.P3253608602650890234.a, A266088.P319188263494154783.a] [A051624, A051624.P2353499915457724243.a]

end A266088

/-! ## A266088.P7060654898305960029

`∑[(A190816(n)-1)*(-1)^n]`
-/

namespace A266088.P7060654898305960029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A190816 n - 1) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266088.P7060654898305960029

namespace A266088

/-- `∑[(A190816(n)-1)*(-1)^n]` -/
def P7060654898305960029.Spec : Prop :=
  ∀ n, P7060654898305960029.a n = A266088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7060654898305960029.correct : P7060654898305960029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266088] [A266088.P7060654898305960029.f1, A266088.P7060654898305960029.a, A266088.P319188263494154783.a] [A190816, A190816.P8283183310090663644.a]

end A266088

/-! ## A266088.P3581652667106331540

`∑[n*(-1)^n]*A017281(floor(n/2))`
-/

namespace A266088.P3581652667106331540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A017281 ⌊(n : ℚ) / 2⌋.toNat

end

end A266088.P3581652667106331540

namespace A266088

/-- `∑[n*(-1)^n]*A017281(floor(n/2))` -/
def P3581652667106331540.Spec : Prop :=
  ∀ n, P3581652667106331540.a n = A266088 n

end A266088

/-! ## A266088.P15005005323464107327

`∑[A051624(n)*A056594(2*n)]`
-/

namespace A266088.P15005005323464107327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051624 n * A056594 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266088.P15005005323464107327

namespace A266088

/-- `∑[A051624(n)*A056594(2*n)]` -/
def P15005005323464107327.Spec : Prop :=
  ∀ n, P15005005323464107327.a n = A266088 n

end A266088

/-!
# A266089: Lexicographically smallest permutation of natural numbers such that in binary representation the number of ones of adjacent terms differ exactly by one.

The programs for A266089, there is no canonical definition to state claims against.
-/

/-! ## A266089.P18207105005397359498

`fo[A266154(n)]`
-/

namespace A266089.P18207105005397359498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266154 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A266089.P18207105005397359498

/-! ## A266089.P1370500880214545022

`or(A160017(n), A329450(A034518(n+1)))`
-/

namespace A266089.P1370500880214545022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A160017 n) (A329450 (A034518 (n + 1)).toNat)

end

end A266089.P1370500880214545022

/-! ## A266089.P18379407816886796079

`or(A266154(n), A329450(A034518(n+1)))`
-/

namespace A266089.P18379407816886796079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266154 n) (A329450 (A034518 (n + 1)).toNat)

end

end A266089.P18379407816886796079

/-!
# A266090: Decimal representation of the n-th iteration of the "Rule 17" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266090, the canonical program `A266090.P12285536484012200809` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266090 has offset 0).

The definition of A266090 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266090.P12285536484012200809

`ogf((1+x-17x^2+54x^3+16x^4-160x^5)/(1-25x^2+152x^4-128x^6))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266090

/-- `ogf((1+x-17x^2+54x^3+16x^4-160x^5)/(1-25x^2+152x^4-128x^6))` -/
def P12285536484012200809.Spec : Prop :=
  ∀ n, P12285536484012200809.a n = A266090 n

theorem P12285536484012200809.correct : P12285536484012200809.Spec := by
  intro n
  simp only [A266090]

end A266090

/-! ## A266090.P15536049013854608840

`and(A266671(n), A267003(n))`
-/

namespace A266090.P15536049013854608840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266671 n) (A267003 n)

end

end A266090.P15536049013854608840

namespace A266090

/-- `and(A266671(n), A267003(n))` -/
def P15536049013854608840.Spec : Prop :=
  ∀ n, P15536049013854608840.a n = A266090 n

end A266090

/-! ## A266090.P9669991455559798985

`and(A266671(n), A267271(n))`
-/

namespace A266090.P9669991455559798985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266671 n) (A267271 n)

end

end A266090.P9669991455559798985

namespace A266090

/-- `and(A266671(n), A267271(n))` -/
def P9669991455559798985.Spec : Prop :=
  ∀ n, P9669991455559798985.a n = A266090 n

end A266090

/-! ## A266090.P15199441695157956643

`abs(A267003(n)-A131572(3*n+2))`
-/

namespace A266090.P15199441695157956643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A267003 n - A131572 (3 * n + 2)|

end

end A266090.P15199441695157956643

namespace A266090

/-- `abs(A267003(n)-A131572(3*n+2))` -/
def P15199441695157956643.Spec : Prop :=
  ∀ n, P15199441695157956643.a n = A266090 n

end A266090

/-! ## A266090.P4668113604773217919

`xor(A267003(n)-A017928(n), A017928(n))`
-/

namespace A266090.P4668113604773217919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A267003 n - A017928 n) (A017928 n)

end

end A266090.P4668113604773217919

namespace A266090

/-- `xor(A267003(n)-A017928(n), A017928(n))` -/
def P4668113604773217919.Spec : Prop :=
  ∀ n, P4668113604773217919.a n = A266090 n

end A266090

/-! ## A266090.P3733867915668454561

`and(record[gcd(2, n)^(n+1)-1], A266069(3*n))`
-/

namespace A266090.P3733867915668454561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n ^ (n + 1) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A266069 (3 * n))

end

end A266090.P3733867915668454561

namespace A266090

/-- `and(record[gcd(2, n)^(n+1)-1], A266069(3*n))` -/
def P3733867915668454561.Spec : Prop :=
  ∀ n, P3733867915668454561.a n = A266090 n

end A266090

/-!
# A266091: a(n) = Product_{k=0..n} (3*k)!/(n+k)!.

The programs for A266091, there is no canonical definition to state claims against.
-/

/-! ## A266091.P9132774415473307874

`A005162(Δ[n²])`
-/

namespace A266091.P9132774415473307874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005162 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A266091.P9132774415473307874

/-! ## A266091.P13341502896730202779

`∏[C(3*n, n)/A088218(n)]`
-/

namespace A266091.P13341502896730202779
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 * n) n : ℚ) / (A088218 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A266091.P13341502896730202779

/-! ## A266091.P2509028652166547706

`∏[A005809(n)/A088218(n)]`
-/

namespace A266091.P2509028652166547706
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005809 n : ℚ) / (A088218 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A266091.P2509028652166547706

/-! ## A266091.P4096017735175677327

`∏[A117671(n)/A097613(n+1)]`
-/

namespace A266091.P4096017735175677327
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117671 n : ℚ) / (A097613 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A266091.P4096017735175677327

/-! ## A266091.P2203970758758774148

`A268196(n)/A073617(2*n)`
-/

namespace A266091.P2203970758758774148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268196 n : ℚ) / (A073617 (2 * n) : ℚ)

end

end A266091.P2203970758758774148

/-!
# A266093: Number of B-diagrams G such that the number of vertices of G is |G|=n.

The programs for A266093, there is no canonical definition to state claims against.
-/

/-! ## A266093.P1908043542652099022

`∑[A326575(record[A351771(n)])]`
-/

namespace A266093.P1908043542652099022
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351771 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326575 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266093.P1908043542652099022

/-!
# A266094: a(n) is the sum of the divisors of the smallest number k such that the symmetric representation of sigma(k) has n parts.

The programs for A266094, there is no canonical definition to state claims against.
-/

/-! ## A266094.P226519222353853566

`A000203(A239663(n+1))`
-/

namespace A266094.P226519222353853566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A239663 (n + 1)).toNat

end

end A266094.P226519222353853566

/-! ## A266094.P15870147071078787535

`∑{d}[A239663(n+1), #]`
-/

namespace A266094.P15870147071078787535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239663 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A266094.P15870147071078787535

/-! ## A266094.P18063932951976768680

`∑{d}[A346969(A000124(n)), #]`
-/

namespace A266094.P18063932951976768680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346969 (A000124 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A266094.P18063932951976768680

/-! ## A266094.P10256881581911709239

`∑{d}[A346969(record[A286235(n+1)]), #]`
-/

namespace A266094.P10256881581911709239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286235 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346969 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A266094.P10256881581911709239

/-!
# A266095: Number of n X n integer arrays with each element equal to the number of horizontal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266095, there is no canonical definition to state claims against.
-/

/-! ## A266095.P6872371735468804096

`A266101(∑[4*n]+1)`
-/

namespace A266095.P6872371735468804096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266101 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266095.P6872371735468804096

/-! ## A266095.P8680627671470204126

`record[A266101(Δ[A235355(n)])]`
-/

namespace A266095.P8680627671470204126
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266101 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266095.P8680627671470204126

/-! ## A266095.P8680895992129490404

`record[A003982(n)*A266101(n+1)]`
-/

namespace A266095.P8680895992129490404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A266101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266095.P8680895992129490404

/-! ## A266095.P13241072311093151709

`record[gcd(A165795(n), A266101(n+1))]`
-/

namespace A266095.P13241072311093151709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A165795 n) (A266101 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266095.P13241072311093151709

/-!
# A266096: Number of n X 3 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266096, the canonical program `A266096.P4484477761241267257` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266096 has offset 1).

The definition of A266096 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 164 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266096.P4484477761241267257

`ogf((4+9x+3x^2-10x^3-3x^4)/(1-x-12x^2-5x^3+12x^4+2x^5))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266096

/-- `ogf((4+9x+3x^2-10x^3-3x^4)/(1-x-12x^2-5x^3+12x^4+2x^5))` -/
def P4484477761241267257.Spec : Prop :=
  ∀ n, P4484477761241267257.a n = A266096 (n + 1)

theorem P4484477761241267257.correct : P4484477761241267257.Spec := by
  intro n
  simp only [A266096, Nat.add_sub_cancel]

end A266096

/-! ## A266096.P4235285254342240583

`A266101(∑[n+3]+1)`
-/

namespace A266096.P4235285254342240583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266101 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266096.P4235285254342240583

namespace A266096

/-- `A266101(∑[n+3]+1)` -/
def P4235285254342240583.Spec : Prop :=
  ∀ n, P4235285254342240583.a n = A266096 (n + 1)

end A266096

/-!
# A266097: Number of nX4 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266097, there is no canonical definition to state claims against.
-/

/-! ## A266097.P12224155875015015000

`A266101(A141214(n+1))`
-/

namespace A266097.P12224155875015015000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266101 (A141214 (n + 1)).toNat

end

end A266097.P12224155875015015000

/-!
# A266098: Number of nX5 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266098, there is no canonical definition to state claims against.
-/

/-! ## A266098.P3739732731670147641

`A266101(Δ[A264443(n)])`
-/

namespace A266098.P3739732731670147641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266101 (f1 (n + 1) - f1 n).toNat

end

end A266098.P3739732731670147641

/-!
# A266099: Number of nX6 integer arrays with each element equal to the number of horizontal and antidiagonal neighbors exactly one smaller than itself.

The programs for A266099, there is no canonical definition to state claims against.
-/

/-! ## A266099.P18098565629740042982

`A266101(eq[3, A219347(n)])`
-/

namespace A266099.P18098565629740042982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266101 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266099.P18098565629740042982

