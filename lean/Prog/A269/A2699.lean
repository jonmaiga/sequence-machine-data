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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C002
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
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A269902: T(n,k)=Number of nXk 0..6 arrays with some element plus some horizontally or vertically adjacent neighbor totalling six exactly once.

The programs for A269902, there is no canonical definition to state claims against.
-/

/-! ## A269902.P6884691961329957565

`7*A123895(A024271(n))`
-/

namespace A269902.P6884691961329957565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A123895 (A024271 n).toNat

end

end A269902.P6884691961329957565

/-!
# A269903: Integers n such that A002110(n) / 2 is the sum of 4 but no fewer nonzero squares.

The programs for A269903, the canonical program `A269903.P4765007722614101742` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269903 has offset 1).

The definition of A269903 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2509 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269903.P4765007722614101742

`eq[4, and(6, A126084(n))]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A269903

/-- `eq[4, and(6, A126084(n))]` -/
def P4765007722614101742.Spec : Prop :=
  ∀ n, (P4765007722614101742.a n : ℤ) = A269903 (n + 1)

theorem P4765007722614101742.correct : P4765007722614101742.Spec := by
  intro n
  simp only [A269903, Nat.add_sub_cancel]

end A269903

/-! ## A269903.P6275941611551650418

`lt[3, A374132(A001748(1+n))]`
-/

namespace A269903.P6275941611551650418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374132 (A001748 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A269903.P6275941611551650418

namespace A269903

/-- `lt[3, A374132(A001748(1+n))]` -/
def P6275941611551650418.Spec : Prop :=
  ∀ n, (P6275941611551650418.a n : ℤ) = A269903 (n + 1)

end A269903

/-! ## A269903.P12245115191248792814

`eq[14, A002110(n)%16]`
-/

namespace A269903.P12245115191248792814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002110 n) 16

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269903.P12245115191248792814

namespace A269903

/-- `eq[14, A002110(n)%16]` -/
def P12245115191248792814.Spec : Prop :=
  ∀ n, (P12245115191248792814.a n : ℤ) = A269903 (n + 1)

end A269903

/-! ## A269903.P3097953348662651368

`eq[12, and(12, A006862(n))]`
-/

namespace A269903.P3097953348662651368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 12 (A006862 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269903.P3097953348662651368

namespace A269903

/-- `eq[12, and(12, A006862(n))]` -/
def P3097953348662651368.Spec : Prop :=
  ∀ n, (P3097953348662651368.a n : ℤ) = A269903 (n + 1)

end A269903

/-!
# A269906: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 1", based on the 5-celled von Neumann neighborhood.

The programs for A269906, the canonical program `A269906.P6903779190407349025` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269906 has offset 0).

The definition of A269906 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3374 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269906.P1919873321685433455

`ogf((1+4x-2x^2+32x^3+x^4-4x^5)/(1-3x^2+3x^4-x^6))`
-/

namespace A269906.P1919873321685433455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -2, 32, 1, -4] [1, 0, -3, 0, 3, 0, -1] n

end

end A269906.P1919873321685433455

namespace A269906

/-- `ogf((1+4x-2x^2+32x^3+x^4-4x^5)/(1-3x^2+3x^4-x^6))` -/
def P1919873321685433455.Spec : Prop :=
  ∀ n, P1919873321685433455.a n = A269906 n

/-- Found by the tactic `generating_function`. -/
theorem P1919873321685433455.correct : P1919873321685433455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269906, Nat.add_sub_cancel, A269906.P1919873321685433455.a, A269906.P6903779190407349025.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269906

/-! ## A269906.P6903779190407349025

`3*a(n-2)-3*a(n-4)+a(n-6)` with `a(0)=1, a(1)=4, a(2)=1, a(3)=44, a(4)=1, a(5)=116`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269906

/-- `3*a(n-2)-3*a(n-4)+a(n-6)` -/
def P6903779190407349025.Spec : Prop :=
  ∀ n, P6903779190407349025.a n = A269906 n

theorem P6903779190407349025.correct : P6903779190407349025.Spec := by
  intro n
  simp only [A269906]

end A269906

/-! ## A269906.P8651564530065697614

`(∑[8*n]-4)^and(1, n)`
-/

namespace A269906.P8651564530065697614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4) ^ Nat.land 1 n

end

end A269906.P8651564530065697614

namespace A269906

/-- `(∑[8*n]-4)^and(1, n)` -/
def P8651564530065697614.Spec : Prop :=
  ∀ n, P8651564530065697614.a n = A269906 n

end A269906

/-! ## A269906.P14699204913710551432

`(4*(n²+n-1))^(n%2)`
-/

namespace A269906.P14699204913710551432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * ((n ^ 2 + n : ℤ) - 1)) ^ (n % 2)

end

end A269906.P14699204913710551432

namespace A269906

/-- `(4*(n²+n-1))^(n%2)` -/
def P14699204913710551432.Spec : Prop :=
  ∀ n, P14699204913710551432.a n = A269906 n

end A269906

/-! ## A269906.P1211067982380192119

`gcd(5-Δ[n²]², and(1, n+1))`
-/

namespace A269906.P1211067982380192119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (5 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2) (Nat.land 1 (n + 1) : ℤ)

end

end A269906.P1211067982380192119

namespace A269906

/-- `gcd(5-Δ[n²]², and(1, n+1))` -/
def P1211067982380192119.Spec : Prop :=
  ∀ n, (P1211067982380192119.a n : ℤ) = A269906 n

end A269906

/-! ## A269906.P11478893409739190865

`gcd(5-(2*n+1)², (n+1)%2)`
-/

namespace A269906.P11478893409739190865
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (5 - ((2 * n + 1) ^ 2 : ℤ)) (((n + 1) % 2 : ℕ) : ℤ)

end

end A269906.P11478893409739190865

namespace A269906

/-- `gcd(5-(2*n+1)², (n+1)%2)` -/
def P11478893409739190865.Spec : Prop :=
  ∀ n, (P11478893409739190865.a n : ℤ) = A269906 n

end A269906

/-! ## A269906.P5825962405662241358

`A269910(n)-n%2`
-/

namespace A269906.P5825962405662241358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n - ((n % 2 : ℕ) : ℤ)

end

end A269906.P5825962405662241358

namespace A269906

/-- `A269910(n)-n%2` -/
def P5825962405662241358.Spec : Prop :=
  ∀ n, P5825962405662241358.a n = A269906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5825962405662241358.correct : P5825962405662241358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269906] [A269906.P5825962405662241358.a, A269906.P6903779190407349025.a] [A269910, A269910.P285311053357349813.a]

end A269906

/-! ## A269906.P17624896612974562103

`abs(3-A272007(n))-1`
-/

namespace A269906.P17624896612974562103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - A272007 n| - 1

end

end A269906.P17624896612974562103

namespace A269906

/-- `abs(3-A272007(n))-1` -/
def P17624896612974562103.Spec : Prop :=
  ∀ n, P17624896612974562103.a n = A269906 n

end A269906

/-! ## A269906.P3571115305496558325

`A269910(n)-A000035(n)`
-/

namespace A269906.P3571115305496558325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n - A000035 n

end

end A269906.P3571115305496558325

namespace A269906

/-- `A269910(n)-A000035(n)` -/
def P3571115305496558325.Spec : Prop :=
  ∀ n, P3571115305496558325.a n = A269906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3571115305496558325.correct : P3571115305496558325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269906] [A269906.P3571115305496558325.a, A269906.P6903779190407349025.a] [A000035, A000035.P2023072528413494694.a, A269910, A269910.P285311053357349813.a]

end A269906

/-! ## A269906.P2846569167076133237

`A269910(n)-char[A109613(n)]`
-/

namespace A269906.P2846569167076133237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A269906.P2846569167076133237

namespace A269906

/-- `A269910(n)-char[A109613(n)]` -/
def P2846569167076133237.Spec : Prop :=
  ∀ n, P2846569167076133237.a n = A269906 n

end A269906

/-! ## A269906.P14157271239699106283

`and(A168330(n+1), A269910(n))`
-/

namespace A269906.P14157271239699106283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A168330 (n + 1)) (A269910 n)

end

end A269906.P14157271239699106283

namespace A269906

/-- `and(A168330(n+1), A269910(n))` -/
def P14157271239699106283.Spec : Prop :=
  ∀ n, P14157271239699106283.a n = A269906 n

end A269906

/-! ## A269906.P7882350737338030437

`and(A269910(n), A327767(n+1))`
-/

namespace A269906.P7882350737338030437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A269910 n) (A327767 (n + 1))

end

end A269906.P7882350737338030437

namespace A269906

/-- `and(A269910(n), A327767(n+1))` -/
def P7882350737338030437.Spec : Prop :=
  ∀ n, P7882350737338030437.a n = A269906 n

end A269906

/-! ## A269906.P17119582128373148693

`xor(A000035(A267354(n)), A269910(n))`
-/

namespace A269906.P17119582128373148693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 (A267354 n).toNat) (A269910 n)

end

end A269906.P17119582128373148693

namespace A269906

/-- `xor(A000035(A267354(n)), A269910(n))` -/
def P17119582128373148693.Spec : Prop :=
  ∀ n, P17119582128373148693.a n = A269906 n

end A269906

/-! ## A269906.P8817926494927739997

`xor(A000035(A266256(n+4)), A269910(n))`
-/

namespace A269906.P8817926494927739997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 (A266256 (n + 4)).toNat) (A269910 n)

end

end A269906.P8817926494927739997

namespace A269906

/-- `xor(A000035(A266256(n+4)), A269910(n))` -/
def P8817926494927739997.Spec : Prop :=
  ∀ n, P8817926494927739997.a n = A269906 n

end A269906

/-! ## A269906.P8996908623637597555

`A271060(n)-A010675(n)`
-/

namespace A269906.P8996908623637597555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271060 n - A010675 n

end

end A269906.P8996908623637597555

namespace A269906

/-- `A271060(n)-A010675(n)` -/
def P8996908623637597555.Spec : Prop :=
  ∀ n, P8996908623637597555.a n = A269906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8996908623637597555.correct : P8996908623637597555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269906] [A269906.P8996908623637597555.a, A269906.P6903779190407349025.a] [A010675, A010675.P3712353165419503500.a, A271060, A271060.P11107125411431528782.a]

end A269906

/-! ## A269906.P4004967806848046397

`A269909(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A269906.P4004967806848046397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A269909 (n - 1) + a (n - 1)

end

end A269906.P4004967806848046397

namespace A269906

/-- `A269909(n-1)+a(n-1)` -/
def P4004967806848046397.Spec : Prop :=
  ∀ n, P4004967806848046397.a n = A269906 n

end A269906

/-! ## A269906.P13128573052263341442

`Δ[A269908(n)]-A269909(n)`
-/

namespace A269906.P13128573052263341442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A269909 n

end

end A269906.P13128573052263341442

namespace A269906

/-- `Δ[A269908(n)]-A269909(n)` -/
def P13128573052263341442.Spec : Prop :=
  ∀ n, P13128573052263341442.a n = A269906 n

end A269906

/-! ## A269906.P15776425982464503082

`A269908(n+1)-(A269909(n)+A269908(n))`
-/

namespace A269906.P15776425982464503082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269908 (n + 1) - (A269909 n + A269908 n)

end

end A269906.P15776425982464503082

namespace A269906

/-- `A269908(n+1)-(A269909(n)+A269908(n))` -/
def P15776425982464503082.Spec : Prop :=
  ∀ n, P15776425982464503082.a n = A269906 n

end A269906

/-! ## A269906.P14513113198965066890

`gcd(A056594(n), A269913(n))`
-/

namespace A269906.P14513113198965066890
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056594 n) (A269913 n)

end

end A269906.P14513113198965066890

namespace A269906

/-- `gcd(A056594(n), A269913(n))` -/
def P14513113198965066890.Spec : Prop :=
  ∀ n, (P14513113198965066890.a n : ℤ) = A269906 n

end A269906

/-! ## A269906.P18088392256897801877

`and(A168330(n+1), A265056(n))`
-/

namespace A269906.P18088392256897801877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A168330 (n + 1)) (A265056 n)

end

end A269906.P18088392256897801877

namespace A269906

/-- `and(A168330(n+1), A265056(n))` -/
def P18088392256897801877.Spec : Prop :=
  ∀ n, P18088392256897801877.a n = A269906 n

end A269906

/-!
# A269907: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 1", based on the 5-celled von Neumann neighborhood.

The programs for A269907, the canonical program `A269907.P12380457780295308732` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269907 has offset 0).

The definition of A269907 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269907.P9805843028922767224

`ogf((1-3x+30x^2-40x^3)/(1-7x+14x^2-8x^3))`
-/

namespace A269907.P9805843028922767224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 30, -40] [1, -7, 14, -8] n

end

end A269907.P9805843028922767224

namespace A269907

/-- `ogf((1-3x+30x^2-40x^3)/(1-7x+14x^2-8x^3))` -/
def P9805843028922767224.Spec : Prop :=
  ∀ n, P9805843028922767224.a n = A269907 n

end A269907

/-! ## A269907.P12577551976673132196

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=4, a(2)=44, a(3)=220`
-/

namespace A269907.P12577551976673132196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 44, 220] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A269907.P12577551976673132196

namespace A269907

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P12577551976673132196.Spec : Prop :=
  ∀ n, P12577551976673132196.a n = A269907 n

end A269907

/-! ## A269907.P12380457780295308732

`lcm(4, a(n-1)+or(3, 2^n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269907

/-- `lcm(4, a(n-1)+or(3, 2^n))` -/
def P12380457780295308732.Spec : Prop :=
  ∀ n, (P12380457780295308732.a n : ℤ) = A269907 n

theorem P12380457780295308732.correct : P12380457780295308732.Spec := by
  intro n
  simp only [A269907]

end A269907

/-! ## A269907.P10843437625456389174

`4*or(a(n-1)+7, a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A269907.P10843437625456389174
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * Nat.lor (a (n - 1) + 7) (a (n - 2))

end

end A269907.P10843437625456389174

namespace A269907

/-- `4*or(a(n-1)+7, a(n-2))` -/
def P10843437625456389174.Spec : Prop :=
  ∀ n, (P10843437625456389174.a n : ℤ) = A269907 n

end A269907

/-! ## A269907.P11771029311617996889

`or(2^(n+2)-4, ∑[ceil(atan(n))^n]²)`
-/

namespace A269907.P11771029311617996889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n : ℝ)⌉ ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((2 ^ (n + 2) : ℤ) - 4) ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2)

end

end A269907.P11771029311617996889

namespace A269907

/-- `or(2^(n+2)-4, ∑[ceil(atan(n))^n]²)` -/
def P11771029311617996889.Spec : Prop :=
  ∀ n, P11771029311617996889.a n = A269907 n

end A269907

/-! ## A269907.P7976106993908954406

`abs(or(4, -A270935(n)))`
-/

namespace A269907.P7976106993908954406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 4 (-A270935 n)|

end

end A269907.P7976106993908954406

namespace A269907

/-- `abs(or(4, -A270935(n)))` -/
def P7976106993908954406.Spec : Prop :=
  ∀ n, P7976106993908954406.a n = A269907 n

end A269907

/-! ## A269907.P2849652240467516645

`A165665(n)+a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A269907.P2849652240467516645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  A165665 n + a (n - 1)

end

end A269907.P2849652240467516645

namespace A269907

/-- `A165665(n)+a(n-1)` -/
def P2849652240467516645.Spec : Prop :=
  ∀ n, P2849652240467516645.a n = A269907 n

end A269907

/-! ## A269907.P3009888818118658526

`A269911(n)+A057428(n)`
-/

namespace A269907.P3009888818118658526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269911 n + A057428 n

end

end A269907.P3009888818118658526

namespace A269907

/-- `A269911(n)+A057428(n)` -/
def P3009888818118658526.Spec : Prop :=
  ∀ n, P3009888818118658526.a n = A269907 n

end A269907

/-! ## A269907.P789716489371476636

`A269911(n)-A057427(n)`
-/

namespace A269907.P789716489371476636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269911 n - A057427 n

end

end A269907.P789716489371476636

namespace A269907

/-- `A269911(n)-A057427(n)` -/
def P789716489371476636.Spec : Prop :=
  ∀ n, P789716489371476636.a n = A269907 n

end A269907

/-! ## A269907.P16850561373328719244

`A273832(n)-A157928(n)`
-/

namespace A269907.P16850561373328719244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273832 n - A157928 n

end

end A269907.P16850561373328719244

namespace A269907

/-- `A273832(n)-A157928(n)` -/
def P16850561373328719244.Spec : Prop :=
  ∀ n, P16850561373328719244.a n = A269907 n

end A269907

/-! ## A269907.P12342599081592643309

`A270935(n)/A373565(n)`
-/

namespace A269907.P12342599081592643309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A270935 n : ℚ) / (A373565 n : ℚ)

end

end A269907.P12342599081592643309

namespace A269907

/-- `A270935(n)/A373565(n)` -/
def P12342599081592643309.Spec : Prop :=
  ∀ n, P12342599081592643309.a n = (A269907 n : ℚ)

end A269907

/-! ## A269907.P960498266525898518

`lcm(A123932(n), A156589(n))`
-/

namespace A269907.P960498266525898518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A123932 n) (A156589 n)

end

end A269907.P960498266525898518

namespace A269907

/-- `lcm(A123932(n), A156589(n))` -/
def P960498266525898518.Spec : Prop :=
  ∀ n, (P960498266525898518.a n : ℤ) = A269907 n

end A269907

/-! ## A269907.P9663999864027154023

`A273310(n)+4*A157928(n)`
-/

namespace A269907.P9663999864027154023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n + 4 * A157928 n

end

end A269907.P9663999864027154023

namespace A269907

/-- `A273310(n)+4*A157928(n)` -/
def P9663999864027154023.Spec : Prop :=
  ∀ n, P9663999864027154023.a n = A269907 n

end A269907

/-! ## A269907.P12894977941836392977

`A271061(n)-4*A057427(n)`
-/

namespace A269907.P12894977941836392977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271061 n - 4 * A057427 n

end

end A269907.P12894977941836392977

namespace A269907

/-- `A271061(n)-4*A057427(n)` -/
def P12894977941836392977.Spec : Prop :=
  ∀ n, P12894977941836392977.a n = A269907 n

end A269907

/-! ## A269907.P3114796628115531141

`A270935(n)/A000041(C(2, n))`
-/

namespace A269907.P3114796628115531141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A270935 n : ℚ) / (A000041 (Nat.choose 2 n) : ℚ)

end

end A269907.P3114796628115531141

namespace A269907

/-- `A270935(n)/A000041(C(2, n))` -/
def P3114796628115531141.Spec : Prop :=
  ∀ n, P3114796628115531141.a n = (A269907 n : ℚ)

end A269907

/-! ## A269907.P4195760505139288939

`or(A095121(n)², A028399(n+2))`
-/

namespace A269907.P4195760505139288939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A095121 n ^ 2) (A028399 (n + 2))

end

end A269907.P4195760505139288939

namespace A269907

/-- `or(A095121(n)², A028399(n+2))` -/
def P4195760505139288939.Spec : Prop :=
  ∀ n, P4195760505139288939.a n = A269907 n

end A269907

/-! ## A269907.P15426716784878828362

`or((2-A000007(n))², A273310(n))`
-/

namespace A269907.P15426716784878828362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((2 - A000007 n) ^ 2) (A273310 n)

end

end A269907.P15426716784878828362

namespace A269907

/-- `or((2-A000007(n))², A273310(n))` -/
def P15426716784878828362.Spec : Prop :=
  ∀ n, P15426716784878828362.a n = A269907 n

end A269907

/-! ## A269907.P7243078758264067100

`A060867(n+1)-5*A057427(n)`
-/

namespace A269907.P7243078758264067100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060867 (n + 1) - 5 * A057427 n

end

end A269907.P7243078758264067100

namespace A269907

/-- `A060867(n+1)-5*A057427(n)` -/
def P7243078758264067100.Spec : Prop :=
  ∀ n, P7243078758264067100.a n = A269907 n

end A269907

/-! ## A269907.P1915580712529484694

`A269911(n)-and(1, A069051(n+1))`
-/

namespace A269907.P1915580712529484694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269911 n - Int.land 1 (A069051 (n + 1))

end

end A269907.P1915580712529484694

namespace A269907

/-- `A269911(n)-and(1, A069051(n+1))` -/
def P1915580712529484694.Spec : Prop :=
  ∀ n, P1915580712529484694.a n = A269907 n

end A269907

/-! ## A269907.P11822833225565628122

`xor(A178334(A178334(n)²), A269911(n))`
-/

namespace A269907.P11822833225565628122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A178334 (A178334 n ^ 2).toNat) (A269911 n)

end

end A269907.P11822833225565628122

namespace A269907

/-- `xor(A178334(A178334(n)²), A269911(n))` -/
def P11822833225565628122.Spec : Prop :=
  ∀ n, P11822833225565628122.a n = A269907 n

end A269907

/-!
# A269908: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 1", based on the 5-celled von Neumann neighborhood.

The programs for A269908, the canonical program `A269908.P7339070416601374082` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269908 has offset 0).

The definition of A269908 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3428 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269908.P14495768707058119832

`ogf((1+4x-2x^2+32x^3+x^4-4x^5)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`
-/

namespace A269908.P14495768707058119832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -2, 32, 1, -4] [1, -1, -3, 3, 3, -3, -1, 1] n

end

end A269908.P14495768707058119832

namespace A269908

/-- `ogf((1+4x-2x^2+32x^3+x^4-4x^5)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P14495768707058119832.Spec : Prop :=
  ∀ n, P14495768707058119832.a n = A269908 n

end A269908

/-! ## A269908.P12428412974926561257

`∑[(∑[8*n]-4)^and(1, n)]`
-/

namespace A269908.P12428412974926561257
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 4) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269908.P12428412974926561257

namespace A269908

/-- `∑[(∑[8*n]-4)^and(1, n)]` -/
def P12428412974926561257.Spec : Prop :=
  ∀ n, P12428412974926561257.a n = A269908 n

end A269908

/-! ## A269908.P7339070416601374082

`∑[gcd(5-Δ[n²]², and(1, n+1))]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269908

/-- `∑[gcd(5-Δ[n²]², and(1, n+1))]` -/
def P7339070416601374082.Spec : Prop :=
  ∀ n, (P7339070416601374082.a n : ℤ) = A269908 n

theorem P7339070416601374082.correct : P7339070416601374082.Spec := by
  intro n
  simp only [A269908]

end A269908

/-! ## A269908.P17495730063215624438

`a(n-1)+((2*n+1)²-5)^and(1, n)` with `a(0)=1`
-/

namespace A269908.P17495730063215624438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (((2 * n + 1) ^ 2 : ℤ) - 5) ^ Nat.land 1 n

end

end A269908.P17495730063215624438

namespace A269908

/-- `a(n-1)+((2*n+1)²-5)^and(1, n)` -/
def P17495730063215624438.Spec : Prop :=
  ∀ n, P17495730063215624438.a n = A269908 n

end A269908

/-! ## A269908.P16023877461411984504

`∑[A269910(n)-and(1, n)]`
-/

namespace A269908.P16023877461411984504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269908.P16023877461411984504

namespace A269908

/-- `∑[A269910(n)-and(1, n)]` -/
def P16023877461411984504.Spec : Prop :=
  ∀ n, P16023877461411984504.a n = A269908 n

end A269908

/-! ## A269908.P10400884205930782780

`∑[A269910(n)-A000035(n)]`
-/

namespace A269908.P10400884205930782780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269908.P10400884205930782780

namespace A269908

/-- `∑[A269910(n)-A000035(n)]` -/
def P10400884205930782780.Spec : Prop :=
  ∀ n, P10400884205930782780.a n = A269908 n

end A269908

/-! ## A269908.P18051319186292050810

`∑[A272007(n)-4]+4`
-/

namespace A269908.P18051319186292050810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272007 n - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A269908.P18051319186292050810

namespace A269908

/-- `∑[A272007(n)-4]+4` -/
def P18051319186292050810.Spec : Prop :=
  ∀ n, P18051319186292050810.a n = A269908 n

end A269908

/-! ## A269908.P17427175937803090786

`∑[A269906(n)]`
-/

namespace A269908.P17427175937803090786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269906 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269908.P17427175937803090786

namespace A269908

/-- `∑[A269906(n)]` -/
def P17427175937803090786.Spec : Prop :=
  ∀ n, P17427175937803090786.a n = A269908 n

end A269908

/-! ## A269908.P11012152676619286554

`A272009(n)-4*n`
-/

namespace A269908.P11012152676619286554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272009 n - (4 * n : ℤ)

end

end A269908.P11012152676619286554

namespace A269908

/-- `A272009(n)-4*n` -/
def P11012152676619286554.Spec : Prop :=
  ∀ n, P11012152676619286554.a n = A269908 n

end A269908

/-! ## A269908.P4237305270892104078

`A271062(n)-A168273(n+1)`
-/

namespace A269908.P4237305270892104078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271062 n - A168273 (n + 1)

end

end A269908.P4237305270892104078

namespace A269908

/-- `A271062(n)-A168273(n+1)` -/
def P4237305270892104078.Spec : Prop :=
  ∀ n, P4237305270892104078.a n = A269908 n

end A269908

/-! ## A269908.P7921061548671363001

`A269912(n)-A110654(n)`
-/

namespace A269908.P7921061548671363001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269912 n - A110654 n

end

end A269908.P7921061548671363001

namespace A269908

/-- `A269912(n)-A110654(n)` -/
def P7921061548671363001.Spec : Prop :=
  ∀ n, P7921061548671363001.a n = A269908 n

end A269908

/-! ## A269908.P18276911571299537888

`∑[A088440(A273405(n))]`
-/

namespace A269908.P18276911571299537888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088440 (A273405 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269908.P18276911571299537888

namespace A269908

/-- `∑[A088440(A273405(n))]` -/
def P18276911571299537888.Spec : Prop :=
  ∀ n, P18276911571299537888.a n = A269908 n

end A269908

/-!
# A269909: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 1", based on the 5-celled von Neumann neighborhood.

The programs for A269909, the canonical program `A269909.P10602987874060615478` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269909 has offset 0).

The definition of A269909 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269909.P987936405167417729

`ogf((3+34x^2-5x^4)/(1+x-2x^2-2x^3+x^4+x^5))`
-/

namespace A269909.P987936405167417729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 34, 0, -5] [1, 1, -2, -2, 1, 1] n

end

end A269909.P987936405167417729

namespace A269909

/-- `ogf((3+34x^2-5x^4)/(1+x-2x^2-2x^3+x^4+x^5))` -/
def P987936405167417729.Spec : Prop :=
  ∀ n, P987936405167417729.a n = A269909 n

end A269909

/-! ## A269909.P4905567881195538562

`4-(-1)^n+(4+8*(-1)^n)*n+4*(-1)^n*n²`
-/

namespace A269909.P4905567881195538562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (-1) ^ n + (4 + 8 * (-1) ^ n) * (n : ℤ) + 4 * (-1) ^ n * (n ^ 2 : ℤ)

end

end A269909.P4905567881195538562

namespace A269909

/-- `4-(-1)^n+(4+8*(-1)^n)*n+4*(-1)^n*n²` -/
def P4905567881195538562.Spec : Prop :=
  ∀ n, P4905567881195538562.a n = A269909 n

end A269909

/-! ## A269909.P18242633921279956067

`Δ[((2*n+1)²-5)^and(1, n)]`
-/

namespace A269909.P18242633921279956067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n + 1) ^ 2 : ℤ) - 5) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P18242633921279956067

namespace A269909

/-- `Δ[((2*n+1)²-5)^and(1, n)]` -/
def P18242633921279956067.Spec : Prop :=
  ∀ n, P18242633921279956067.a n = A269909 n

end A269909

/-! ## A269909.P10602987874060615478

`Δ[gcd(5-Δ[n²]², and(1, n+1))]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269909

/-- `Δ[gcd(5-Δ[n²]², and(1, n+1))]` -/
def P10602987874060615478.Spec : Prop :=
  ∀ n, P10602987874060615478.a n = A269909 n

theorem P10602987874060615478.correct : P10602987874060615478.Spec := by
  intro n
  simp only [A269909]

end A269909

/-! ## A269909.P5958987260618180693

`xor(4, Δ[((2*n+1)²-2)*and(1, n)])`
-/

namespace A269909.P5958987260618180693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n + 1) ^ 2 : ℤ) - 2) * (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (f1 (n + 1) - f1 n)

end

end A269909.P5958987260618180693

namespace A269909

/-- `xor(4, Δ[((2*n+1)²-2)*and(1, n)])` -/
def P5958987260618180693.Spec : Prop :=
  ∀ n, P5958987260618180693.a n = A269909 n

end A269909

/-! ## A269909.P4714421986951253944

`Δ[A269906(n)]`
-/

namespace A269909.P4714421986951253944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269906 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P4714421986951253944

namespace A269909

/-- `Δ[A269906(n)]` -/
def P4714421986951253944.Spec : Prop :=
  ∀ n, P4714421986951253944.a n = A269909 n

end A269909

/-! ## A269909.P12220168415422637718

`xor(4, A271064(n))`
-/

namespace A269909.P12220168415422637718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A271064 n)

end

end A269909.P12220168415422637718

namespace A269909

/-- `xor(4, A271064(n))` -/
def P12220168415422637718.Spec : Prop :=
  ∀ n, P12220168415422637718.a n = A269909 n

end A269909

/-! ## A269909.P16590203760698253379

`xor(4, Δ[A271060(n)])`
-/

namespace A269909.P16590203760698253379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (f1 (n + 1) - f1 n)

end

end A269909.P16590203760698253379

namespace A269909

/-- `xor(4, Δ[A271060(n)])` -/
def P16590203760698253379.Spec : Prop :=
  ∀ n, P16590203760698253379.a n = A269909 n

end A269909

/-! ## A269909.P6839051702274090866

`Δ[A269910(n)+gcd(2, n)]`
-/

namespace A269909.P6839051702274090866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n + (Nat.gcd 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P6839051702274090866

namespace A269909

/-- `Δ[A269910(n)+gcd(2, n)]` -/
def P6839051702274090866.Spec : Prop :=
  ∀ n, P6839051702274090866.a n = A269909 n

end A269909

/-! ## A269909.P14335025521478205841

`Δ[xor(1, A266258(n+1)²)]`
-/

namespace A269909.P14335025521478205841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A266258 (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P14335025521478205841

namespace A269909

/-- `Δ[xor(1, A266258(n+1)²)]` -/
def P14335025521478205841.Spec : Prop :=
  ∀ n, P14335025521478205841.a n = A269909 n

end A269909

/-! ## A269909.P1043089764574633297

`Δ[A086955(A266303(n))]`
-/

namespace A269909.P1043089764574633297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086955 (A266303 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P1043089764574633297

namespace A269909

/-- `Δ[A086955(A266303(n))]` -/
def P1043089764574633297.Spec : Prop :=
  ∀ n, P1043089764574633297.a n = A269909 n

end A269909

/-! ## A269909.P9770989333199513937

`Δ[A269910(n)-A000035(n)]`
-/

namespace A269909.P9770989333199513937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P9770989333199513937

namespace A269909

/-- `Δ[A269910(n)-A000035(n)]` -/
def P9770989333199513937.Spec : Prop :=
  ∀ n, P9770989333199513937.a n = A269909 n

end A269909

/-! ## A269909.P1827420127136847371

`xor(A176415(n), A269913(n))`
-/

namespace A269909.P1827420127136847371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A176415 n) (A269913 n)

end

end A269909.P1827420127136847371

namespace A269909

/-- `xor(A176415(n), A269913(n))` -/
def P1827420127136847371.Spec : Prop :=
  ∀ n, P1827420127136847371.a n = A269909 n

end A269909

/-! ## A269909.P238137907304635292

`A272010(n)%(∑[n+1]+1)²`
-/

namespace A269909.P238137907304635292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A272010 n) (((∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2 : ℕ) : ℤ)

end

end A269909.P238137907304635292

namespace A269909

/-- `A272010(n)%(∑[n+1]+1)²` -/
def P238137907304635292.Spec : Prop :=
  ∀ n, P238137907304635292.a n = A269909 n

end A269909

/-! ## A269909.P12999581511768936199

`Δ[(A265056(n)-2)*A000035(n)]`
-/

namespace A269909.P12999581511768936199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A265056 n - 2) * A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P12999581511768936199

namespace A269909

/-- `Δ[(A265056(n)-2)*A000035(n)]` -/
def P12999581511768936199.Spec : Prop :=
  ∀ n, P12999581511768936199.a n = A269909 n

end A269909

/-! ## A269909.P16984989446282238357

`Δ[A272007(n)-A272007(2*n)]`
-/

namespace A269909.P16984989446282238357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272007 n - A272007 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P16984989446282238357

namespace A269909

/-- `Δ[A272007(n)-A272007(2*n)]` -/
def P16984989446282238357.Spec : Prop :=
  ∀ n, P16984989446282238357.a n = A269909 n

end A269909

/-! ## A269909.P4342893438876976768

`Δ[A088440(A273405(n))]`
-/

namespace A269909.P4342893438876976768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088440 (A273405 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269909.P4342893438876976768

namespace A269909

/-- `Δ[A088440(A273405(n))]` -/
def P4342893438876976768.Spec : Prop :=
  ∀ n, P4342893438876976768.a n = A269909 n

end A269909

/-!
# A269910: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 3", based on the 5-celled von Neumann neighborhood.

The programs for A269910, the canonical program `A269910.P285311053357349813` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269910 has offset 0).

The definition of A269910 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3446 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269910.P18337048871379818983

`ogf((1+5x-2x^2+30x^3+x^4-3x^5)/(1-3x^2+3x^4-x^6))`
-/

namespace A269910.P18337048871379818983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -2, 30, 1, -3] [1, 0, -3, 0, 3, 0, -1] n

end

end A269910.P18337048871379818983

namespace A269910

/-- `ogf((1+5x-2x^2+30x^3+x^4-3x^5)/(1-3x^2+3x^4-x^6))` -/
def P18337048871379818983.Spec : Prop :=
  ∀ n, P18337048871379818983.a n = A269910 n

/-- Found by the tactic `generating_function`. -/
theorem P18337048871379818983.correct : P18337048871379818983.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269910, Nat.add_sub_cancel, A269910.P18337048871379818983.a, A269910.P285311053357349813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269910

/-! ## A269910.P285311053357349813

`3*a(n-2)-3*a(n-4)+a(n-6)` with `a(0)=1, a(1)=5, a(2)=1, a(3)=45, a(4)=1, a(5)=117`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269910

/-- `3*a(n-2)-3*a(n-4)+a(n-6)` -/
def P285311053357349813.Spec : Prop :=
  ∀ n, P285311053357349813.a n = A269910 n

theorem P285311053357349813.correct : P285311053357349813.Spec := by
  intro n
  simp only [A269910]

end A269910

/-! ## A269910.P3367811015590020058

`(∑[8*n]-3)^(n%2)`
-/

namespace A269910.P3367811015590020058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 3) ^ (n % 2)

end

end A269910.P3367811015590020058

namespace A269910

/-- `(∑[8*n]-3)^(n%2)` -/
def P3367811015590020058.Spec : Prop :=
  ∀ n, P3367811015590020058.a n = A269910 n

end A269910

/-! ## A269910.P12058850061687863224

`(∑[8*n]-3)^and(1, n)`
-/

namespace A269910.P12058850061687863224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 3) ^ Nat.land 1 n

end

end A269910.P12058850061687863224

namespace A269910

/-- `(∑[8*n]-3)^and(1, n)` -/
def P12058850061687863224.Spec : Prop :=
  ∀ n, P12058850061687863224.a n = A269910 n

end A269910

/-! ## A269910.P14226677627712626694

`gcd((2*n+1)²-4, (n+1)%2)`
-/

namespace A269910.P14226677627712626694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((2 * n + 1) ^ 2 : ℤ) - 4) (((n + 1) % 2 : ℕ) : ℤ)

end

end A269910.P14226677627712626694

namespace A269910

/-- `gcd((2*n+1)²-4, (n+1)%2)` -/
def P14226677627712626694.Spec : Prop :=
  ∀ n, (P14226677627712626694.a n : ℤ) = A269910 n

end A269910

/-! ## A269910.P9815003301816214180

`or(1, ((2*n+1)²-5)^and(1, n))`
-/

namespace A269910.P9815003301816214180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((((2 * n + 1) ^ 2 : ℤ) - 5) ^ Nat.land 1 n)

end

end A269910.P9815003301816214180

namespace A269910

/-- `or(1, ((2*n+1)²-5)^and(1, n))` -/
def P9815003301816214180.Spec : Prop :=
  ∀ n, P9815003301816214180.a n = A269910 n

end A269910

/-! ## A269910.P11080499705539252471

`(n²-1+n)*4*and(1, n)+1`
-/

namespace A269910.P11080499705539252471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - 1 + (n : ℤ)) * (4 * Nat.land 1 n : ℤ) + 1

end

end A269910.P11080499705539252471

namespace A269910

/-- `(n²-1+n)*4*and(1, n)+1` -/
def P11080499705539252471.Spec : Prop :=
  ∀ n, P11080499705539252471.a n = A269910 n

end A269910

/-! ## A269910.P5749556194935059726

`(xor(1, -n)-n)²-(a(n-1)+3)` with `a(0)=1`
-/

namespace A269910.P5749556194935059726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.xor 1 (-(n : ℤ)) - (n : ℤ)) ^ 2 - (a (n - 1) + 3)

end

end A269910.P5749556194935059726

namespace A269910

/-- `(xor(1, -n)-n)²-(a(n-1)+3)` -/
def P5749556194935059726.Spec : Prop :=
  ∀ n, P5749556194935059726.a n = A269910 n

end A269910

/-! ## A269910.P8421819230122371301

`(xor(1, -n)-n)²-3-a(n-1)` with `a(0)=1`
-/

namespace A269910.P8421819230122371301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.xor 1 (-(n : ℤ)) - (n : ℤ)) ^ 2 - 3 - a (n - 1)

end

end A269910.P8421819230122371301

namespace A269910

/-- `(xor(1, -n)-n)²-3-a(n-1)` -/
def P8421819230122371301.Spec : Prop :=
  ∀ n, P8421819230122371301.a n = A269910 n

end A269910

/-! ## A269910.P6227557134541140020

`A347634(xor(3, 2*n)+1)-3`
-/

namespace A269910.P6227557134541140020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347634 (Nat.xor 3 (2 * n) + 1) - 3

end

end A269910.P6227557134541140020

namespace A269910

/-- `A347634(xor(3, 2*n)+1)-3` -/
def P6227557134541140020.Spec : Prop :=
  ∀ n, P6227557134541140020.a n = A269910 n

end A269910

/-! ## A269910.P2626318886540352613

`(n²-1+n)*and(4, A004767(n))+1`
-/

namespace A269910.P2626318886540352613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - 1 + (n : ℤ)) * Int.land 4 (A004767 n) + 1

end

end A269910.P2626318886540352613

namespace A269910

/-- `(n²-1+n)*and(4, A004767(n))+1` -/
def P2626318886540352613.Spec : Prop :=
  ∀ n, P2626318886540352613.a n = A269910 n

end A269910

/-! ## A269910.P9633983585054953559

`(2*n-1)^and(1, n)*A266072(n+2)`
-/

namespace A269910.P9633983585054953559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 1) ^ Nat.land 1 n * A266072 (n + 2)

end

end A269910.P9633983585054953559

namespace A269910

/-- `(2*n-1)^and(1, n)*A266072(n+2)` -/
def P9633983585054953559.Spec : Prop :=
  ∀ n, P9633983585054953559.a n = A269910 n

end A269910

/-! ## A269910.P9423947890905014607

`A266072(n+2)*A266072(n)`
-/

namespace A269910.P9423947890905014607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266072 (n + 2) * A266072 n

end

end A269910.P9423947890905014607

namespace A269910

/-- `A266072(n+2)*A266072(n)` -/
def P9423947890905014607.Spec : Prop :=
  ∀ n, P9423947890905014607.a n = A269910 n

end A269910

/-! ## A269910.P11769038832278727734

`or(1, A269906(n))`
-/

namespace A269910.P11769038832278727734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A269906 n)

end

end A269910.P11769038832278727734

namespace A269910

/-- `or(1, A269906(n))` -/
def P11769038832278727734.Spec : Prop :=
  ∀ n, P11769038832278727734.a n = A269910 n

end A269910

/-! ## A269910.P5051429080082977207

`A269906(n)+A000035(n)`
-/

namespace A269910.P5051429080082977207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269906 n + A000035 n

end

end A269910.P5051429080082977207

namespace A269910

/-- `A269906(n)+A000035(n)` -/
def P5051429080082977207.Spec : Prop :=
  ∀ n, P5051429080082977207.a n = A269910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5051429080082977207.correct : P5051429080082977207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269910] [A269910.P5051429080082977207.a, A269910.P285311053357349813.a] [A000035, A000035.P2023072528413494694.a, A269906, A269906.P6903779190407349025.a]

end A269910

/-! ## A269910.P5485751539767614324

`A271060(n)-A010674(n)`
-/

namespace A269910.P5485751539767614324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271060 n - A010674 n

end

end A269910.P5485751539767614324

namespace A269910

/-- `A271060(n)-A010674(n)` -/
def P5485751539767614324.Spec : Prop :=
  ∀ n, P5485751539767614324.a n = A269910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5485751539767614324.correct : P5485751539767614324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269910] [A269910.P5485751539767614324.a, A269910.P285311053357349813.a] [A010674, A010674.P10505680542551797590.a, A271060, A271060.P11107125411431528782.a]

end A269910

/-! ## A269910.P3150082253854295561

`A269912(n+1)-(A269913(n)+A269912(n))`
-/

namespace A269910.P3150082253854295561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269912 (n + 1) - (A269913 n + A269912 n)

end

end A269910.P3150082253854295561

namespace A269910

/-- `A269912(n+1)-(A269913(n)+A269912(n))` -/
def P3150082253854295561.Spec : Prop :=
  ∀ n, P3150082253854295561.a n = A269910 n

end A269910

/-! ## A269910.P8044992724662893751

`A265056(n*and(1, n))`
-/

namespace A269910.P8044992724662893751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265056 (n * Nat.land 1 n)

end

end A269910.P8044992724662893751

namespace A269910

/-- `A265056(n*and(1, n))` -/
def P8044992724662893751.Spec : Prop :=
  ∀ n, P8044992724662893751.a n = A269910 n

end A269910

/-! ## A269910.P11651049242315047660

`gcd(A056594(n), A265056(n))`
-/

namespace A269910.P11651049242315047660
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056594 n) (A265056 n)

end

end A269910.P11651049242315047660

namespace A269910

/-- `gcd(A056594(n), A265056(n))` -/
def P11651049242315047660.Spec : Prop :=
  ∀ n, (P11651049242315047660.a n : ℤ) = A269910 n

end A269910

/-! ## A269910.P6735849962273594572

`and(A033999(n), A265056(n))`
-/

namespace A269910.P6735849962273594572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A265056 n)

end

end A269910.P6735849962273594572

namespace A269910

/-- `and(A033999(n), A265056(n))` -/
def P6735849962273594572.Spec : Prop :=
  ∀ n, P6735849962273594572.a n = A269910 n

end A269910

/-!
# A269911: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 3", based on the 5-celled von Neumann neighborhood.

The programs for A269911, the canonical program `A269911.P6085798710589216768` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269911 has offset 0).

The definition of A269911 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269911.P14763327759015775287

`ogf((1-2x+24x^2-32x^3)/(1-7x+14x^2-8x^3))`
-/

namespace A269911.P14763327759015775287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 24, -32] [1, -7, 14, -8] n

end

end A269911.P14763327759015775287

namespace A269911

/-- `ogf((1-2x+24x^2-32x^3)/(1-7x+14x^2-8x^3))` -/
def P14763327759015775287.Spec : Prop :=
  ∀ n, P14763327759015775287.a n = A269911 n

end A269911

/-! ## A269911.P16105922397690164358

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=5, a(2)=45, a(3)=221`
-/

namespace A269911.P16105922397690164358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 45, 221] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A269911.P16105922397690164358

namespace A269911

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P16105922397690164358.Spec : Prop :=
  ∀ n, P16105922397690164358.a n = A269911 n

end A269911

/-! ## A269911.P6085798710589216768

`abs(∑[2^n]²-3)-1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269911

/-- `abs(∑[2^n]²-3)-1` -/
def P6085798710589216768.Spec : Prop :=
  ∀ n, P6085798710589216768.a n = A269911 n

theorem P6085798710589216768.correct : P6085798710589216768.Spec := by
  intro n
  simp only [A269911]

end A269911

/-! ## A269911.P12601514781054282267

`xor(∑[4^n-2^n], ∑[2^n*∑[2^n]])`
-/

namespace A269911.P12601514781054282267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - (2 ^ n : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f3 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A269911.P12601514781054282267

namespace A269911

/-- `xor(∑[4^n-2^n], ∑[2^n*∑[2^n]])` -/
def P12601514781054282267.Spec : Prop :=
  ∀ n, P12601514781054282267.a n = A269911 n

end A269911

/-! ## A269911.P3727862842040944173

`or(1, A269907(n))`
-/

namespace A269911.P3727862842040944173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A269907 n)

end

end A269911.P3727862842040944173

namespace A269911

/-- `or(1, A269907(n))` -/
def P3727862842040944173.Spec : Prop :=
  ∀ n, P3727862842040944173.a n = A269911 n

end A269911

/-! ## A269911.P15037732906063519204

`or(1, A273832(n))`
-/

namespace A269911.P15037732906063519204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A273832 n)

end

end A269911.P15037732906063519204

namespace A269911

/-- `or(1, A273832(n))` -/
def P15037732906063519204.Spec : Prop :=
  ∀ n, P15037732906063519204.a n = A269911 n

end A269911

/-! ## A269911.P9736291723838509657

`abs(2-abs(A093112(n+1)))`
-/

namespace A269911.P9736291723838509657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 - |A093112 (n + 1)|)|

end

end A269911.P9736291723838509657

namespace A269911

/-- `abs(2-abs(A093112(n+1)))` -/
def P9736291723838509657.Spec : Prop :=
  ∀ n, P9736291723838509657.a n = A269911 n

end A269911

/-! ## A269911.P9940841811419226910

`abs(1-abs(5-A191341(n+1)))`
-/

namespace A269911.P9940841811419226910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(1 - |5 - A191341 (n + 1)|)|

end

end A269911.P9940841811419226910

namespace A269911

/-- `abs(1-abs(5-A191341(n+1)))` -/
def P9940841811419226910.Spec : Prop :=
  ∀ n, P9940841811419226910.a n = A269911 n

end A269911

/-! ## A269911.P15532828851060588775

`abs(2-abs(∑[A000079(n)]²-2))`
-/

namespace A269911.P15532828851060588775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 - |(∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - 2|)|

end

end A269911.P15532828851060588775

namespace A269911

/-- `abs(2-abs(∑[A000079(n)]²-2))` -/
def P15532828851060588775.Spec : Prop :=
  ∀ n, P15532828851060588775.a n = A269911 n

end A269911

/-! ## A269911.P14835679637667709546

`abs(2-abs(A000225(n+1)²-2))`
-/

namespace A269911.P14835679637667709546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 - |A000225 (n + 1) ^ 2 - 2|)|

end

end A269911.P14835679637667709546

namespace A269911

/-- `abs(2-abs(A000225(n+1)²-2))` -/
def P14835679637667709546.Spec : Prop :=
  ∀ n, P14835679637667709546.a n = A269911 n

end A269911

/-! ## A269911.P9911854286211427518

`and(a(n-1), ∑[2^n])*A048578(n)` with `a(0)=1`
-/

namespace A269911.P9911854286211427518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (a (n - 1)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A048578 n

end

end A269911.P9911854286211427518

namespace A269911

/-- `and(a(n-1), ∑[2^n])*A048578(n)` -/
def P9911854286211427518.Spec : Prop :=
  ∀ n, P9911854286211427518.a n = A269911 n

end A269911

/-! ## A269911.P7902061848163482604

`and(A093112(n+1), A141725(n))`
-/

namespace A269911.P7902061848163482604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A093112 (n + 1)) (A141725 n)

end

end A269911.P7902061848163482604

namespace A269911

/-- `and(A093112(n+1), A141725(n))` -/
def P7902061848163482604.Spec : Prop :=
  ∀ n, P7902061848163482604.a n = A269911 n

end A269911

/-! ## A269911.P16392982774455729245

`or(A271051(2*n), A271055(n))`
-/

namespace A269911.P16392982774455729245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A271051 (2 * n)) (A271055 n)

end

end A269911.P16392982774455729245

namespace A269911

/-- `or(A271051(2*n), A271055(n))` -/
def P16392982774455729245.Spec : Prop :=
  ∀ n, P16392982774455729245.a n = A269911 n

end A269911

/-! ## A269911.P618589751125918373

`∑[lcm(A063759(2*n), A083329(n))]`
-/

namespace A269911.P618589751125918373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A063759 (2 * n)) (A083329 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269911.P618589751125918373

namespace A269911

/-- `∑[lcm(A063759(2*n), A083329(n))]` -/
def P618589751125918373.Spec : Prop :=
  ∀ n, (P618589751125918373.a n : ℤ) = A269911 n

end A269911

/-! ## A269911.P6560095470388052270

`(A132738(n)-n)*Δ[A132738(n)]`
-/

namespace A269911.P6560095470388052270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A132738 n - (n : ℤ)) * (f1 (n + 1) - f1 n)

end

end A269911.P6560095470388052270

namespace A269911

/-- `(A132738(n)-n)*Δ[A132738(n)]` -/
def P6560095470388052270.Spec : Prop :=
  ∀ n, P6560095470388052270.a n = A269911 n

end A269911

/-! ## A269911.P3221145426825885020

`or(A028399(n+2)+1, A095121(n)²)`
-/

namespace A269911.P3221145426825885020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A028399 (n + 2) + 1) (A095121 n ^ 2)

end

end A269911.P3221145426825885020

namespace A269911

/-- `or(A028399(n+2)+1, A095121(n)²)` -/
def P3221145426825885020.Spec : Prop :=
  ∀ n, P3221145426825885020.a n = A269911 n

end A269911

/-! ## A269911.P7548861534564858226

`and(A290073(2*n+1)-A284353(n+1), A284353(2*n+1))`
-/

namespace A269911.P7548861534564858226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290073 (2 * n + 1) - A284353 (n + 1)) (A284353 (2 * n + 1))

end

end A269911.P7548861534564858226

namespace A269911

/-- `and(A290073(2*n+1)-A284353(n+1), A284353(2*n+1))` -/
def P7548861534564858226.Spec : Prop :=
  ∀ n, P7548861534564858226.a n = A269911 n

end A269911

/-!
# A269912: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 3", based on the 5-celled von Neumann neighborhood.

The programs for A269912, the canonical program `A269912.P15061895687565313829` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269912 has offset 0).

The definition of A269912 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3158 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269912.P622519670678077944

`ogf((1+5x-2x^2+30x^3+x^4-3x^5)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`
-/

namespace A269912.P622519670678077944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -2, 30, 1, -3] [1, -1, -3, 3, 3, -3, -1, 1] n

end

end A269912.P622519670678077944

namespace A269912

/-- `ogf((1+5x-2x^2+30x^3+x^4-3x^5)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P622519670678077944.Spec : Prop :=
  ∀ n, P622519670678077944.a n = A269912 n

end A269912

/-! ## A269912.P3926653242472457474

`∑[(∑[8*n]-3)^(n%2)]`
-/

namespace A269912.P3926653242472457474
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 3) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P3926653242472457474

namespace A269912

/-- `∑[(∑[8*n]-3)^(n%2)]` -/
def P3926653242472457474.Spec : Prop :=
  ∀ n, P3926653242472457474.a n = A269912 n

end A269912

/-! ## A269912.P15061895687565313829

`∑[and(∑[8*n]-3, (-1)^n)]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269912

/-- `∑[and(∑[8*n]-3, (-1)^n)]` -/
def P15061895687565313829.Spec : Prop :=
  ∀ n, P15061895687565313829.a n = A269912 n

theorem P15061895687565313829.correct : P15061895687565313829.Spec := by
  intro n
  simp only [A269912]

end A269912

/-! ## A269912.P8220741364493267927

`∑[((2*n+1)²-4)^and(1, n)]`
-/

namespace A269912.P8220741364493267927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n + 1) ^ 2 : ℤ) - 4) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P8220741364493267927

namespace A269912

/-- `∑[((2*n+1)²-4)^and(1, n)]` -/
def P8220741364493267927.Spec : Prop :=
  ∀ n, P8220741364493267927.a n = A269912 n

end A269912

/-! ## A269912.P13715592947064234963

`∑[gcd(4-Δ[n²]², and(1, n+1))]`
-/

namespace A269912.P13715592947064234963
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (4 - ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2) (Nat.land 1 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P13715592947064234963

namespace A269912

/-- `∑[gcd(4-Δ[n²]², and(1, n+1))]` -/
def P13715592947064234963.Spec : Prop :=
  ∀ n, (P13715592947064234963.a n : ℤ) = A269912 n

end A269912

/-! ## A269912.P9588159633186900041

`∑[(n²-1+n)*4*and(1, n)+1]`
-/

namespace A269912.P9588159633186900041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - 1 + (n : ℤ)) * (4 * Nat.land 1 n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P9588159633186900041

namespace A269912

/-- `∑[(n²-1+n)*4*and(1, n)+1]` -/
def P9588159633186900041.Spec : Prop :=
  ∀ n, P9588159633186900041.a n = A269912 n

end A269912

/-! ## A269912.P17720025354650919155

`a(n-1)+((2*n+1)²-4)^and(1, n)` with `a(0)=1`
-/

namespace A269912.P17720025354650919155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (((2 * n + 1) ^ 2 : ℤ) - 4) ^ Nat.land 1 n

end

end A269912.P17720025354650919155

namespace A269912

/-- `a(n-1)+((2*n+1)²-4)^and(1, n)` -/
def P17720025354650919155.Spec : Prop :=
  ∀ n, P17720025354650919155.a n = A269912 n

end A269912

/-! ## A269912.P7857171592300436345

`∑[A269910(n)]`
-/

namespace A269912.P7857171592300436345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P7857171592300436345

namespace A269912

/-- `∑[A269910(n)]` -/
def P7857171592300436345.Spec : Prop :=
  ∀ n, P7857171592300436345.a n = A269912 n

end A269912

/-! ## A269912.P10171869347649543027

`∑[or(1, A269906(n))]`
-/

namespace A269912.P10171869347649543027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A269906 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P10171869347649543027

namespace A269912

/-- `∑[or(1, A269906(n))]` -/
def P10171869347649543027.Spec : Prop :=
  ∀ n, P10171869347649543027.a n = A269912 n

end A269912

/-! ## A269912.P9691036693320932181

`A269908(n)+∑[char[2*n+1]]`
-/

namespace A269912.P9691036693320932181
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269908 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A269912.P9691036693320932181

namespace A269912

/-- `A269908(n)+∑[char[2*n+1]]` -/
def P9691036693320932181.Spec : Prop :=
  ∀ n, P9691036693320932181.a n = A269912 n

end A269912

/-! ## A269912.P11407580622435187682

`∑[(n²-1+n)*and(4, A004767(n))+1]`
-/

namespace A269912.P11407580622435187682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - 1 + (n : ℤ)) * Int.land 4 (A004767 n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P11407580622435187682

namespace A269912

/-- `∑[(n²-1+n)*and(4, A004767(n))+1]` -/
def P11407580622435187682.Spec : Prop :=
  ∀ n, P11407580622435187682.a n = A269912 n

end A269912

/-! ## A269912.P10484152666198828556

`∑[(2*n-1)^and(1, n)*A266072(n+2)]`
-/

namespace A269912.P10484152666198828556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 1) ^ Nat.land 1 n * A266072 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P10484152666198828556

namespace A269912

/-- `∑[(2*n-1)^and(1, n)*A266072(n+2)]` -/
def P10484152666198828556.Spec : Prop :=
  ∀ n, P10484152666198828556.a n = A269912 n

end A269912

/-! ## A269912.P4938110192071745382

`∑[A269906(n)+A000035(n)]`
-/

namespace A269912.P4938110192071745382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269906 n + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P4938110192071745382

namespace A269912

/-- `∑[A269906(n)+A000035(n)]` -/
def P4938110192071745382.Spec : Prop :=
  ∀ n, P4938110192071745382.a n = A269912 n

end A269912

/-! ## A269912.P8321664665131861293

`A272009(n)-A047355(n+1)`
-/

namespace A269912.P8321664665131861293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272009 n - A047355 (n + 1)

end

end A269912.P8321664665131861293

namespace A269912

/-- `A272009(n)-A047355(n+1)` -/
def P8321664665131861293.Spec : Prop :=
  ∀ n, P8321664665131861293.a n = A269912 n

end A269912

/-! ## A269912.P8709994232682765957

`∑[A269906(n)%A269906(n+2)+1]`
-/

namespace A269912.P8709994232682765957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A269906 n) (A269906 (n + 2)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P8709994232682765957

namespace A269912

/-- `∑[A269906(n)%A269906(n+2)+1]` -/
def P8709994232682765957.Spec : Prop :=
  ∀ n, P8709994232682765957.a n = A269912 n

end A269912

/-! ## A269912.P10021367253780306935

`∑[A265056(Δ[A008794(n)])]`
-/

namespace A269912.P10021367253780306935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265056 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P10021367253780306935

namespace A269912

/-- `∑[A265056(Δ[A008794(n)])]` -/
def P10021367253780306935.Spec : Prop :=
  ∀ n, P10021367253780306935.a n = A269912 n

end A269912

/-! ## A269912.P5833058472710344491

`∑[A265056(n*A000035(n))]`
-/

namespace A269912.P5833058472710344491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265056 ((n : ℤ) * A000035 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P5833058472710344491

namespace A269912

/-- `∑[A265056(n*A000035(n))]` -/
def P5833058472710344491.Spec : Prop :=
  ∀ n, P5833058472710344491.a n = A269912 n

end A269912

/-! ## A269912.P2299576603372216311

`∑[A265056(n*A059841(n+1))]`
-/

namespace A269912.P2299576603372216311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265056 ((n : ℤ) * A059841 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269912.P2299576603372216311

namespace A269912

/-- `∑[A265056(n*A059841(n+1))]` -/
def P2299576603372216311.Spec : Prop :=
  ∀ n, P2299576603372216311.a n = A269912 n

end A269912

/-!
# A269913: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 3", based on the 5-celled von Neumann neighborhood.

The programs for A269913, the canonical program `A269913.P1836565538651151771` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269913 has offset 0).

The definition of A269913 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3157 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269913.P402162326519984670

`ogf((4+32x^2-4x^4)/(1+x-2x^2-2x^3+x^4+x^5))`
-/

namespace A269913.P402162326519984670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 0, 32, 0, -4] [1, 1, -2, -2, 1, 1] n

end

end A269913.P402162326519984670

namespace A269913

/-- `ogf((4+32x^2-4x^4)/(1+x-2x^2-2x^3+x^4+x^5))` -/
def P402162326519984670.Spec : Prop :=
  ∀ n, P402162326519984670.a n = A269913 n

end A269913

/-! ## A269913.P17464058078869466844

`4*(1+n+2*(-1)^n*n+(-1)^n*n²)`
-/

namespace A269913.P17464058078869466844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((1 + n : ℤ) + 2 * (-1) ^ n * (n : ℤ) + (-1) ^ n * (n ^ 2 : ℤ))

end

end A269913.P17464058078869466844

namespace A269913

/-- `4*(1+n+2*(-1)^n*n+(-1)^n*n²)` -/
def P17464058078869466844.Spec : Prop :=
  ∀ n, P17464058078869466844.a n = A269913 n

end A269913

/-! ## A269913.P7446306241859537513

`Δ[4*(n²+n)^(n%2)]`
-/

namespace A269913.P7446306241859537513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n ^ 2 + n) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A269913.P7446306241859537513

namespace A269913

/-- `Δ[4*(n²+n)^(n%2)]` -/
def P7446306241859537513.Spec : Prop :=
  ∀ n, P7446306241859537513.a n = A269913 n

end A269913

/-! ## A269913.P2404806039234505677

`Δ[4*(n²+n)^and(1, n)]`
-/

namespace A269913.P2404806039234505677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n ^ 2 + n) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A269913.P2404806039234505677

namespace A269913

/-- `Δ[4*(n²+n)^and(1, n)]` -/
def P2404806039234505677.Spec : Prop :=
  ∀ n, P2404806039234505677.a n = A269913 n

end A269913

/-! ## A269913.P1836565538651151771

`Δ[(n²-1+n)*4*and(1, n)]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269913

/-- `Δ[(n²-1+n)*4*and(1, n)]` -/
def P1836565538651151771.Spec : Prop :=
  ∀ n, P1836565538651151771.a n = A269913 n

theorem P1836565538651151771.correct : P1836565538651151771.Spec := by
  intro n
  simp only [A269913]

end A269913

/-! ## A269913.P8923431817573260968

`Δ[4*gcd(n²+n, (n+1)%2)]`
-/

namespace A269913.P8923431817573260968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.gcd (n ^ 2 + n) ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A269913.P8923431817573260968

namespace A269913

/-- `Δ[4*gcd(n²+n, (n+1)%2)]` -/
def P8923431817573260968.Spec : Prop :=
  ∀ n, P8923431817573260968.a n = A269913 n

end A269913

/-! ## A269913.P4119361845759545649

`Δ[A269910(n)]`
-/

namespace A269913.P4119361845759545649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269913.P4119361845759545649

namespace A269913

/-- `Δ[A269910(n)]` -/
def P4119361845759545649.Spec : Prop :=
  ∀ n, P4119361845759545649.a n = A269913 n

end A269913

/-! ## A269913.P207829351070682055

`Δ[lcm(4, A271060(n))]`
-/

namespace A269913.P207829351070682055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A271060 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A269913.P207829351070682055

namespace A269913

/-- `Δ[lcm(4, A271060(n))]` -/
def P207829351070682055.Spec : Prop :=
  ∀ n, P207829351070682055.a n = A269913 n

end A269913

/-! ## A269913.P17452567946115938272

`Δ[or(1, A269906(n))]`
-/

namespace A269913.P17452567946115938272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A269906 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269913.P17452567946115938272

namespace A269913

/-- `Δ[or(1, A269906(n))]` -/
def P17452567946115938272.Spec : Prop :=
  ∀ n, P17452567946115938272.a n = A269913 n

end A269913

/-! ## A269913.P8817839405070346570

`Δ[A066106(A266303(n))]`
-/

namespace A269913.P8817839405070346570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066106 (A266303 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269913.P8817839405070346570

namespace A269913

/-- `Δ[A066106(A266303(n))]` -/
def P8817839405070346570.Spec : Prop :=
  ∀ n, P8817839405070346570.a n = A269913 n

end A269913

/-! ## A269913.P10286937704376872610

`A269909(n)+A033999(n)`
-/

namespace A269913.P10286937704376872610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269909 n + A033999 n

end

end A269913.P10286937704376872610

namespace A269913

/-- `A269909(n)+A033999(n)` -/
def P10286937704376872610.Spec : Prop :=
  ∀ n, P10286937704376872610.a n = A269913 n

end A269913

/-! ## A269913.P3791569509334217552

`A271064(n)-A174971(n)`
-/

namespace A269913.P3791569509334217552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271064 n - A174971 n

end

end A269913.P3791569509334217552

namespace A269913

/-- `A271064(n)-A174971(n)` -/
def P3791569509334217552.Spec : Prop :=
  ∀ n, P3791569509334217552.a n = A269913 n

end A269913

/-! ## A269913.P11946938405178233082

`xor(A010703(n), A271064(n))`
-/

namespace A269913.P11946938405178233082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010703 n) (A271064 n)

end

end A269913.P11946938405178233082

namespace A269913

/-- `xor(A010703(n), A271064(n))` -/
def P11946938405178233082.Spec : Prop :=
  ∀ n, P11946938405178233082.a n = A269913 n

end A269913

/-! ## A269913.P17206831034203520383

`xor(A176415(n), A269909(n))`
-/

namespace A269913.P17206831034203520383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A176415 n) (A269909 n)

end

end A269913.P17206831034203520383

namespace A269913

/-- `xor(A176415(n), A269909(n))` -/
def P17206831034203520383.Spec : Prop :=
  ∀ n, P17206831034203520383.a n = A269913 n

end A269913

/-! ## A269913.P9257894355848441275

`Δ[A269906(n)+A000034(n)]`
-/

namespace A269913.P9257894355848441275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269906 n + A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269913.P9257894355848441275

namespace A269913

/-- `Δ[A269906(n)+A000034(n)]` -/
def P9257894355848441275.Spec : Prop :=
  ∀ n, P9257894355848441275.a n = A269913 n

end A269913

/-! ## A269913.P7249949270336862692

`Δ[A269906(n)+A000035(n)]`
-/

namespace A269913.P7249949270336862692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269906 n + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269913.P7249949270336862692

namespace A269913

/-- `Δ[A269906(n)+A000035(n)]` -/
def P7249949270336862692.Spec : Prop :=
  ∀ n, P7249949270336862692.a n = A269913 n

end A269913

/-! ## A269913.P6754930164560392094

`A269910(n+1)-A269910(n)`
-/

namespace A269913.P6754930164560392094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269910 (n + 1) - A269910 n

end

end A269913.P6754930164560392094

namespace A269913

/-- `A269910(n+1)-A269910(n)` -/
def P6754930164560392094.Spec : Prop :=
  ∀ n, P6754930164560392094.a n = A269913 n

end A269913

/-! ## A269913.P2269376208787695541

`Δ[A271060(n)-A059855(n+2)]`
-/

namespace A269913.P2269376208787695541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271060 n - A059855 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269913.P2269376208787695541

namespace A269913

/-- `Δ[A271060(n)-A059855(n+2)]` -/
def P2269376208787695541.Spec : Prop :=
  ∀ n, P2269376208787695541.a n = A269913 n

end A269913

/-! ## A269913.P10012873437348542958

`Δ[A265056(Δ[A008794(n)])]`
-/

namespace A269913.P10012873437348542958
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265056 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269913.P10012873437348542958

namespace A269913

/-- `Δ[A265056(Δ[A008794(n)])]` -/
def P10012873437348542958.Spec : Prop :=
  ∀ n, P10012873437348542958.a n = A269913 n

end A269913

/-!
# A269914: Number of ternary strings of length n with maximal run length two containing 112.

The programs for A269914, the canonical program `A269914.P2169495223542030284` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269914 has offset 3).

The definition of A269914 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269914.P2169495223542030284

`ogf((1+2x+2x^2+x^3)/(1-3x-3x^2+5x^3+11x^4+8x^5+2x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269914

/-- `ogf((1+2x+2x^2+x^3)/(1-3x-3x^2+5x^3+11x^4+8x^5+2x^6))` -/
def P2169495223542030284.Spec : Prop :=
  ∀ n, P2169495223542030284.a n = A269914 (n + 3)

theorem P2169495223542030284.correct : P2169495223542030284.Spec := by
  intro n
  simp only [A269914, Nat.add_sub_cancel]

end A269914

/-! ## A269914.P8647342860212474194

`A168044(3*a(n-1))` with `a(0)=1`
-/

namespace A269914.P8647342860212474194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A168044 (3 * a (n - 1)).toNat

end

end A269914.P8647342860212474194

namespace A269914

/-- `A168044(3*a(n-1))` -/
def P8647342860212474194.Spec : Prop :=
  ∀ n, P8647342860212474194.a n = A269914 (n + 3)

end A269914

/-!
# A269915: Number of ternary strings of length n with maximal run length three containing 1112.

The programs for A269915, the canonical program `A269915.P7582467612557341610` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269915 has offset 4).

The definition of A269915 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269915.P7582467612557341610

`ogf((1+2x+3x^2+3x^3+2x^4+x^5)/(1-3x-3x^2+x^3+13x^4+23x^5+25x^6+18x^7+8x^8+2x^9))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269915

/-- `ogf((1+2x+3x^2+3x^3+2x^4+x^5)/(1-3x-3x^2+x^3+13x^4+23x^5+25x^6+18x^7+8x^8+2x^9))` -/
def P7582467612557341610.Spec : Prop :=
  ∀ n, P7582467612557341610.a n = A269915 (n + 4)

theorem P7582467612557341610.correct : P7582467612557341610.Spec := by
  intro n
  simp only [A269915, Nat.add_sub_cancel]

end A269915

/-!
# A269916: Number of ternary strings of length n with maximal run length four containing 11112.

The programs for A269916, the canonical program `A269916.P10048459284168530078` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269916 has offset 5).

The definition of A269916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269916.P10048459284168530078

`ogf((1+2x+3x^2+4x^3+4x^4+3x^5+2x^6+x^7)/(1-3x-3x^2+x^3+9x^4+25x^5+39x^6+45x^7+43x^8+32x^9+18x^10+8x^11+2x^12))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269916

/-- `ogf((1+2x+3x^2+4x^3+4x^4+3x^5+2x^6+x^7)/(1-3x-3x^2+x^3+9x^4+25x^5+39x^6+45x^7+43x^8+32x^9+18x^10+8x^11+2x^12))` -/
def P10048459284168530078.Spec : Prop :=
  ∀ n, P10048459284168530078.a n = A269916 (n + 5)

theorem P10048459284168530078.correct : P10048459284168530078.Spec := by
  intro n
  simp only [A269916, Nat.add_sub_cancel]

end A269916

/-! ## A269916.P13516725720887620471

`A002264(A293579(n+2)-n)`
-/

namespace A269916.P13516725720887620471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A293579 (n + 2) - (n : ℤ)).toNat

end

end A269916.P13516725720887620471

namespace A269916

/-- `A002264(A293579(n+2)-n)` -/
def P13516725720887620471.Spec : Prop :=
  ∀ n, P13516725720887620471.a n = A269916 (n + 5)

end A269916

/-!
# A269917: Number of ternary strings of length n with maximal run length five containing 111112.

The programs for A269917, the canonical program `A269917.P15180158857753362846` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269917 has offset 6).

The definition of A269917 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269917.P15180158857753362846

`ogf((1+2x+3x^2+4x^3+5x^4+5x^5+4x^6+3x^7+2x^8+x^9)/(1-3x-3x^2+x^3+9x^4+21x^5+41x^6+59x^7+69x^8+71x^9+65x^10+50x^11+32x^12+18x^13+8x^14+2x^15))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269917

/-- `ogf((1+2x+3x^2+4x^3+5x^4+5x^5+4x^6+3x^7+2x^8+x^9)/(1-3x-3x^2+x^3+9x^4+21x^5+41x^6+59x^7+69x^8+71x^9+65x^10+50x^11+32x^12+18x^13+8x^14+2x^15))` -/
def P15180158857753362846.Spec : Prop :=
  ∀ n, P15180158857753362846.a n = A269917 (n + 6)

theorem P15180158857753362846.correct : P15180158857753362846.Spec := by
  intro n
  simp only [A269917, Nat.add_sub_cancel]

end A269917

/-! ## A269917.P5511975858660798587

`A081038(n)-A180601(3^n)`
-/

namespace A269917.P5511975858660798587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081038 n - A180601 (3 ^ n)

end

end A269917.P5511975858660798587

namespace A269917

/-- `A081038(n)-A180601(3^n)` -/
def P5511975858660798587.Spec : Prop :=
  ∀ n, P5511975858660798587.a n = A269917 (n + 6)

end A269917

/-! ## A269917.P10487010589718017197

`(2*n+3)*3^(n-1)-A180601(A000244(n))`
-/

namespace A269917.P10487010589718017197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (A180601 (A000244 n).toNat : ℚ)

end

end A269917.P10487010589718017197

namespace A269917

/-- `(2*n+3)*3^(n-1)-A180601(A000244(n))` -/
def P10487010589718017197.Spec : Prop :=
  ∀ n, P10487010589718017197.a n = (A269917 (n + 6) : ℚ)

end A269917

/-!
# A269918: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 822", based on the 5-celled von Neumann neighborhood.

The programs for A269918, there is no canonical definition to state claims against.
-/

/-! ## A269918.P10252244891962962919

`A273370(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A269918.P10252244891962962919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273370 (n - 1) + a (n - 1)

end

end A269918.P10252244891962962919

/-! ## A269918.P15715335866657508266

`1+∑[A273370(n)]-A273370(n)`
-/

namespace A269918.P15715335866657508266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (∑ j ∈ Finset.range (n + 1), f1 j - A273370 n)

end

end A269918.P15715335866657508266

/-! ## A269918.P7589514305546654836

`A005408(n)-(2*n-(∑[A273370(n)]-A273370(n)))`
-/

namespace A269918.P7589514305546654836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - ((2 * n : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j - A273370 n))

end

end A269918.P7589514305546654836

/-! ## A269918.P2503808035619352178

`Δ[A272847(n)]-A273370(n)`
-/

namespace A269918.P2503808035619352178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272847 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A273370 n

end

end A269918.P2503808035619352178

/-! ## A269918.P10630580398278847052

`A272847(n+1)-(A273370(n)+A272847(n))`
-/

namespace A269918.P10630580398278847052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272847 (n + 1) - (A273370 n + A272847 n)

end

end A269918.P10630580398278847052

/-! ## A269918.P16194091286412967892

`A008619(2*(∑[A273370(n)]-A273370(n)))`
-/

namespace A269918.P16194091286412967892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * (∑ j ∈ Finset.range (n + 1), f1 j - A273370 n)).toNat

end

end A269918.P16194091286412967892

/-!
# A269919: Triangle read by rows: T(n,g) is the number of rooted maps with n edges on an orientable surface of genus g.

The programs for A269919, there is no canonical definition to state claims against.
-/

/-! ## A269919.P2202571980293838736

`A238396(record[A116942(n)])`
-/

namespace A269919.P2202571980293838736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238396 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A269919.P2202571980293838736

/-! ## A269919.P7423719901987092990

`filter[A238396(n), A022932(#)]`
-/

namespace A269919.P7423719901987092990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A022932 (f1 j).toNat = 1) n)

end

end A269919.P7423719901987092990

/-! ## A269919.P8951758973941987759

`filter[A238396(n), A145568(#)]`
-/

namespace A269919.P8951758973941987759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145568 (f1 j).toNat = 1) n)

end

end A269919.P8951758973941987759

/-! ## A269919.P1418620397747530201

`filter[A238396(n), A276398(#)]`
-/

namespace A269919.P1418620397747530201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A269919.P1418620397747530201

/-! ## A269919.P3347459371022471090

`filter[A238396(n), A370702(#)]`
-/

namespace A269919.P3347459371022471090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370702 (f1 j).toNat = 1) n)

end

end A269919.P3347459371022471090

/-!
# A269921: Triangle read by rows: T(n,f) is the number of rooted maps with n edges and f faces on an orientable surface of genus 1.

The programs for A269921, there is no canonical definition to state claims against.
-/

/-! ## A269921.P6507205810903179828

`A226641(∑[A005636(n+1)]²)`
-/

namespace A269921.P6507205810903179828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005636 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226641 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A269921.P6507205810903179828

/-!
# A269926: Number of partitions of n into rational parts i/j such that 1 <= i,j <= n and gcd(i,j) = 1.

The programs for A269926, there is no canonical definition to state claims against.
-/

/-! ## A269926.P13116874966880235731

`A066633((10^n+26)/9-n)`
-/

namespace A269926.P13116874966880235731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066633 (SequenceMachineLib.roundAway ((10 ^ n + 26 : ℚ) / 9 - (n : ℚ))).toNat

end

end A269926.P13116874966880235731

/-!
# A269927: Start with A_0 = 0, then extend by setting B_k = complement of A_k and A_{k+1} = A_k C_1 C_2 ... C_m, where m is the length of A_k and C_i = A_k if the i-th element of A_k is 1 and C_i = B_k otherwise; sequence is limit of A_k as k -> infinity.

The programs for A269927, there is no canonical definition to state claims against.
-/

/-! ## A269927.P18130149832775906208

`∑[A181153(A034693(n+1))+n]%2`
-/

namespace A269927.P18130149832775906208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181153 (A034693 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A269927.P18130149832775906208

/-! ## A269927.P2649889839196689817

`(∑[gcd(n, A275444(n))]+1)%2`
-/

namespace A269927.P2649889839196689817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A275444 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) % 2

end

end A269927.P2649889839196689817

/-! ## A269927.P606500871577580383

`A059841(∑[gcd(n, A275444(n))])`
-/

namespace A269927.P606500871577580383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A275444 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269927.P606500871577580383

/-! ## A269927.P373015227643589677

`∑[n%A283525(A178656(n+1))]%2`
-/

namespace A269927.P373015227643589677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A283525 (A178656 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A269927.P373015227643589677

/-! ## A269927.P7814817100037625206

`A021913(lt[A118335(n+2), A352867(3*(n+1))])`
-/

namespace A269927.P7814817100037625206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118335 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352867 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021913 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A269927.P7814817100037625206

/-!
# A269928: Integers n that belong to more Pythagorean triples than preceding integers.

The programs for A269928, there is no canonical definition to state claims against.
-/

/-! ## A269928.P3653869220788273183

`A049417(lt[A188316(n), A344618(n)])`
-/

namespace A269928.P3653869220788273183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188316 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344618 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049417 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A269928.P3653869220788273183

/-!
# A269929: Records for the numbers of Pythagorean triples to which an integer belongs.

The programs for A269929, there is no canonical definition to state claims against.
-/

/-! ## A269929.P4842158437221393860

`A046081(A269928(n+1))`
-/

namespace A269929.P4842158437221393860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046081 (A269928 (n + 1)).toNat

end

end A269929.P4842158437221393860

/-! ## A269929.P8595991042732189260

`record[A328712(n+1)+A063647(n+1)]`
-/

namespace A269929.P8595991042732189260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328712 (n + 1) + A063647 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269929.P8595991042732189260

/-! ## A269929.P13070393408875059038

`record[A046081(n+1)]`
-/

namespace A269929.P13070393408875059038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046081 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269929.P13070393408875059038

/-! ## A269929.P4585223719075785801

`∑{d}[A269928(n+1), A024363(#)]`
-/

namespace A269929.P4585223719075785801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269928 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A024363 d

end

end A269929.P4585223719075785801

/-! ## A269929.P6768498237338001859

`record[A024361(n+1)+A328949(n+1)+A024362(n+1)]`
-/

namespace A269929.P6768498237338001859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024361 (n + 1) + (A328949 (n + 1) + A024362 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269929.P6768498237338001859

/-!
# A269930: Primes whose digits are all prime, sum of digits is prime and sum of reciprocals of digits is also prime.

The programs for A269930, there is no canonical definition to state claims against.
-/

/-! ## A269930.P6542497499046025502

`∩[A020458(n+1), A064779(n+1)]`
-/

namespace A269930.P6542497499046025502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269930.P6542497499046025502

/-! ## A269930.P18105185683163547618

`∩[A032810(n+1), A064779(n+1)]`
-/

namespace A269930.P18105185683163547618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032810 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269930.P18105185683163547618

/-! ## A269930.P11379956164005265653

`∩[A062088(n+1), A064779(n+1)]`
-/

namespace A269930.P11379956164005265653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062088 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269930.P11379956164005265653

/-! ## A269930.P612527300205781196

`∩[A064779(n+1), A110028(n+1)]`
-/

namespace A269930.P612527300205781196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064779 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269930.P612527300205781196

/-!
# A269932: Number of n X 2 0..6 arrays with some element plus some horizontally, diagonally, antidiagonally or vertically adjacent neighbor totalling six exactly once.

The programs for A269932, there is no canonical definition to state claims against.
-/

/-! ## A269932.P9334525396520664273

`A269937(∑[n+1]+2)`
-/

namespace A269932.P9334525396520664273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269937 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A269932.P9334525396520664273

/-! ## A269932.P16517422324841251029

`record[gcd(A071417(n), A269937(n+3))]`
-/

namespace A269932.P16517422324841251029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071417 n) (A269937 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269932.P16517422324841251029

/-! ## A269932.P16524667896116560895

`record[root(A269937(n+3), A269950(n))]`
-/

namespace A269932.P16524667896116560895
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A269937 (n + 3) : ℝ) ^ (1 / (A269950 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269932.P16524667896116560895

/-! ## A269932.P9110091389121896187

`record[A269937(n+3)/A136502(n)]`
-/

namespace A269932.P9110091389121896187
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269937 (n + 3) : ℚ) / (A136502 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269932.P9110091389121896187

/-!
# A269933: Number of nX3 0..6 arrays with some element plus some horizontally, diagonally, antidiagonally or vertically adjacent neighbor totalling six exactly once.

The programs for A269933, there is no canonical definition to state claims against.
-/

/-! ## A269933.P10795047672105691347

`A269937(∑[n+2]+4)`
-/

namespace A269933.P10795047672105691347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269937 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A269933.P10795047672105691347

/-!
# A269934: Number of nX4 0..6 arrays with some element plus some horizontally, diagonally, antidiagonally or vertically adjacent neighbor totalling six exactly once.

The programs for A269934, there is no canonical definition to state claims against.
-/

/-! ## A269934.P318165508030246492

`A269937(A052905(n)+9)`
-/

namespace A269934.P318165508030246492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269937 (A052905 n + 9).toNat

end

end A269934.P318165508030246492

/-!
# A269937: T(n,k)=Number of nXk 0..6 arrays with some element plus some horizontally, diagonally, antidiagonally or vertically adjacent neighbor totalling six exactly once.

The programs for A269937, there is no canonical definition to state claims against.
-/

/-! ## A269937.P15207092833619123971

`A137020(n+1)-(∑[n]+1)`
-/

namespace A269937.P15207092833619123971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137020 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ)

end

end A269937.P15207092833619123971

/-!
# A269938: Row sums of A268434.

The programs for A269938, there is no canonical definition to state claims against.
-/

/-! ## A269938.P150123846602386992

`or(1, A303767(A074706(n)))`
-/

namespace A269938.P150123846602386992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A303767 (A074706 n).toNat)

end

end A269938.P150123846602386992

/-!
# A269939: Triangle read by rows, Ward numbers T(n, k) = Sum_{m=0..k} (-1)^(m + k) * binomial(n + k, n + m) * Stirling2(n + m, m), for n >= 0, 0 <= k <= n.

The programs for A269939, the canonical program `A269939.P7734926126250382418` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269939 has offset 0).

The definition of A269939 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269939.P7734926126250382418

`col(n)*T(n-1,k)+(row(n)+col(n)-1)*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269939

/-- `col(n)*T(n-1,k)+(row(n)+col(n)-1)*T(n-1,k-1)` -/
def P7734926126250382418.Spec : Prop :=
  ∀ n, P7734926126250382418.a n = A269939 n

theorem P7734926126250382418.correct : P7734926126250382418.Spec := by
  intro n
  simp only [A269939]

end A269939

/-! ## A269939.P5696017344349439604

`(row(n)-1)*T(n-1,k-1)+(T(n-1,k-1)+T(n-1,k))*col(n)` with `a(0)=1`
-/

namespace A269939.P5696017344349439604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) * (SequenceMachineLib.triCol n : ℤ)

end

end A269939.P5696017344349439604

namespace A269939

/-- `(row(n)-1)*T(n-1,k-1)+(T(n-1,k-1)+T(n-1,k))*col(n)` -/
def P5696017344349439604.Spec : Prop :=
  ∀ n, P5696017344349439604.a n = A269939 n

end A269939

/-! ## A269939.P17462653771414635205

`A112493(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A269939.P17462653771414635205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A112493 (n - 1) - a (n - 1)

end

end A269939.P17462653771414635205

namespace A269939

/-- `A112493(n-1)-a(n-1)` -/
def P17462653771414635205.Spec : Prop :=
  ∀ n, P17462653771414635205.a n = A269939 n

end A269939

/-! ## A269939.P10203657315075153479

`A268439(n)/A094527(n)`
-/

namespace A269939.P10203657315075153479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268439 n : ℚ) / (A094527 n : ℚ)

end

end A269939.P10203657315075153479

namespace A269939

/-- `A268439(n)/A094527(n)` -/
def P10203657315075153479.Spec : Prop :=
  ∀ n, P10203657315075153479.a n = (A269939 n : ℚ)

end A269939

/-! ## A269939.P17691621418765288132

`A268439(n)/A380113(n)`
-/

namespace A269939.P17691621418765288132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268439 n : ℚ) / (A380113 n : ℚ)

end

end A269939.P17691621418765288132

namespace A269939

/-- `A268439(n)/A380113(n)` -/
def P17691621418765288132.Spec : Prop :=
  ∀ n, P17691621418765288132.a n = (A269939 n : ℚ)

end A269939

/-! ## A269939.P15310549964309971924

`A358623(A245300(n))`
-/

namespace A269939.P15310549964309971924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358623 (A245300 n).toNat

end

end A269939.P15310549964309971924

namespace A269939

/-- `A358623(A245300(n))` -/
def P15310549964309971924.Spec : Prop :=
  ∀ n, P15310549964309971924.a n = A269939 n

end A269939

/-! ## A269939.P15661097463967440707

`A268437(n)/A357013(n)`
-/

namespace A269939.P15661097463967440707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268437 n : ℚ) / (A357013 n : ℚ)

end

end A269939.P15661097463967440707

namespace A269939

/-- `A268437(n)/A357013(n)` -/
def P15661097463967440707.Spec : Prop :=
  ∀ n, P15661097463967440707.a n = (A269939 n : ℚ)

end A269939

/-!
# A269940: Triangle read by rows, T(n, k) = Sum_{m=0..k} (-1)^(m + k)*binomial(n + k, n + m) * |Stirling1(n + m, m)|, for n >= 0, 0 <= k <= n.

The programs for A269940, the canonical program `A269940.P14342650665381367033` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269940 has offset 0).

The definition of A269940 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1276 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269940.P4362112349047924612

`(row(n)+col(n)-1)*(T(n-1,k-1)+T(n-1,k))` with `a(0)=1`
-/

namespace A269940.P4362112349047924612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n : ℤ) + ((SequenceMachineLib.triCol n : ℤ) - 1)) * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n)

end

end A269940.P4362112349047924612

namespace A269940

/-- `(row(n)+col(n)-1)*(T(n-1,k-1)+T(n-1,k))` -/
def P4362112349047924612.Spec : Prop :=
  ∀ n, P4362112349047924612.a n = A269940 n

end A269940

/-! ## A269940.P14342650665381367033

`A112486(n-1)-a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A269940

/-- `A112486(n-1)-a(n-1)` -/
def P14342650665381367033.Spec : Prop :=
  ∀ n, P14342650665381367033.a n = A269940 n

theorem P14342650665381367033.correct : P14342650665381367033.Spec := by
  intro n
  simp only [A269940]

end A269940

/-! ## A269940.P16033909305176024369

`A268440(n)/A094527(n)`
-/

namespace A269940.P16033909305176024369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268440 n : ℚ) / (A094527 n : ℚ)

end

end A269940.P16033909305176024369

namespace A269940

/-- `A268440(n)/A094527(n)` -/
def P16033909305176024369.Spec : Prop :=
  ∀ n, P16033909305176024369.a n = (A269940 n : ℚ)

end A269940

/-! ## A269940.P9439091733907179504

`A268440(n)/A380113(n)`
-/

namespace A269940.P9439091733907179504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268440 n : ℚ) / (A380113 n : ℚ)

end

end A269940.P9439091733907179504

namespace A269940

/-- `A268440(n)/A380113(n)` -/
def P9439091733907179504.Spec : Prop :=
  ∀ n, P9439091733907179504.a n = (A269940 n : ℚ)

end A269940

/-! ## A269940.P14753639184133078039

`A358622(A245300(n))`
-/

namespace A269940.P14753639184133078039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358622 (A245300 n).toNat

end

end A269940.P14753639184133078039

namespace A269940

/-- `A358622(A245300(n))` -/
def P14753639184133078039.Spec : Prop :=
  ∀ n, P14753639184133078039.a n = A269940 n

end A269940

/-! ## A269940.P14436717339304707187

`A106828(A056537(n+1)-1)`
-/

namespace A269940.P14436717339304707187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106828 (A056537 (n + 1) - 1).toNat

end

end A269940.P14436717339304707187

namespace A269940

/-- `A106828(A056537(n+1)-1)` -/
def P14436717339304707187.Spec : Prop :=
  ∀ n, P14436717339304707187.a n = A269940 n

end A269940

/-! ## A269940.P4770205108409526614

`A268438(n)/A357013(n)`
-/

namespace A269940.P4770205108409526614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268438 n : ℚ) / (A357013 n : ℚ)

end

end A269940.P4770205108409526614

namespace A269940

/-- `A268438(n)/A357013(n)` -/
def P4770205108409526614.Spec : Prop :=
  ∀ n, P4770205108409526614.a n = (A269940 n : ℚ)

end A269940

/-!
# A269941: Triangle read by rows, the coefficients of the partial P-polynomials.

The programs for A269941, there is no canonical definition to state claims against.
-/

/-! ## A269941.P18098422594323397302

`Δ[A287418(Δ[A236330(3*n+2)]+1)]`
-/

namespace A269941.P18098422594323397302
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236330 (3 * n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287418 (f2 (n + 1) - f2 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269941.P18098422594323397302

/-! ## A269941.P3885839376807043975

`A064179(3+A056654(n+1))*T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=0`
-/

namespace A269941.P3885839376807043975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A064179 (3 + A056654 (n + 1)).toNat * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A269941.P3885839376807043975

/-! ## A269941.P8396083827700272921

`A162514(n)-A103997(A156953(n))`
-/

namespace A269941.P8396083827700272921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162514 n - A103997 (A156953 n).toNat

end

end A269941.P8396083827700272921

/-!
# A269942: Triangle read by rows, the coefficients of the inverse partial P-polynomials.

The programs for A269942, there is no canonical definition to state claims against.
-/

/-! ## A269942.P2107737887461571306

`A016385(A167614(n+1)-A353437(n+1))`
-/

namespace A269942.P2107737887461571306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016385 (A167614 (n + 1) - A353437 (n + 1)).toNat

end

end A269942.P2107737887461571306

/-!
# A269943: Triangle read by rows, T(n,k) = ((-1)^k*(2*n)!/4^k)*P[n,k](1/((2*n-1)*(2*n))) where P is the inverse P-transform, for n>=0 and 0<=k<=n.

The programs for A269943, there is no canonical definition to state claims against.
-/

/-! ## A269943.P13650202451170967500

`A055642(A001040(n))*A094665(n)`
-/

namespace A269943.P13650202451170967500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A001040 n).toNat * A094665 n

end

end A269943.P13650202451170967500

/-! ## A269943.P4976671959911609334

`A055642(A112842(n))*A094665(n)`
-/

namespace A269943.P4976671959911609334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A112842 n).toNat * A094665 n

end

end A269943.P4976671959911609334

/-! ## A269943.P12231286770469573322

`A088874(n)*A249739(A000110(n))`
-/

namespace A269943.P12231286770469573322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088874 n * A249739 (A000110 n).toNat

end

end A269943.P12231286770469573322

/-! ## A269943.P10492894043800461542

`A208133(A121452(n))*A304336(n)`
-/

namespace A269943.P10492894043800461542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208133 (A121452 n).toNat * A304336 n

end

end A269943.P10492894043800461542

/-! ## A269943.P287737371331972596

`A088874(n)*A351014(A274174(n))`
-/

namespace A269943.P287737371331972596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088874 n * A351014 (A274174 n).toNat

end

end A269943.P287737371331972596

/-!
# A269944: Triangle read by rows, Stirling cycle numbers of order 2, T(n, n) = 1, T(n, k) = 0 if k < 0 or k > n, otherwise T(n, k) = T(n-1, k-1) + (n-1)^2*T(n-1, k), for 0 <= k <= n.

The programs for A269944, the canonical program `A269944.P1468703419082892094` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269944 has offset 0).

The definition of A269944 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `T(n-1,k-1)+(row(n)-1)²*T(n-1,k)` (program `A269944.P1468703419082892094`, by `A269944.P1468703419082892094.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269944.P1468703419082892094

`T(n-1,k-1)+(row(n)-1)²*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269944

/-- `T(n-1,k-1)+(row(n)-1)²*T(n-1,k)` -/
def P1468703419082892094.Spec : Prop :=
  ∀ n, P1468703419082892094.a n = A269944 n

theorem P1468703419082892094.correct : P1468703419082892094.Spec := by
  intro n
  simp only [A269944]

end A269944

/-! ## A269944.P3799136532729628072

`(1-row(n))²*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A269944.P3799136532729628072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - (SequenceMachineLib.triRow n : ℤ)) ^ 2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A269944.P3799136532729628072

namespace A269944

/-- `(1-row(n))²*T(n-1,k)+T(n-1,k-1)` -/
def P3799136532729628072.Spec : Prop :=
  ∀ n, P3799136532729628072.a n = A269944 n

end A269944

/-! ## A269944.P7906734565941823387

`∑[char[∑[n+2]]]²*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A269944.P7906734565941823387
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A269944.P7906734565941823387

namespace A269944

/-- `∑[char[∑[n+2]]]²*T(n-1,k)+T(n-1,k-1)` -/
def P7906734565941823387.Spec : Prop :=
  ∀ n, (P7906734565941823387.a n : ℤ) = A269944 n

end A269944

/-! ## A269944.P5596965659265360457

`T(n-1,k-1)+(1-row(n))*(1-row(n))*T(n-1,k)` with `a(0)=1`
-/

namespace A269944.P5596965659265360457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (1 - (SequenceMachineLib.triRow n : ℤ)) * (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp a n

end

end A269944.P5596965659265360457

namespace A269944

/-- `T(n-1,k-1)+(1-row(n))*(1-row(n))*T(n-1,k)` -/
def P5596965659265360457.Spec : Prop :=
  ∀ n, P5596965659265360457.a n = A269944 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5596965659265360457.correct : P5596965659265360457.Spec := by
  intro n
  simp only [A269944, Nat.add_sub_cancel, A269944.P5596965659265360457.a, A269944.P1468703419082892094.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A269944

/-! ## A269944.P4179760074682782257

`T(n-1,k-1)-(1-row(n))*(row(n)-1)*T(n-1,k)` with `a(0)=1`
-/

namespace A269944.P4179760074682782257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (1 - (SequenceMachineLib.triRow n : ℤ)) * ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUp a n

end

end A269944.P4179760074682782257

namespace A269944

/-- `T(n-1,k-1)-(1-row(n))*(row(n)-1)*T(n-1,k)` -/
def P4179760074682782257.Spec : Prop :=
  ∀ n, P4179760074682782257.a n = A269944 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4179760074682782257.correct : P4179760074682782257.Spec := by
  intro n
  simp only [A269944, Nat.add_sub_cancel, A269944.P4179760074682782257.a, A269944.P1468703419082892094.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A269944

/-! ## A269944.P4913684804599551333

`A008955(A056943(n))-A073424(n)`
-/

namespace A269944.P4913684804599551333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008955 (A056943 n).toNat - A073424 n

end

end A269944.P4913684804599551333

namespace A269944

/-- `A008955(A056943(n))-A073424(n)` -/
def P4913684804599551333.Spec : Prop :=
  ∀ n, P4913684804599551333.a n = A269944 n

end A269944

/-!
# A269945: Triangle read by rows. Stirling set numbers of order 2, T(n, n) = 1, T(n, k) = 0 if k < 0 or k > n, otherwise T(n, k) = T(n-1, k-1) + k^2*T(n-1, k), for 0 <= k <= n.

The programs for A269945, the canonical program `A269945.P2593264393682824782` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269945 has offset 0).

The definition of A269945 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `T(n-1,k-1)+col(n)²*T(n-1,k)` (program `A269945.P2593264393682824782`, by `A269945.P2593264393682824782.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269945.P2593264393682824782

`T(n-1,k-1)+col(n)²*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269945

/-- `T(n-1,k-1)+col(n)²*T(n-1,k)` -/
def P2593264393682824782.Spec : Prop :=
  ∀ n, (P2593264393682824782.a n : ℤ) = A269945 n

theorem P2593264393682824782.correct : P2593264393682824782.Spec := by
  intro n
  simp only [A269945]

end A269945

/-! ## A269945.P10826891651210121361

`col(n)^2*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A269945.P10826891651210121361
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triCol n ^ 2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A269945.P10826891651210121361

namespace A269945

/-- `col(n)^2*T(n-1,k)+T(n-1,k-1)` -/
def P10826891651210121361.Spec : Prop :=
  ∀ n, (P10826891651210121361.a n : ℤ) = A269945 n

end A269945

/-! ## A269945.P14272529959635520639

`col(n)*col(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A269945.P14272529959635520639
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triCol n * SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A269945.P14272529959635520639

namespace A269945

/-- `col(n)*col(n)*T(n-1,k)+T(n-1,k-1)` -/
def P14272529959635520639.Spec : Prop :=
  ∀ n, (P14272529959635520639.a n : ℤ) = A269945 n

end A269945

/-! ## A269945.P1032809536285517199

`T(n-1,k-1)-((1-col(n))*T(n-1,k)-T(n-1,k))*col(n)` with `a(0)=1`
-/

namespace A269945.P1032809536285517199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - ((1 - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUp a n - SequenceMachineLib.triUp a n) * (SequenceMachineLib.triCol n : ℤ)

end

end A269945.P1032809536285517199

namespace A269945

/-- `T(n-1,k-1)-((1-col(n))*T(n-1,k)-T(n-1,k))*col(n)` -/
def P1032809536285517199.Spec : Prop :=
  ∀ n, P1032809536285517199.a n = A269945 n

end A269945

/-! ## A269945.P11231979980244520034

`A002262(n)²*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A269945.P11231979980244520034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002262 n ^ 2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A269945.P11231979980244520034

namespace A269945

/-- `A002262(n)²*T(n-1,k)+T(n-1,k-1)` -/
def P11231979980244520034.Spec : Prop :=
  ∀ n, P11231979980244520034.a n = A269945 n

end A269945

/-! ## A269945.P6890427952067455609

`A000290(col(n))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A269945.P6890427952067455609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000290 (SequenceMachineLib.triCol n) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A269945.P6890427952067455609

namespace A269945

/-- `A000290(col(n))*T(n-1,k)+T(n-1,k-1)` -/
def P6890427952067455609.Spec : Prop :=
  ∀ n, P6890427952067455609.a n = A269945 n

end A269945

/-! ## A269945.P18363707640771424783

`A304336(n)/A088218(A002262(n))`
-/

namespace A269945.P18363707640771424783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A304336 n : ℚ) / (A088218 (A002262 n).toNat : ℚ)

end

end A269945.P18363707640771424783

namespace A269945

/-- `A304336(n)/A088218(A002262(n))` -/
def P18363707640771424783.Spec : Prop :=
  ∀ n, P18363707640771424783.a n = (A269945 n : ℚ)

end A269945

/-! ## A269945.P12357153850958665506

`A304336(n)/A088218(A144328(n+1))`
-/

namespace A269945.P12357153850958665506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A304336 n : ℚ) / (A088218 (A144328 (n + 1)).toNat : ℚ)

end

end A269945.P12357153850958665506

namespace A269945

/-- `A304336(n)/A088218(A144328(n+1))` -/
def P12357153850958665506.Spec : Prop :=
  ∀ n, P12357153850958665506.a n = (A269945 n : ℚ)

end A269945

/-! ## A269945.P8549154989181835149

`A387597(n)/A392337(n)*A394692(n)`
-/

namespace A269945.P8549154989181835149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A387597 n : ℚ) / (A392337 n : ℚ) * (A394692 n : ℚ)

end

end A269945.P8549154989181835149

namespace A269945

/-- `A387597(n)/A392337(n)*A394692(n)` -/
def P8549154989181835149.Spec : Prop :=
  ∀ n, P8549154989181835149.a n = (A269945 n : ℚ)

end A269945

/-! ## A269945.P16176602844422833066

`A394823(n)/A130270(n+1)`
-/

namespace A269945.P16176602844422833066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A394823 n : ℚ) / (A130270 (n + 1) : ℚ)

end

end A269945.P16176602844422833066

namespace A269945

/-- `A394823(n)/A130270(n+1)` -/
def P16176602844422833066.Spec : Prop :=
  ∀ n, P16176602844422833066.a n = (A269945 n : ℚ)

end A269945

/-!
# A269946: Triangle read by rows, Lah numbers of order 3, T(n,n) = 1, T(n,k) = 0 if k<0 or k>n, otherwise T(n,k) = T(n-1,k-1)+((n-1)^3+k^3)*T(n-1, k), for n>=0 and 0<=k<=n.

The programs for A269946, the canonical program `A269946.P2578134015701308639` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269946 has offset 0).

The definition of A269946 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `T(n-1,k-1)+((row(n)-1)^3+col(n)^3)*T(n-1,k)` (program `A269946.P2578134015701308639`, by `A269946.P2578134015701308639.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269946.P2578134015701308639

`T(n-1,k-1)+((row(n)-1)^3+col(n)^3)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269946

/-- `T(n-1,k-1)+((row(n)-1)^3+col(n)^3)*T(n-1,k)` -/
def P2578134015701308639.Spec : Prop :=
  ∀ n, P2578134015701308639.a n = A269946 n

theorem P2578134015701308639.correct : P2578134015701308639.Spec := by
  intro n
  simp only [A269946]

end A269946

/-!
# A269947: Triangle read by rows, Stirling cycle numbers of order 3, T(n,n) = 1, T(n,k) = 0 if k<0 or k>n, otherwise T(n,k) = T(n-1,k-1)+(n-1)^3*T(n-1,k), for n>=0 and 0<=k<=n.

The programs for A269947, the canonical program `A269947.P11608401821031612755` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269947 has offset 0).

The definition of A269947 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `T(n-1,k-1)+(row(n)-1)^3*T(n-1,k)` (program `A269947.P11608401821031612755`, by `A269947.P11608401821031612755.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269947.P11608401821031612755

`T(n-1,k-1)+(row(n)-1)^3*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269947

/-- `T(n-1,k-1)+(row(n)-1)^3*T(n-1,k)` -/
def P11608401821031612755.Spec : Prop :=
  ∀ n, P11608401821031612755.a n = A269947 n

theorem P11608401821031612755.correct : P11608401821031612755.Spec := by
  intro n
  simp only [A269947]

end A269947

/-! ## A269947.P8588520793126363050

`A264430(n)^Δ[A138851(n+6)]`
-/

namespace A269947.P8588520793126363050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138851 (n + 6)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264430 n : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A269947.P8588520793126363050

namespace A269947

/-- `A264430(n)^Δ[A138851(n+6)]` -/
def P8588520793126363050.Spec : Prop :=
  ∀ n, P8588520793126363050.a n = (A269947 n : ℚ)

end A269947

/-! ## A269947.P1973732282927765871

`A132393(n)^A010693(A001094(n))`
-/

namespace A269947.P1973732282927765871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132393 n : ℚ) ^ (A010693 (A001094 n).toNat : ℤ)

end

end A269947.P1973732282927765871

namespace A269947

/-- `A132393(n)^A010693(A001094(n))` -/
def P1973732282927765871.Spec : Prop :=
  ∀ n, P1973732282927765871.a n = (A269947 n : ℚ)

end A269947

/-! ## A269947.P443999632864162989

`A132393(n)^A000032(A105023(n))`
-/

namespace A269947.P443999632864162989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132393 n : ℚ) ^ (A000032 (A105023 n).toNat : ℤ)

end

end A269947.P443999632864162989

namespace A269947

/-- `A132393(n)^A000032(A105023(n))` -/
def P443999632864162989.Spec : Prop :=
  ∀ n, P443999632864162989.a n = (A269947 n : ℚ)

end A269947

/-! ## A269947.P14312776462324053302

`A132393(n)^A020639(A092566(n))`
-/

namespace A269947.P14312776462324053302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132393 n : ℚ) ^ (A020639 (A092566 n).toNat : ℤ)

end

end A269947.P14312776462324053302

namespace A269947

/-- `A132393(n)^A020639(A092566(n))` -/
def P14312776462324053302.Spec : Prop :=
  ∀ n, P14312776462324053302.a n = (A269947 n : ℚ)

end A269947

/-!
# A269948: Triangle read by rows, Stirling set numbers of order 3, T(n,n) = 1, T(n,k) = 0 if k<0 or k>n, otherwise T(n,k) = T(n-1,k-1)+k^3*T(n-1, k), for n>=0 and 0<=k<=n.

The programs for A269948, the canonical program `A269948.P4631686227871307741` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269948 has offset 0).

The definition of A269948 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `T(n-1,k-1)+col(n)^3*T(n-1,k)` (program `A269948.P4631686227871307741`, by `A269948.P4631686227871307741.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269948.P4631686227871307741

`T(n-1,k-1)+col(n)^3*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269948

/-- `T(n-1,k-1)+col(n)^3*T(n-1,k)` -/
def P4631686227871307741.Spec : Prop :=
  ∀ n, (P4631686227871307741.a n : ℤ) = A269948 n

theorem P4631686227871307741.correct : P4631686227871307741.Spec := by
  intro n
  simp only [A269948]

end A269948

/-! ## A269948.P10821496726398449694

`T(n-1,k-1)+col(n)²*col(n)*T(n-1,k)` with `a(0)=1`
-/

namespace A269948.P10821496726398449694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triCol n ^ 2 * SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n

end

end A269948.P10821496726398449694

namespace A269948

/-- `T(n-1,k-1)+col(n)²*col(n)*T(n-1,k)` -/
def P10821496726398449694.Spec : Prop :=
  ∀ n, (P10821496726398449694.a n : ℤ) = A269948 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10821496726398449694.correct : P10821496726398449694.Spec := by
  intro n
  simp only [A269948, Nat.add_sub_cancel, A269948.P10821496726398449694.a, A269948.P4631686227871307741.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A269948

/-! ## A269948.P14710347671689571811

`T(n-1,k-1)+col(n)*col(n)*col(n)*T(n-1,k)` with `a(0)=1`
-/

namespace A269948.P14710347671689571811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triCol n * SequenceMachineLib.triCol n * SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n

end

end A269948.P14710347671689571811

namespace A269948

/-- `T(n-1,k-1)+col(n)*col(n)*col(n)*T(n-1,k)` -/
def P14710347671689571811.Spec : Prop :=
  ∀ n, (P14710347671689571811.a n : ℤ) = A269948 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14710347671689571811.correct : P14710347671689571811.Spec := by
  intro n
  simp only [A269948, Nat.add_sub_cancel, A269948.P14710347671689571811.a, A269948.P4631686227871307741.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A269948

/-! ## A269948.P9622476375183580100

`A002262(n)^3*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A269948.P9622476375183580100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002262 n ^ 3 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A269948.P9622476375183580100

namespace A269948

/-- `A002262(n)^3*T(n-1,k)+T(n-1,k-1)` -/
def P9622476375183580100.Spec : Prop :=
  ∀ n, P9622476375183580100.a n = A269948 n

end A269948

/-!
# A269949: Triangle read by rows, T(n,k) = denominator(binomial(-1/2, n-k))*binomial(n-1/2, k-1/2), for n>=0 and 0<=k<=n.

The programs for A269949, there is no canonical definition to state claims against.
-/

/-! ## A269949.P16515985024630842481

`lcm(8, A046521(n))/8`
-/

namespace A269949.P16515985024630842481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 8 (A046521 n) : ℚ) / 8

end

end A269949.P16515985024630842481

/-! ## A269949.P3838956509333007038

`gcd(A046521(n), A049606(n))`
-/

namespace A269949.P3838956509333007038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A046521 n) (A049606 n)

end

end A269949.P3838956509333007038

/-! ## A269949.P13592833969511800764

`gcd(2*A046521(n), A112292(n))`
-/

namespace A269949.P13592833969511800764
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A046521 n) (A112292 n)

end

end A269949.P13592833969511800764

/-! ## A269949.P14089082503797752119

`A046521(n)/A001316(A025581(n))`
-/

namespace A269949.P14089082503797752119
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046521 n : ℚ) / (A001316 (A025581 n).toNat : ℚ)

end

end A269949.P14089082503797752119

/-! ## A269949.P8932666396408527546

`A046521(n)/A060632(A099375(n))`
-/

namespace A269949.P8932666396408527546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046521 n : ℚ) / (A060632 (A099375 n).toNat : ℚ)

end

end A269949.P8932666396408527546

/-! ## A269949.P16923822539329418267

`gcd(A000027(A046521(n)), A112292(n))`
-/

namespace A269949.P16923822539329418267
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (A046521 n).toNat) (A112292 n)

end

end A269949.P16923822539329418267

/-!
# A269950: Triangle read by rows, T(n,k) = denominator(binomial(1/2,n-k))*binomial(n+1/2, k+1/2), for n>=0 and 0<=k<=n.

The programs for A269950, there is no canonical definition to state claims against.
-/

/-! ## A269950.P11257710274513210425

`A269949(comp[∑[n]])`
-/

namespace A269950.P11257710274513210425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269949 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A269950.P11257710274513210425

/-!
# A269951: Triangle read by rows, T(n,k) = Sum_{j=0..n} (-1)^(n-j)*C(-j,-n)*S1(j,k), S1 the Stirling cycle numbers A132393, for n>=0 and 0<=k<=n.

The programs for A269951, there is no canonical definition to state claims against.
-/

/-! ## A269951.P3330196027486119418

`A113221(A184962(n)+A004247(n))`
-/

namespace A269951.P3330196027486119418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113221 (A184962 n + A004247 n).toNat

end

end A269951.P3330196027486119418

/-! ## A269951.P549468754866264517

`A331362(A093729(n)*A156188(n))`
-/

namespace A269951.P549468754866264517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331362 (A093729 n * A156188 n).toNat

end

end A269951.P549468754866264517

/-! ## A269951.P140697750042460464

`A167151(C(A271703(n), A271954(n+2)))`
-/

namespace A269951.P140697750042460464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167151 (Nat.choose (A271703 n).toNat (A271954 (n + 2)).toNat)

end

end A269951.P140697750042460464

/-! ## A269951.P2190680866528558222

`A280079(A078122(n))+A258829(n)`
-/

namespace A269951.P2190680866528558222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280079 (A078122 n).toNat + A258829 n

end

end A269951.P2190680866528558222

/-!
# A269952: Triangle read by rows, T(n,k) = Sum_{j=0..n} (-1)^(n-j)*C(-j,-n)*S2(j,k), S2 the Stirling set numbers A048993, for n>=0 and 0<=k<=n.

The programs for A269952, the canonical program `A269952.P6640385536568863179` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269952 has offset 0).

The definition of A269952 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4028 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269952.P6640385536568863179

`col(1+n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269952

/-- `col(1+n)*T(n-1,k)+T(n-1,k-1)` -/
def P6640385536568863179.Spec : Prop :=
  ∀ n, (P6640385536568863179.a n : ℤ) = A269952 n

theorem P6640385536568863179.correct : P6640385536568863179.Spec := by
  intro n
  simp only [A269952]

end A269952

/-! ## A269952.P8635309127368646268

`A002260(1+n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=0`
-/

namespace A269952.P8635309127368646268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A002260 (1 + n) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A269952.P8635309127368646268

namespace A269952

/-- `A002260(1+n)*T(n-1,k)+T(n-1,k-1)` -/
def P8635309127368646268.Spec : Prop :=
  ∀ n, P8635309127368646268.a n = A269952 n

end A269952

/-! ## A269952.P17338068203162350412

`A008277(n+1)-A048993(1+n)`
-/

namespace A269952.P17338068203162350412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) - A048993 (1 + n)

end

end A269952.P17338068203162350412

namespace A269952

/-- `A008277(n+1)-A048993(1+n)` -/
def P17338068203162350412.Spec : Prop :=
  ∀ n, P17338068203162350412.a n = A269952 n

end A269952

/-! ## A269952.P888795724923293289

`A048993(comp[∑[n]])-A048993(n+1)`
-/

namespace A269952.P888795724923293289
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - A048993 (n + 1)

end

end A269952.P888795724923293289

namespace A269952

/-- `A048993(comp[∑[n]])-A048993(n+1)` -/
def P888795724923293289.Spec : Prop :=
  ∀ n, P888795724923293289.a n = A269952 n

end A269952

/-! ## A269952.P2356798030484029174

`A048993(comp[C(n, 2)])+(2*n)%2-A048993(n+1)`
-/

namespace A269952.P2356798030484029174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + ((2 * n % 2 : ℕ) : ℤ) - A048993 (n + 1)

end

end A269952.P2356798030484029174

namespace A269952

/-- `A048993(comp[C(n, 2)])+(2*n)%2-A048993(n+1)` -/
def P2356798030484029174.Spec : Prop :=
  ∀ n, P2356798030484029174.a n = A269952 n

end A269952

/-! ## A269952.P3088459539157971876

`A008277(n+1)-A106800(A061579(n+1))`
-/

namespace A269952.P3088459539157971876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) - A106800 (A061579 (n + 1)).toNat

end

end A269952.P3088459539157971876

namespace A269952

/-- `A008277(n+1)-A106800(A061579(n+1))` -/
def P3088459539157971876.Spec : Prop :=
  ∀ n, P3088459539157971876.a n = A269952 n

end A269952

/-! ## A269952.P9490686750690159453

`A048993(n)+A002262(n)*A048993(n+1)`
-/

namespace A269952.P9490686750690159453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 n + A002262 n * A048993 (n + 1)

end

end A269952.P9490686750690159453

namespace A269952

/-- `A048993(n)+A002262(n)*A048993(n+1)` -/
def P9490686750690159453.Spec : Prop :=
  ∀ n, P9490686750690159453.a n = A269952 n

end A269952

/-! ## A269952.P16567717042569729918

`A285012(comp[A061885(n)])-A048993(n+1)`
-/

namespace A269952.P16567717042569729918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061885 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285012 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) - A048993 (n + 1)

end

end A269952.P16567717042569729918

namespace A269952

/-- `A285012(comp[A061885(n)])-A048993(n+1)` -/
def P16567717042569729918.Spec : Prop :=
  ∀ n, P16567717042569729918.a n = A269952 n

end A269952

/-! ## A269952.P10740968730124395377

`A008278(A038722(n+1))-A048993(n+1)`
-/

namespace A269952.P10740968730124395377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008278 (A038722 (n + 1)).toNat - A048993 (n + 1)

end

end A269952.P10740968730124395377

namespace A269952

/-- `A008278(A038722(n+1))-A048993(n+1)` -/
def P10740968730124395377.Spec : Prop :=
  ∀ n, P10740968730124395377.a n = A269952 n

end A269952

/-! ## A269952.P2335672099366749400

`A008278(A061579(n)+1)-A048993(n+1)`
-/

namespace A269952.P2335672099366749400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008278 (A061579 n + 1).toNat - A048993 (n + 1)

end

end A269952.P2335672099366749400

namespace A269952

/-- `A008278(A061579(n)+1)-A048993(n+1)` -/
def P2335672099366749400.Spec : Prop :=
  ∀ n, P2335672099366749400.a n = A269952 n

end A269952

/-! ## A269952.P7427544940212799261

`A363849(n)/A007318(n)-A048993(n+1)`
-/

namespace A269952.P7427544940212799261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A363849 n : ℚ) / (A007318 n : ℚ) - (A048993 (n + 1) : ℚ)

end

end A269952.P7427544940212799261

namespace A269952

/-- `A363849(n)/A007318(n)-A048993(n+1)` -/
def P7427544940212799261.Spec : Prop :=
  ∀ n, P7427544940212799261.a n = (A269952 n : ℚ)

end A269952

/-! ## A269952.P8816647688864115581

`A136011(A056537(n+1))-A048993(n+1)`
-/

namespace A269952.P8816647688864115581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136011 (A056537 (n + 1)).toNat - A048993 (n + 1)

end

end A269952.P8816647688864115581

namespace A269952

/-- `A136011(A056537(n+1))-A048993(n+1)` -/
def P8816647688864115581.Spec : Prop :=
  ∀ n, P8816647688864115581.a n = A269952 n

end A269952

/-!
# A269953: Triangle read by rows: T(n, k) = Sum_{j=0..n} binomial(-j-1, -n-1)*S1(j, k) where S1 are the Stirling cycle numbers A132393.

The programs for A269953, the canonical program `A269953.P14650691933871205917` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269953 has offset 0).

The definition of A269953 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2558 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269953.P14650691933871205917

`T(n-1,k-1)-(T(n-1,k)+(T(n-2,k)+T(n-1,k))*(1-row(n)))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269953

/-- `T(n-1,k-1)-(T(n-1,k)+(T(n-2,k)+T(n-1,k))*(1-row(n)))` -/
def P14650691933871205917.Spec : Prop :=
  ∀ n, P14650691933871205917.a n = A269953 n

theorem P14650691933871205917.correct : P14650691933871205917.Spec := by
  intro n
  simp only [A269953]

end A269953

/-! ## A269953.P11620295903416381578

`A269954(n)-T(n-1,k)` with `a(0)=1`
-/

namespace A269953.P11620295903416381578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A269954 n - SequenceMachineLib.triUp a n

end

end A269953.P11620295903416381578

namespace A269953

/-- `A269954(n)-T(n-1,k)` -/
def P11620295903416381578.Spec : Prop :=
  ∀ n, P11620295903416381578.a n = A269953 n

end A269953

/-! ## A269953.P14696725081433232442

`A097610(n)-A014707(A270339(2*(n+2)))`
-/

namespace A269953.P14696725081433232442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097610 n - A014707 (A270339 (2 * (n + 2))).toNat

end

end A269953.P14696725081433232442

namespace A269953

/-- `A097610(n)-A014707(A270339(2*(n+2)))` -/
def P14696725081433232442.Spec : Prop :=
  ∀ n, P14696725081433232442.a n = A269953 n

end A269953

/-! ## A269953.P14090057652429198755

`(and(2, comp[∑[n]]+n)-1)*A122908(A264698(n+1))`
-/

namespace A269953.P14090057652429198755
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1) * A122908 (A264698 (n + 1)).toNat

end

end A269953.P14090057652429198755

namespace A269953

/-- `(and(2, comp[∑[n]]+n)-1)*A122908(A264698(n+1))` -/
def P14090057652429198755.Spec : Prop :=
  ∀ n, P14090057652429198755.a n = A269953 n

end A269953

/-! ## A269953.P8947636556464570707

`A270417(A102705(2*n+1))+and(2, comp[∑[n]]+n)-1`
-/

namespace A269953.P8947636556464570707
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (A102705 (2 * n + 1)).toNat + ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1)

end

end A269953.P8947636556464570707

namespace A269953

/-- `A270417(A102705(2*n+1))+and(2, comp[∑[n]]+n)-1` -/
def P8947636556464570707.Spec : Prop :=
  ∀ n, P8947636556464570707.a n = A269953 n

end A269953

/-!
# A269954: Triangle read by rows, T(n,k) = Sum_{j=0..n} C(-j,-n)*S1(j,k), S1 the Stirling cycle numbers A132393, for n>=0 and 0<=k<=n.

The programs for A269954, there is no canonical definition to state claims against.
-/

/-! ## A269954.P2928610881188445683

`A228110(A059034(n))`
-/

namespace A269954.P2928610881188445683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228110 (A059034 n).toNat

end

end A269954.P2928610881188445683

/-! ## A269954.P1162746026622740869

`∑{e}[A214699(A214753(n)), #]`
-/

namespace A269954.P1162746026622740869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214699 (A214753 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A269954.P1162746026622740869

/-! ## A269954.P10501928012453374172

`A316441(4^A267617(n+1))`
-/

namespace A269954.P10501928012453374172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316441 (SequenceMachineLib.roundAway ((4 : ℚ) ^ (A267617 (n + 1) : ℤ))).toNat

end

end A269954.P10501928012453374172

/-! ## A269954.P3856795631071010343

`A122202(A084938(n)*(A122202(n)+1))`
-/

namespace A269954.P3856795631071010343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122202 (A084938 n * (A122202 n + 1)).toNat

end

end A269954.P3856795631071010343

/-! ## A269954.P12332207934014904465

`A122203((A122203(n)+1)*A084938(n))`
-/

namespace A269954.P12332207934014904465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122203 ((A122203 n + 1) * A084938 n).toNat

end

end A269954.P12332207934014904465

/-!
# A269955: Triangle read by rows, T(n, k) = S(k, n) with S(n, n) = 1, S(0, n) = 0 and otherwise S(k,n) = Sum_{i=1..n-k+1} k^i*S(k-1, n-i), for n>=0 and 0<=k<=n.

The programs for A269955, there is no canonical definition to state claims against.
-/

/-! ## A269955.P16902750981819494481

`A102705(A285824(n))+A037957(A151511(n))`
-/

namespace A269955.P16902750981819494481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102705 (A285824 n).toNat + A037957 (A151511 n).toNat

end

end A269955.P16902750981819494481

/-! ## A269955.P16706661620021431181

`A053186(A048993(n)*A095121(A048993(n)))`
-/

namespace A269955.P16706661620021431181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A048993 n * A095121 (A048993 n).toNat).toNat

end

end A269955.P16706661620021431181

/-! ## A269955.P14271265874630068547

`A007954(A355350(n*a(n-1)))` with `a(0)=1`
-/

namespace A269955.P14271265874630068547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007954 (A355350 ((n : ℤ) * a (n - 1)).toNat).toNat

end

end A269955.P14271265874630068547

/-! ## A269955.P10659289945762490834

`A004275(A122542(n*a(log2(1/2)+n)))` with `a(0)=1`
-/

namespace A269955.P10659289945762490834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004275 (A122542 ((n : ℤ) * a (SequenceMachineLib.roundAway (Real.logb 2 ((1 : ℚ) / 2 : ℝ) + (n : ℝ))).toNat).toNat).toNat

end

end A269955.P10659289945762490834

/-! ## A269955.P15612085808801640432

`A145033(n*a(n-1))%A202006(n+1)` with `a(0)=1`
-/

namespace A269955.P15612085808801640432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (A145033 ((n : ℤ) * a (n - 1)).toNat) (A202006 (n + 1))

end

end A269955.P15612085808801640432

/-!
# A269956: Triangle read by rows, T(n,k) = binomial(3*n,n+k) for n>=0 and 0<=k<=n.

The programs for A269956, the canonical program `A269956.P16804970641096115618` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269956 has offset 0).

The definition of A269956 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(3*row(n), row(n)+col(n))` (program `A269956.P16804970641096115618`, by `A269956.P16804970641096115618.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269956.P16804970641096115618

`C(3*row(n), row(n)+col(n))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269956

/-- `C(3*row(n), row(n)+col(n))` -/
def P16804970641096115618.Spec : Prop :=
  ∀ n, (P16804970641096115618.a n : ℤ) = A269956 n

theorem P16804970641096115618.correct : P16804970641096115618.Spec := by
  intro n
  simp only [A269956]

end A269956

/-! ## A269956.P6629693362323519986

`A074909(A083920(n)+A279891(n)²)`
-/

namespace A269956.P6629693362323519986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A083920 n + A279891 n ^ 2).toNat

end

end A269956.P6629693362323519986

namespace A269956

/-- `A074909(A083920(n)+A279891(n)²)` -/
def P6629693362323519986.Spec : Prop :=
  ∀ n, P6629693362323519986.a n = A269956 n

end A269956

/-! ## A269956.P15850561315271158312

`A007318(A068377(A002024(n+1))+n)`
-/

namespace A269956.P15850561315271158312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A068377 (A002024 (n + 1)).toNat + (n : ℤ)).toNat

end

end A269956.P15850561315271158312

namespace A269956

/-- `A007318(A068377(A002024(n+1))+n)` -/
def P15850561315271158312.Spec : Prop :=
  ∀ n, P15850561315271158312.a n = A269956 n

end A269956

/-! ## A269956.P9450288645092085588

`A097805(A007401(n+1)+A131507(n)²)`
-/

namespace A269956.P9450288645092085588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (A007401 (n + 1) + A131507 n ^ 2).toNat

end

end A269956.P9450288645092085588

namespace A269956

/-- `A097805(A007401(n+1)+A131507(n)²)` -/
def P9450288645092085588.Spec : Prop :=
  ∀ n, P9450288645092085588.a n = A269956 n

end A269956

/-!
# A269958: Number of tilings of an 8 X 3n rectangle using 8n trominoes of any shape.

The programs for A269958, there is no canonical definition to state claims against.
-/

/-! ## A269958.P16661711588030819352

`record[A233320(A155212(n)-1)]`
-/

namespace A269958.P16661711588030819352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233320 (A155212 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269958.P16661711588030819352

/-! ## A269958.P13302324816546823557

`record[A233320(A052905(n)+n)]`
-/

namespace A269958.P13302324816546823557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233320 (A052905 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269958.P13302324816546823557

/-!
# A269960: Integers n such that the n-th golden rectangle number is the sum of 4 but no fewer nonzero squares.

The programs for A269960, there is no canonical definition to state claims against.
-/

/-! ## A269960.P7036903614975988728

`lt[A028387(n), A138988(A151898(n+2)²)]`
-/

namespace A269960.P7036903614975988728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138988 (A151898 (n + 2) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A269960.P7036903614975988728

/-! ## A269960.P1792751386748201913

`A016969(n)-A105592(A036370(2*(n+1)))`
-/

namespace A269960.P1792751386748201913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 n - A105592 (A036370 (2 * (n + 1))).toNat

end

end A269960.P1792751386748201913

/-! ## A269960.P17324992552650056564

`eq[A135694(n), A174431(n)]`
-/

namespace A269960.P17324992552650056564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135694 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174431 (n + 1753)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A269960.P17324992552650056564

/-! ## A269960.P3555810008512561324

`eq[3, A020639(A118759(n+17))]`
-/

namespace A269960.P3555810008512561324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A118759 (n + 17)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269960.P3555810008512561324

/-!
# A269961: Decimal representation of the n-th iteration of Conway's Game of Life starting with two adjacent two-way infinite rows of ON cells.

The programs for A269961, there is no canonical definition to state claims against.
-/

/-! ## A269961.P17135303716534622391

`A048735(A267365(n+1))`
-/

namespace A269961.P17135303716534622391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048735 (A267365 (n + 1)).toNat

end

end A269961.P17135303716534622391

/-!
# A269962: Start with a square; at each stage add a square at each expandable vertex so that the ratio of the side of the squares at stage n+1 and at stage n is the golden ratio phi=0.618...; a(n) is the number of squares at n-th stage.

The programs for A269962, the canonical program `A269962.P15130673379328331629` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269962 has offset 1).

The definition of A269962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269962.P15130673379328331629

`ogf((1+x+2x^2-2x^4)/(1-4x+5x^2-2x^3-2x^4+2x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269962

/-- `ogf((1+x+2x^2-2x^4)/(1-4x+5x^2-2x^3-2x^4+2x^5))` -/
def P15130673379328331629.Spec : Prop :=
  ∀ n, P15130673379328331629.a n = A269962 (n + 1)

theorem P15130673379328331629.correct : P15130673379328331629.Spec := by
  intro n
  simp only [A269962, Nat.add_sub_cancel]

end A269962

/-! ## A269962.P8111660266029043890

`∑[A339124(n)]`
-/

namespace A269962.P8111660266029043890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269962.P8111660266029043890

namespace A269962

/-- `∑[A339124(n)]` -/
def P8111660266029043890.Spec : Prop :=
  ∀ n, P8111660266029043890.a n = A269962 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8111660266029043890.correct : P8111660266029043890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269962, Nat.add_sub_cancel, A269962.P8111660266029043890.f1, A269962.P8111660266029043890.a, A269962.P15130673379328331629.a, A339124, A339124.P11922231893244906762.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 2, 0, -2] [1, -4, 5, -2, -2, 2] [1] [1, -4, 5, -2, -2, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269962

/-! ## A269962.P9162643519597250548

`A339124(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A269962.P9162643519597250548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A339124 n + a (A023443 n).toNat

end

end A269962.P9162643519597250548

namespace A269962

/-- `A339124(n)+a(A023443(n))` -/
def P9162643519597250548.Spec : Prop :=
  ∀ n, P9162643519597250548.a n = A269962 (n + 1)

end A269962

/-! ## A269962.P4328177617710793155

`A339124(A000027(n))+a(n-1)` with `a(0)=1`
-/

namespace A269962.P4328177617710793155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A339124 (A000027 n).toNat + a (n - 1)

end

end A269962.P4328177617710793155

namespace A269962

/-- `A339124(A000027(n))+a(n-1)` -/
def P4328177617710793155.Spec : Prop :=
  ∀ n, P4328177617710793155.a n = A269962 (n + 1)

end A269962

/-! ## A269962.P8948960000205077308

`A339124(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A269962.P8948960000205077308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A339124 (A028310 n).toNat + a (n - 1)

end

end A269962.P8948960000205077308

namespace A269962

/-- `A339124(A028310(n))+a(n-1)` -/
def P8948960000205077308.Spec : Prop :=
  ∀ n, P8948960000205077308.a n = A269962 (n + 1)

end A269962

/-! ## A269962.P11364024858995404272

`A339124(n)+a(A005843(n)-(n+1))` with `a(0)=1`
-/

namespace A269962.P11364024858995404272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A339124 n + a (A005843 n - (n + 1 : ℤ)).toNat

end

end A269962.P11364024858995404272

namespace A269962

/-- `A339124(n)+a(A005843(n)-(n+1))` -/
def P11364024858995404272.Spec : Prop :=
  ∀ n, P11364024858995404272.a n = A269962 (n + 1)

end A269962

/-!
# A269963: Start with a square; at each stage add a square at each expandable vertex so that the ratio of the side of the squares at stage n+1 and at stage n is the golden ratio phi=0.618...; a(n) is the number of squares in a portion of the n-th stage (see below).

The programs for A269963, the canonical program `A269963.P4004851519121291661` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269963 has offset 1).

The definition of A269963 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269963.P13678086829418009167

`ogf((1+2x^2+2x^3)/(1-2x-x^2+2x^3-2x^4-2x^5))`
-/

namespace A269963.P13678086829418009167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2, 2] [1, -2, -1, 2, -2, -2] n

end

end A269963.P13678086829418009167

namespace A269963

/-- `ogf((1+2x^2+2x^3)/(1-2x-x^2+2x^3-2x^4-2x^5))` -/
def P13678086829418009167.Spec : Prop :=
  ∀ n, P13678086829418009167.a n = A269963 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13678086829418009167.correct : P13678086829418009167.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269963, Nat.add_sub_cancel, A269963.P13678086829418009167.a, A269963.P4004851519121291661.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269963

/-! ## A269963.P17894039479297346056

`2*A269964(n+1)+a(n-1)-1` with `a(0)=1`
-/

namespace A269963.P17894039479297346056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A269964 (n + 1) + a (n - 1) - 1

end

end A269963.P17894039479297346056

namespace A269963

/-- `2*A269964(n+1)+a(n-1)-1` -/
def P17894039479297346056.Spec : Prop :=
  ∀ n, P17894039479297346056.a n = A269963 (n + 1)

end A269963

/-! ## A269963.P4004851519121291661

`2*a(n-1)+a(n-2)-2*a(n-3)+2*a(n-4)+2*a(n-5)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=16, a(4)=37`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269963

/-- `2*a(n-1)+a(n-2)-2*a(n-3)+2*a(n-4)+2*a(n-5)` -/
def P4004851519121291661.Spec : Prop :=
  ∀ n, P4004851519121291661.a n = A269963 (n + 1)

theorem P4004851519121291661.correct : P4004851519121291661.Spec := by
  intro n
  simp only [A269963, Nat.add_sub_cancel]

end A269963

/-! ## A269963.P18151230940331415718

`∑[2*A269964(n+1)-1]`
-/

namespace A269963.P18151230940331415718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A269964 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269963.P18151230940331415718

namespace A269963

/-- `∑[2*A269964(n+1)-1]` -/
def P18151230940331415718.Spec : Prop :=
  ∀ n, P18151230940331415718.a n = A269963 (n + 1)

end A269963

/-!
# A269964: Start with a square; at each stage add a square at each expandable vertex so that the ratio of the side of the squares at stage n+1 and at stage n is the golden ratio phi=0.618...; a(n) is the number of squares in a portion of the n-th stage (see below).

The programs for A269964, the canonical program `A269964.P3716349903523619803` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269964 has offset 1).

The definition of A269964 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269964.P2133499801048007669

`ogf((1-2x+x^2-2x^4)/(1-3x+x^2+3x^3-4x^4+2x^6))`
-/

namespace A269964.P2133499801048007669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, 0, -2] [1, -3, 1, 3, -4, 0, 2] n

end

end A269964.P2133499801048007669

namespace A269964

/-- `ogf((1-2x+x^2-2x^4)/(1-3x+x^2+3x^3-4x^4+2x^6))` -/
def P2133499801048007669.Spec : Prop :=
  ∀ n, P2133499801048007669.a n = A269964 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2133499801048007669.correct : P2133499801048007669.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269964, Nat.add_sub_cancel, A269964.P2133499801048007669.a, A269964.P3716349903523619803.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269964

/-! ## A269964.P3716349903523619803

`3*a(n-1)-a(n-2)-3*a(n-3)+4*a(n-4)-2*a(n-6)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=5, a(4)=11, a(5)=23`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269964

/-- `3*a(n-1)-a(n-2)-3*a(n-3)+4*a(n-4)-2*a(n-6)` -/
def P3716349903523619803.Spec : Prop :=
  ∀ n, P3716349903523619803.a n = A269964 (n + 1)

theorem P3716349903523619803.correct : P3716349903523619803.Spec := by
  intro n
  simp only [A269964, Nat.add_sub_cancel]

end A269964

/-! ## A269964.P11539369389140879603

`2*a(n-2)+2*a(n-3)+2*A269965(n+1)+1` with `a(0)=1, a(1)=1, a(2)=3, a(3)=5`
-/

namespace A269964.P11539369389140879603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 5] fun n a =>
  2 * a (n - 2) + 2 * a (n - 3) + 2 * A269965 (n + 1) + 1

end

end A269964.P11539369389140879603

namespace A269964

/-- `2*a(n-2)+2*a(n-3)+2*A269965(n+1)+1` -/
def P11539369389140879603.Spec : Prop :=
  ∀ n, P11539369389140879603.a n = A269964 (n + 1)

end A269964

/-! ## A269964.P6903207997984533952

`A269963(n+1)-A025480(∑[A339124(n)])`
-/

namespace A269964.P6903207997984533952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269963 (n + 1) - A025480 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A269964.P6903207997984533952

namespace A269964

/-- `A269963(n+1)-A025480(∑[A339124(n)])` -/
def P6903207997984533952.Spec : Prop :=
  ∀ n, P6903207997984533952.a n = A269964 (n + 1)

end A269964

/-! ## A269964.P6881410514427675384

`A269963(n+1)-A059169(∑[A339124(n)])`
-/

namespace A269964.P6881410514427675384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269963 (n + 1) - A059169 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A269964.P6881410514427675384

namespace A269964

/-- `A269963(n+1)-A059169(∑[A339124(n)])` -/
def P6881410514427675384.Spec : Prop :=
  ∀ n, P6881410514427675384.a n = A269964 (n + 1)

end A269964

/-!
# A269965: Start with a square; at each stage add a square at each expandable vertex so that the ratio of the side of the squares at stage n+1 and at stage n is the golden ratio phi=0.618...; a(n) is the number of squares in a portion of the n-th stage (see below).

The programs for A269965, the canonical program `A269965.P4222994371102283308` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269965 has offset 5).

The definition of A269965 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269965.P11424828352321718224

`ogf((1+2x^2+2x^3)/(1-3x+x^2+3x^3-4x^4+2x^6))`
-/

namespace A269965.P11424828352321718224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2, 2] [1, -3, 1, 3, -4, 0, 2] n

end

end A269965.P11424828352321718224

namespace A269965

/-- `ogf((1+2x^2+2x^3)/(1-3x+x^2+3x^3-4x^4+2x^6))` -/
def P11424828352321718224.Spec : Prop :=
  ∀ n, P11424828352321718224.a n = A269965 (n + 5)

/-- Found by the tactic `generating_function`. -/
theorem P11424828352321718224.correct : P11424828352321718224.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269965, Nat.add_sub_cancel, A269965.P11424828352321718224.a, A269965.P4222994371102283308.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269965

/-! ## A269965.P4222994371102283308

`3*a(n-1)-a(n-2)-3*a(n-3)+4*a(n-4)-2*a(n-6)` with `a(0)=1, a(1)=3, a(2)=10, a(3)=26, a(4)=63, a(5)=145`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269965

/-- `3*a(n-1)-a(n-2)-3*a(n-3)+4*a(n-4)-2*a(n-6)` -/
def P4222994371102283308.Spec : Prop :=
  ∀ n, P4222994371102283308.a n = A269965 (n + 5)

theorem P4222994371102283308.correct : P4222994371102283308.Spec := by
  intro n
  simp only [A269965, Nat.add_sub_cancel]

end A269965

/-! ## A269965.P6205354710526176173

`A269963(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A269965.P6205354710526176173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A269963 (n + 1) + a (n - 1)

end

end A269965.P6205354710526176173

namespace A269965

/-- `A269963(n+1)+a(n-1)` -/
def P6205354710526176173.Spec : Prop :=
  ∀ n, P6205354710526176173.a n = A269965 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6205354710526176173.correct : P6205354710526176173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269965] [A269965.P6205354710526176173.a, A269965.P4222994371102283308.a] [A269963, A269963.P4004851519121291661.a]

end A269965

/-! ## A269965.P14830687852529245929

`∑[A269963(n+1)]`
-/

namespace A269965.P14830687852529245929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269965.P14830687852529245929

namespace A269965

/-- `∑[A269963(n+1)]` -/
def P14830687852529245929.Spec : Prop :=
  ∀ n, P14830687852529245929.a n = A269965 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14830687852529245929.correct : P14830687852529245929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269965] [A269965.P14830687852529245929.f1, A269965.P14830687852529245929.a, A269965.P4222994371102283308.a] [A269963, A269963.P4004851519121291661.a]

end A269965

/-! ## A269965.P17589285806681448171

`∑[∑[2*A269964(n+1)-1]]`
-/

namespace A269965.P17589285806681448171
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A269964 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269965.P17589285806681448171

namespace A269965

/-- `∑[∑[2*A269964(n+1)-1]]` -/
def P17589285806681448171.Spec : Prop :=
  ∀ n, P17589285806681448171.a n = A269965 (n + 5)

end A269965

/-! ## A269965.P7499178969604203848

`∑[record[A269963(A134478(n))]]`
-/

namespace A269965.P7499178969604203848
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269963 (A134478 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269965.P7499178969604203848

namespace A269965

/-- `∑[record[A269963(A134478(n))]]` -/
def P7499178969604203848.Spec : Prop :=
  ∀ n, P7499178969604203848.a n = A269965 (n + 5)

end A269965

/-! ## A269965.P11822773905267231378

`∑[record[A269963(A144968(n))]]`
-/

namespace A269965.P11822773905267231378
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269963 (A144968 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269965.P11822773905267231378

namespace A269965

/-- `∑[record[A269963(A144968(n))]]` -/
def P11822773905267231378.Spec : Prop :=
  ∀ n, P11822773905267231378.a n = A269965 (n + 5)

end A269965

/-! ## A269965.P6002093973385840824

`∑[record[A269963(A318274(n))]]`
-/

namespace A269965.P6002093973385840824
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269963 (A318274 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269965.P6002093973385840824

namespace A269965

/-- `∑[record[A269963(A318274(n))]]` -/
def P6002093973385840824.Spec : Prop :=
  ∀ n, P6002093973385840824.a n = A269965 (n + 5)

end A269965

/-!
# A269966: Integers n such that the n-th golden rectangle number is the sum of 2 nonzero squares.

The programs for A269966, there is no canonical definition to state claims against.
-/

/-! ## A269966.P10901053978484181934

`∩[A124134(n+1)-1, A124134(n+2)]`
-/

namespace A269966.P10901053978484181934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124134 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124134 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269966.P10901053978484181934

/-! ## A269966.P3446168673967357168

`A346132(A206332(n+1)+A184974(n))`
-/

namespace A269966.P3446168673967357168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346132 (A206332 (n + 1) + A184974 n).toNat

end

end A269966.P3446168673967357168

/-!
# A269967: Indices of zeros in A269783.

The programs for A269967, there is no canonical definition to state claims against.
-/

/-! ## A269967.P14492049617315043070

`eq[0, A269783(n)]`
-/

namespace A269967.P14492049617315043070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269783 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269967.P14492049617315043070

/-! ## A269967.P11636316752935447611

`lt[A040002(abs(A269783(n))), 3]`
-/

namespace A269967.P11636316752935447611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040002 |A269783 n|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A269967.P11636316752935447611

/-! ## A269967.P5501408948170851971

`lt[A082685(abs(A269783(n))), 2]`
-/

namespace A269967.P5501408948170851971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082685 |A269783 n|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A269967.P5501408948170851971

/-!
# A269968: Index of first occurrence of n in A269783.

The programs for A269968, there is no canonical definition to state claims against.
-/

/-! ## A269968.P666876683570990380

`fo[A269783(n)]`
-/

namespace A269968.P666876683570990380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269783 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A269968.P666876683570990380

/-!
# A269969: Index of first occurrence of -n in A269783.

The programs for A269969, there is no canonical definition to state claims against.
-/

/-! ## A269969.P835326927117117944

`fo[-A269783(n)]`
-/

namespace A269969.P835326927117117944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A269783 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A269969.P835326927117117944

/-!
# A269970: Factorial-nested interval sequence of 1/e.

The programs for A269970, there is no canonical definition to state claims against.
-/

/-! ## A269970.P7578238632166522425

`A051064(∑[A004962(2*n+1)])`
-/

namespace A269970.P7578238632166522425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004962 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051064 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A269970.P7578238632166522425

/-! ## A269970.P9159858778041885712

`A168570(A002943(A043718(n+1)))`
-/

namespace A269970.P9159858778041885712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168570 (A002943 (A043718 (n + 1)).toNat).toNat

end

end A269970.P9159858778041885712

/-! ## A269970.P2701969791295487303

`A051064(A153679(2*n+3))*A051064(n+1)`
-/

namespace A269970.P2701969791295487303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051064 (A153679 (2 * n + 3)).toNat * A051064 (n + 1)

end

end A269970.P2701969791295487303

/-! ## A269970.P5743017863984857297

`val(A140673((n+1)*Δ[n^3]), 3)`
-/

namespace A269970.P5743017863984857297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A140673 ((n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat).toNat 3

end

end A269970.P5743017863984857297

/-! ## A269970.P17433019461894040950

`A051064(A094952(n+1))`
-/

namespace A269970.P17433019461894040950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051064 (A094952 (n + 1)).toNat

end

end A269970.P17433019461894040950

/-!
# A269971: Factorial-nested interval sequence of e-2.

The programs for A269971, there is no canonical definition to state claims against.
-/

/-! ## A269971.P7947770125045808678

`A259154(31*A051432(n))`
-/

namespace A269971.P7947770125045808678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259154 (31 * A051432 n).toNat

end

end A269971.P7947770125045808678

/-! ## A269971.P16714947346389486081

`A048821(A157192(n)*A288118(n+1))`
-/

namespace A269971.P16714947346389486081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048821 (A157192 n * A288118 (n + 1)).toNat

end

end A269971.P16714947346389486081

/-! ## A269971.P15050156761072571227

`gcd(record[A089239(n)], A298640(n))`
-/

namespace A269971.P15050156761072571227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089239 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A298640 n)

end

end A269971.P15050156761072571227

/-! ## A269971.P5382268334478499915

`A051903(A001157(n+1)*A284036(n+1))`
-/

namespace A269971.P5382268334478499915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A001157 (n + 1) * A284036 (n + 1)).toNat

end

end A269971.P5382268334478499915

/-! ## A269971.P15923235510325525872

`gcd(A007494(n), A365663(A219694(n+3)))`
-/

namespace A269971.P15923235510325525872
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007494 n) (A365663 (A219694 (n + 3)).toNat)

end

end A269971.P15923235510325525872

/-!
# A269972: Factorial-nested interval sequence of 1/Pi.

The programs for A269972, there is no canonical definition to state claims against.
-/

/-! ## A269972.P594592781750741960

`A036037(A286941(n+1)+A060818(n))`
-/

namespace A269972.P594592781750741960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036037 (A286941 (n + 1) + A060818 n).toNat

end

end A269972.P594592781750741960

/-! ## A269972.P14072009276467428675

`gcd(A046691(A143961(n)), A047345(n+1))`
-/

namespace A269972.P14072009276467428675
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A046691 (A143961 n).toNat) (A047345 (n + 1))

end

end A269972.P14072009276467428675

/-! ## A269972.P18087549436835924009

`A000189(A145704(n)+A139936(5*n+3))`
-/

namespace A269972.P18087549436835924009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000189 (A145704 n + A139936 (5 * n + 3)).toNat

end

end A269972.P18087549436835924009

/-! ## A269972.P14268256121936400289

`gcd(A051903(A095669(n)), A055999(n))`
-/

namespace A269972.P14268256121936400289
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051903 (A095669 n).toNat) (A055999 n)

end

end A269972.P14268256121936400289

/-! ## A269972.P14411384662300564217

`gcd(A248079(A200756(n+1)), A248086(n))`
-/

namespace A269972.P14411384662300564217
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A248079 (A200756 (n + 1)).toNat) (A248086 n)

end

end A269972.P14411384662300564217

/-!
# A269973: Factorial-nested interval sequence of Pi-3.

The programs for A269973, there is no canonical definition to state claims against.
-/

/-! ## A269973.P14425391497388196356

`A325542(A308528(n+1)+2*n)`
-/

namespace A269973.P14425391497388196356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325542 (A308528 (n + 1) + (2 * n : ℤ)).toNat

end

end A269973.P14425391497388196356

/-!
# A269974: Factorial-nested interval sequence of sqrt(1/2).

The programs for A269974, there is no canonical definition to state claims against.
-/

/-! ## A269974.P10524739662249143420

`A269975(1+abs(1-n))`
-/

namespace A269974.P10524739662249143420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269975 (1 + |1 - (n : ℤ)|).toNat

end

end A269974.P10524739662249143420

/-! ## A269974.P3839008444114933699

`gcd(C(2, n), A269975(A028310(n)))`
-/

namespace A269974.P3839008444114933699
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.choose 2 n : ℤ) (A269975 (A028310 n).toNat)

end

end A269974.P3839008444114933699

/-! ## A269974.P11854185633990149390

`A269975(A028310(n))-A000007(n)`
-/

namespace A269974.P11854185633990149390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269975 (A028310 n).toNat - A000007 n

end

end A269974.P11854185633990149390

/-! ## A269974.P13236318039530818335

`A269975(A028310(n))-A151878(n)`
-/

namespace A269974.P13236318039530818335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269975 (A028310 n).toNat - A151878 n

end

end A269974.P13236318039530818335

/-! ## A269974.P7883536184083870438

`A269975(A028310(n))/A054977(n)`
-/

namespace A269974.P7883536184083870438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269975 (A028310 n).toNat : ℚ) / (A054977 n : ℚ)

end

end A269974.P7883536184083870438

/-! ## A269974.P14301336885003275857

`gcd(A000122(n), A269975(A028310(n)))`
-/

namespace A269974.P14301336885003275857
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000122 n) (A269975 (A028310 n).toNat)

end

end A269974.P14301336885003275857

/-! ## A269974.P14383940144220528483

`A269975(A028310(n))-A008683((n+1)²)`
-/

namespace A269974.P14383940144220528483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269975 (A028310 n).toNat - A008683 ((n + 1) ^ 2)

end

end A269974.P14383940144220528483

/-! ## A269974.P8224125366056510652

`A269975(A028310(n))/A014963(4*n+2)`
-/

namespace A269974.P8224125366056510652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269975 (A028310 n).toNat : ℚ) / (A014963 (4 * n + 2) : ℚ)

end

end A269974.P8224125366056510652

/-! ## A269974.P15005811863467381717

`A269975(A028310(n))^and(1, A000040(n+1))`
-/

namespace A269974.P15005811863467381717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269975 (A028310 n).toNat : ℚ) ^ (Int.land 1 (A000040 (n + 1)) : ℤ)

end

end A269974.P15005811863467381717

/-! ## A269974.P17767713598585730240

`A269975(A028310(n))^A001221(A001316(n))`
-/

namespace A269974.P17767713598585730240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269975 (A028310 n).toNat : ℚ) ^ (A001221 (A001316 n).toNat : ℤ)

end

end A269974.P17767713598585730240

/-!
# A269975: Factorial-nested interval sequence of -1 + sqrt(2).

The programs for A269975, there is no canonical definition to state claims against.
-/

/-! ## A269975.P12512498862382168021

`A269974(n+2)`
-/

namespace A269975.P12512498862382168021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269974 (n + 2)

end

end A269975.P12512498862382168021

/-! ## A269975.P13349020131372848011

`A269974(2-char[1]-A001489(n))-char[1]`
-/

namespace A269975.P13349020131372848011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269974 (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - A001489 n).toNat - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A269975.P13349020131372848011

/-! ## A269975.P4308010254210817306

`A276949(A153898(n+1))`
-/

namespace A269975.P4308010254210817306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276949 (A153898 (n + 1)).toNat

end

end A269975.P4308010254210817306

/-! ## A269975.P2633260971937658229

`A261795(A370682(n+1))`
-/

namespace A269975.P2633260971937658229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261795 (A370682 (n + 1)).toNat

end

end A269975.P2633260971937658229

/-! ## A269975.P7646039336082560772

`A338884(A154831(n+2))`
-/

namespace A269975.P7646039336082560772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338884 (A154831 (n + 2)).toNat

end

end A269975.P7646039336082560772

/-!
# A269976: Factorial-nested interval sequence of sqrt(1/3).

The programs for A269976, there is no canonical definition to state claims against.
-/

/-! ## A269976.P10743293008856144037

`A279316(A213290(n)+n)`
-/

namespace A269976.P10743293008856144037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279316 (A213290 n + (n : ℤ)).toNat

end

end A269976.P10743293008856144037

/-! ## A269976.P10407197891626551995

`A308184(A095365(n+2)+1)`
-/

namespace A269976.P10407197891626551995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308184 (A095365 (n + 2) + 1).toNat

end

end A269976.P10407197891626551995

/-! ## A269976.P13808377805544568344

`A270788(A008747(∑[A000267(n)]))`
-/

namespace A269976.P13808377805544568344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270788 (A008747 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A269976.P13808377805544568344

/-!
# A269977: Factorial-nested interval sequence of -1 + sqrt(3).

The programs for A269977, there is no canonical definition to state claims against.
-/

/-! ## A269977.P9930818398736811215

`gcd(A140720(n+12), A206028(n+13))`
-/

namespace A269977.P9930818398736811215
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A140720 (n + 12)) (A206028 (n + 13))

end

end A269977.P9930818398736811215

/-! ## A269977.P15935803141268322471

`gcd(p?[A089605(n)], A089645(3*n+2))`
-/

namespace A269977.P15935803141268322471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089605 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A089645 (3 * n + 2))

end

end A269977.P15935803141268322471

/-! ## A269977.P1720626275371705152

`gcd(A167614(A005898(n)), A311804(n))`
-/

namespace A269977.P1720626275371705152
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167614 (A005898 n).toNat) (A311804 n)

end

end A269977.P1720626275371705152

/-! ## A269977.P16760434495451788054

`A162320(A000032(n+1)*A083312(n+1))`
-/

namespace A269977.P16760434495451788054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162320 (A000032 (n + 1) * A083312 (n + 1)).toNat

end

end A269977.P16760434495451788054

/-!
# A269978: Factorial-nested interval sequence of 1/phi, where phi = golden ratio (A001622).

The programs for A269978, there is no canonical definition to state claims against.
-/

/-! ## A269978.P1710600090730301006

`A134017(and((-1)^n, A037952(n)))`
-/

namespace A269978.P1710600090730301006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134017 (Int.land ((-1) ^ n) (A037952 n)).toNat

end

end A269978.P1710600090730301006

/-! ## A269978.P18234814911500818000

`gcd(A237881(A005246(n)), A290323(n+1))`
-/

namespace A269978.P18234814911500818000
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A237881 (A005246 n).toNat) (A290323 (n + 1))

end

end A269978.P18234814911500818000

/-! ## A269978.P784615640574845429

`gcd(A101296(n+1), A328434(A333943(n+1)))`
-/

namespace A269978.P784615640574845429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A101296 (n + 1)) (A328434 (A333943 (n + 1)).toNat)

end

end A269978.P784615640574845429

/-! ## A269978.P9686601762731688367

`gcd(A000037(A069778(n+4)), A276150(n+2))`
-/

namespace A269978.P9686601762731688367
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000037 (A069778 (n + 4)).toNat) (A276150 (n + 2))

end

end A269978.P9686601762731688367

/-! ## A269978.P15002590717268840577

`gcd(A082498(A286566(3*n+1)), A360953(3*n+5))`
-/

namespace A269978.P15002590717268840577
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A082498 (A286566 (3 * n + 1)).toNat) (A360953 (3 * n + 5))

end

end A269978.P15002590717268840577

/-!
# A269982: Factorial fractility of n.

The programs for A269982, there is no canonical definition to state claims against.
-/

/-! ## A269982.P4645353715077071876

`A019269(A257446(n+1)-A046125(n+3))`
-/

namespace A269982.P4645353715077071876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019269 (A257446 (n + 1) - A046125 (n + 3)).toNat

end

end A269982.P4645353715077071876

/-! ## A269982.P7335487845274808582

`A001221(A280568(n)+A020732(n))`
-/

namespace A269982.P7335487845274808582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A280568 n + A020732 n).toNat

end

end A269982.P7335487845274808582

/-! ## A269982.P7133806669105005270

`A064372(A056759(n+1)+A056734(n+1))`
-/

namespace A269982.P7133806669105005270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064372 (A056759 (n + 1) + A056734 (n + 1)).toNat

end

end A269982.P7133806669105005270

/-! ## A269982.P1289628643959226967

`A162642(A162763(n+1)+A000712(n+1))`
-/

namespace A269982.P1289628643959226967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162642 (A162763 (n + 1) + A000712 (n + 1)).toNat

end

end A269982.P1289628643959226967

/-! ## A269982.P12579802522450047218

`A293431(A296274(n))`
-/

namespace A269982.P12579802522450047218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293431 (A296274 n).toNat

end

end A269982.P12579802522450047218

/-!
# A269983: Numbers k having factorial fractility A269982(k) = 1.

The programs for A269983, there is no canonical definition to state claims against.
-/

/-! ## A269983.P9489264559852418936

`eq[1, A269982(n+2)]+2`
-/

namespace A269983.P9489264559852418936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A269983.P9489264559852418936

/-! ## A269983.P6452886849546486302

`filter[A317090(n+1), A269982(#)]`
-/

namespace A269983.P6452886849546486302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A269982 (f1 j).toNat = 1) n)

end

end A269983.P6452886849546486302

/-! ## A269983.P9537109559994197677

`record[A020725(n+1)/A269982(n+2)]`
-/

namespace A269983.P9537109559994197677
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020725 (n + 1) : ℚ) / (A269982 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269983.P9537109559994197677

/-! ## A269983.P11044581343253970195

`A028310(record[(n+2)/A269982(n+2)])`
-/

namespace A269983.P11044581343253970195
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A269982 (n + 2) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A269983.P11044581343253970195

/-! ## A269983.P16325800795623865655

`record[A063932(n+2)/A269982(n+2)]`
-/

namespace A269983.P16325800795623865655
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063932 (n + 2) : ℚ) / (A269982 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269983.P16325800795623865655

/-!
# A269984: Numbers k having factorial fractility A269982(k) = 2.

The programs for A269984, there is no canonical definition to state claims against.
-/

/-! ## A269984.P4967932364227111048

`eq[2, A269982(2+n)]+2`
-/

namespace A269984.P4967932364227111048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A269984.P4967932364227111048

/-! ## A269984.P11253466952208797442

`eq[2, A269982(n*a(n%2))]` with `a(0)=1, a(1)=1`
-/

namespace A269984.P11253466952208797442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  A269982 ((n : ℤ) * f2 (n % 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269984.P11253466952208797442

/-! ## A269984.P990616052618572076

`eq[2, A269982(gcd(n, n*a(n-1)))]` with `a(0)=1, a(1)=1`
-/

namespace A269984.P990616052618572076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  A269982 (Int.gcd (n : ℤ) ((n : ℤ) * f2 (n - 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269984.P990616052618572076

/-! ## A269984.P7250174883393516353

`eq[2, A269982(A233583(1+n))]`
-/

namespace A269984.P7250174883393516353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (A233583 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269984.P7250174883393516353

/-! ## A269984.P2929404141143826977

`A009056(eq[2, A269982(2+n)])`
-/

namespace A269984.P2929404141143826977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269984.P2929404141143826977

/-! ## A269984.P324031927863211971

`A171463(eq[2, A269982(n+2)])`
-/

namespace A269984.P324031927863211971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171463 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269984.P324031927863211971

/-! ## A269984.P16126295808084574290

`A243427(eq[2, A269982(n+2)])`
-/

namespace A269984.P16126295808084574290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243427 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269984.P16126295808084574290

/-!
# A269985: Numbers k having factorial fractility A269982(k) = 3.

The programs for A269985, there is no canonical definition to state claims against.
-/

/-! ## A269985.P2141116316418485211

`eq[3, A269982(2+n)]+2`
-/

namespace A269985.P2141116316418485211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A269985.P2141116316418485211

/-! ## A269985.P16834894871159738231

`eq[3, A269982(gcd(n, n*a(n-1)))]` with `a(0)=1, a(1)=1`
-/

namespace A269985.P16834894871159738231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  A269982 (Int.gcd (n : ℤ) ((n : ℤ) * f2 (n - 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269985.P16834894871159738231

/-! ## A269985.P14733327033495413948

`eq[3, A269982(A233583(1+n))]`
-/

namespace A269985.P14733327033495413948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (A233583 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269985.P14733327033495413948

/-! ## A269985.P12819141734685605603

`A009056(eq[3, A269982(2+n)])`
-/

namespace A269985.P12819141734685605603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269985.P12819141734685605603

/-! ## A269985.P15737260487715767115

`A171463(eq[3, A269982(n+2)])`
-/

namespace A269985.P15737260487715767115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171463 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269985.P15737260487715767115

/-! ## A269985.P5288380046043433184

`A243427(eq[3, A269982(n+2)])`
-/

namespace A269985.P5288380046043433184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243427 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269985.P5288380046043433184

/-!
# A269986: Numbers k having factorial fractility A269982(k) = 4.

The programs for A269986, there is no canonical definition to state claims against.
-/

/-! ## A269986.P4088717379003703672

`eq[4, A269982(2+n)]+2`
-/

namespace A269986.P4088717379003703672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A269986.P4088717379003703672

/-! ## A269986.P13198723563592251388

`eq[4, A269982(n*a(n%2))]` with `a(0)=1, a(1)=1`
-/

namespace A269986.P13198723563592251388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  A269982 ((n : ℤ) * f2 (n % 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269986.P13198723563592251388

/-! ## A269986.P3673187119040390722

`eq[4, A269982(A233583(1+n))]`
-/

namespace A269986.P3673187119040390722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (A233583 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269986.P3673187119040390722

/-! ## A269986.P10379907636774252126

`A009056(eq[4, A269982(n+2)])`
-/

namespace A269986.P10379907636774252126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269986.P10379907636774252126

/-! ## A269986.P12881255732173437147

`A171463(eq[4, A269982(n+2)])`
-/

namespace A269986.P12881255732173437147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171463 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269986.P12881255732173437147

/-! ## A269986.P15574969926885862247

`A243427(eq[4, A269982(n+2)])`
-/

namespace A269986.P15574969926885862247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243427 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269986.P15574969926885862247

/-!
# A269987: Numbers k having factorial fractility A269982(k) = 5.

The programs for A269987, there is no canonical definition to state claims against.
-/

/-! ## A269987.P1606105502873365452

`eq[5, A269982(n+2)]+2`
-/

namespace A269987.P1606105502873365452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A269987.P1606105502873365452

/-! ## A269987.P3213916763909757023

`eq[5, A269982(A233583(n+1))]`
-/

namespace A269987.P3213916763909757023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269987.P3213916763909757023

/-! ## A269987.P18107217636647315517

`A009056(eq[5, A269982(n+2)])`
-/

namespace A269987.P18107217636647315517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269987.P18107217636647315517

/-! ## A269987.P9537689639516820773

`A171463(eq[5, A269982(n+2)])`
-/

namespace A269987.P9537689639516820773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171463 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269987.P9537689639516820773

/-! ## A269987.P3054566750864002713

`A243427(eq[5, A269982(n+2)])`
-/

namespace A269987.P3054566750864002713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243427 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269987.P3054566750864002713

/-!
# A269988: Numbers k having factorial fractility A269982(k) = 6.

The programs for A269988, there is no canonical definition to state claims against.
-/

/-! ## A269988.P16748497643702233862

`eq[6, A269982(n+2)]+2`
-/

namespace A269988.P16748497643702233862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A269988.P16748497643702233862

/-! ## A269988.P6807457420458232783

`eq[6, A269982(A233583(n+1))]`
-/

namespace A269988.P6807457420458232783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A269988.P6807457420458232783

/-! ## A269988.P14539272050659785657

`A009056(eq[6, A269982(n+2)])`
-/

namespace A269988.P14539272050659785657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269988.P14539272050659785657

/-! ## A269988.P13745849479922889459

`A171463(eq[6, A269982(n+2)])`
-/

namespace A269988.P13745849479922889459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171463 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269988.P13745849479922889459

/-! ## A269988.P16620967714252017965

`A243427(eq[6, A269982(n+2)])`
-/

namespace A269988.P16620967714252017965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269982 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243427 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269988.P16620967714252017965

/-!
# A269993: Denominators of r-Egyptian fraction expansion for sqrt(1/2), where r = (1,1/2,1/3,1/4,...)

The programs for A269993, there is no canonical definition to state claims against.
-/

/-! ## A269993.P6239719626236900177

`A263028(A225156(n+1))+A000041(n)`
-/

namespace A269993.P6239719626236900177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263028 (A225156 (n + 1)).toNat + A000041 n

end

end A269993.P6239719626236900177

/-!
# A269996: Denominators of r-Egyptian fraction expansion for sqrt(3) - 1, where r = (1,1/2,1/3,1/4,...)

The programs for A269996, there is no canonical definition to state claims against.
-/

/-! ## A269996.P7037472423611843139

`A098855(2^n+1)`
-/

namespace A269996.P7037472423611843139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098855 (2 ^ n + 1)

end

end A269996.P7037472423611843139

