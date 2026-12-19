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
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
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
import Seq.B005.C003
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A174500: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A003500(n)) ), where A003500(n) = (2+sqrt(3))^n + (2-sqrt(3))^n.

The programs for A174500, the canonical program `A174500.P1295292663938239080` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174500 has offset 1).

The definition of A174500 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174500.P3826332668875550028

`ogf((1+2x-4x^2+2x^3+x^4)/(1-5x^2+5x^4-x^6))`
-/

namespace A174500.P3826332668875550028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -4, 2, 1] [1, 0, -5, 0, 5, 0, -1] n

end

end A174500.P3826332668875550028

namespace A174500

/-- `ogf((1+2x-4x^2+2x^3+x^4)/(1-5x^2+5x^4-x^6))` -/
def P3826332668875550028.Spec : Prop :=
  ∀ n, P3826332668875550028.a n = A174500 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3826332668875550028.correct : P3826332668875550028.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174500, Nat.add_sub_cancel, A174500.P3826332668875550028.a, A174500.P1295292663938239080.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174500

/-! ## A174500.P1295292663938239080

`5*a(n-2)-5*a(n-4)+a(n-6)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=12, a(4)=1, a(5)=50`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174500

/-- `5*a(n-2)-5*a(n-4)+a(n-6)` -/
def P1295292663938239080.Spec : Prop :=
  ∀ n, P1295292663938239080.a n = A174500 (n + 1)

theorem P1295292663938239080.correct : P1295292663938239080.Spec := by
  intro n
  simp only [A174500, Nat.add_sub_cancel]

end A174500

/-! ## A174500.P795031229929357581

`∑[A162959(n+1)]^(n%2)`
-/

namespace A174500.P795031229929357581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ (n % 2)

end

end A174500.P795031229929357581

namespace A174500

/-- `∑[A162959(n+1)]^(n%2)` -/
def P795031229929357581.Spec : Prop :=
  ∀ n, P795031229929357581.a n = A174500 (n + 1)

end A174500

/-! ## A174500.P5624133936270889452

`xor(a(n-1), A016064(ceil(n/2)))` with `a(0)=1`
-/

namespace A174500.P5624133936270889452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (a (n - 1)) (A016064 ⌈(n : ℚ) / 2⌉.toNat)

end

end A174500.P5624133936270889452

namespace A174500

/-- `xor(a(n-1), A016064(ceil(n/2)))` -/
def P5624133936270889452.Spec : Prop :=
  ∀ n, P5624133936270889452.a n = A174500 (n + 1)

end A174500

/-! ## A174500.P14693601306122435078

`gcd(∑[A162959(n+1)], A056594(n))`
-/

namespace A174500.P14693601306122435078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162959 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A056594 n)

end

end A174500.P14693601306122435078

namespace A174500

/-- `gcd(∑[A162959(n+1)], A056594(n))` -/
def P14693601306122435078.Spec : Prop :=
  ∀ n, (P14693601306122435078.a n : ℤ) = A174500 (n + 1)

end A174500

/-! ## A174500.P12797100523922788203

`∑[A162959(n+1)]^Δ[A004526(n)]`
-/

namespace A174500.P12797100523922788203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (f2 (n + 1) - f2 n : ℤ)

end

end A174500.P12797100523922788203

namespace A174500

/-- `∑[A162959(n+1)]^Δ[A004526(n)]` -/
def P12797100523922788203.Spec : Prop :=
  ∀ n, P12797100523922788203.a n = (A174500 (n + 1) : ℚ)

end A174500

/-! ## A174500.P11220797447175140205

`A000034(n)*A092184(A152271(n))`
-/

namespace A174500.P11220797447175140205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A092184 (A152271 n).toNat

end

end A174500.P11220797447175140205

namespace A174500

/-- `A000034(n)*A092184(A152271(n))` -/
def P11220797447175140205.Spec : Prop :=
  ∀ n, P11220797447175140205.a n = A174500 (n + 1)

end A174500

/-! ## A174500.P13633574359995471168

`Δ[A001834(A004526(n))-A028242(n)]`
-/

namespace A174500.P13633574359995471168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 (A004526 n).toNat - A028242 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174500.P13633574359995471168

namespace A174500

/-- `Δ[A001834(A004526(n))-A028242(n)]` -/
def P13633574359995471168.Spec : Prop :=
  ∀ n, P13633574359995471168.a n = A174500 (n + 1)

end A174500

/-! ## A174500.P3983870951155715317

`Δ[A002531(A109613(n))-A028242(n)]`
-/

namespace A174500.P3983870951155715317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (A109613 n).toNat - A028242 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174500.P3983870951155715317

namespace A174500

/-- `Δ[A002531(A109613(n))-A028242(n)]` -/
def P3983870951155715317.Spec : Prop :=
  ∀ n, P3983870951155715317.a n = A174500 (n + 1)

end A174500

/-! ## A174500.P11138792486560124290

`Δ[A032766(n)]*A092184(A152271(n))`
-/

namespace A174500.P11138792486560124290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A092184 (A152271 n).toNat

end

end A174500.P11138792486560124290

namespace A174500

/-- `Δ[A032766(n)]*A092184(A152271(n))` -/
def P11138792486560124290.Spec : Prop :=
  ∀ n, P11138792486560124290.a n = A174500 (n + 1)

end A174500

/-!
# A174501: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A003499(n)) ), where A003499(n) = (3+sqrt(8))^n + (3-sqrt(8))^n.

The programs for A174501, the canonical program `A174501.P12762152963542118310` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174501 has offset 1).

The definition of A174501 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174501.P634046096735500244

`ogf((1+4x-6x^2+4x^3+x^4)/(1-7x^2+7x^4-x^6))`
-/

namespace A174501.P634046096735500244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -6, 4, 1] [1, 0, -7, 0, 7, 0, -1] n

end

end A174501.P634046096735500244

namespace A174501

/-- `ogf((1+4x-6x^2+4x^3+x^4)/(1-7x^2+7x^4-x^6))` -/
def P634046096735500244.Spec : Prop :=
  ∀ n, P634046096735500244.a n = A174501 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P634046096735500244.correct : P634046096735500244.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174501, Nat.add_sub_cancel, A174501.P634046096735500244.a, A174501.P12762152963542118310.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174501

/-! ## A174501.P12762152963542118310

`7*a(n-2)-7*a(n-4)+a(n-6)` with `a(0)=1, a(1)=4, a(2)=1, a(3)=32, a(4)=1, a(5)=196`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174501

/-- `7*a(n-2)-7*a(n-4)+a(n-6)` -/
def P12762152963542118310.Spec : Prop :=
  ∀ n, P12762152963542118310.a n = A174501 (n + 1)

theorem P12762152963542118310.correct : P12762152963542118310.Spec := by
  intro n
  simp only [A174501, Nat.add_sub_cancel]

end A174501

/-! ## A174501.P3835759199781812546

`A129744(1+n)^(n%2)`
-/

namespace A174501.P3835759199781812546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129744 (1 + n) ^ (n % 2)

end

end A174501.P3835759199781812546

namespace A174501

/-- `A129744(1+n)^(n%2)` -/
def P3835759199781812546.Spec : Prop :=
  ∀ n, P3835759199781812546.a n = A174501 (n + 1)

end A174501

/-! ## A174501.P16249824604020501482

`C(A002203(n+1)-2, and(1, n))`
-/

namespace A174501.P16249824604020501482
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002203 (n + 1) - 2).toNat (Nat.land 1 n)

end

end A174501.P16249824604020501482

namespace A174501

/-- `C(A002203(n+1)-2, and(1, n))` -/
def P16249824604020501482.Spec : Prop :=
  ∀ n, (P16249824604020501482.a n : ℤ) = A174501 (n + 1)

end A174501

/-! ## A174501.P13983970283419357151

`gcd(A056594(n), A129744(n+1))`
-/

namespace A174501.P13983970283419357151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056594 n) (A129744 (n + 1))

end

end A174501.P13983970283419357151

namespace A174501

/-- `gcd(A056594(n), A129744(n+1))` -/
def P13983970283419357151.Spec : Prop :=
  ∀ n, (P13983970283419357151.a n : ℤ) = A174501 (n + 1)

end A174501

/-! ## A174501.P17366435366988818829

`A221073(A124625(n)+A093178(n))`
-/

namespace A174501.P17366435366988818829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221073 (A124625 n + A093178 n).toNat

end

end A174501.P17366435366988818829

namespace A174501

/-- `A221073(A124625(n)+A093178(n))` -/
def P17366435366988818829.Spec : Prop :=
  ∀ n, P17366435366988818829.a n = A174501 (n + 1)

end A174501

/-! ## A174501.P8400540095919148695

`(A002203(n+1)-2)^A035363(A087242(n+2))`
-/

namespace A174501.P8400540095919148695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002203 (n + 1) - 2 : ℚ) ^ (A035363 (A087242 (n + 2)).toNat : ℤ)

end

end A174501.P8400540095919148695

namespace A174501

/-- `(A002203(n+1)-2)^A035363(A087242(n+2))` -/
def P8400540095919148695.Spec : Prop :=
  ∀ n, P8400540095919148695.a n = (A174501 (n + 1) : ℚ)

end A174501

/-! ## A174501.P12252023075624901002

`(A099425(n+1)-2)^A082519(A082519(n+3)+2)`
-/

namespace A174501.P12252023075624901002
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099425 (n + 1) - 2 : ℚ) ^ (A082519 (A082519 (n + 3) + 2).toNat : ℤ)

end

end A174501.P12252023075624901002

namespace A174501

/-- `(A099425(n+1)-2)^A082519(A082519(n+3)+2)` -/
def P12252023075624901002.Spec : Prop :=
  ∀ n, P12252023075624901002.a n = (A174501 (n + 1) : ℚ)

end A174501

/-! ## A174501.P15768477470701236313

`A221073(2*A028242(n)+n)`
-/

namespace A174501.P15768477470701236313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221073 (2 * A028242 n + (n : ℤ)).toNat

end

end A174501.P15768477470701236313

namespace A174501

/-- `A221073(2*A028242(n)+n)` -/
def P15768477470701236313.Spec : Prop :=
  ∀ n, P15768477470701236313.a n = A174501 (n + 1)

end A174501

/-! ## A174501.P11413643870349447059

`A221073(lcm(2, 1-n)+n)`
-/

namespace A174501.P11413643870349447059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221073 (Int.lcm 2 (1 - (n : ℤ)) + n)

end

end A174501.P11413643870349447059

namespace A174501

/-- `A221073(lcm(2, 1-n)+n)` -/
def P11413643870349447059.Spec : Prop :=
  ∀ n, P11413643870349447059.a n = A174501 (n + 1)

end A174501

/-!
# A174502: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A086903(n)) ), where A086903(n) = (4+sqrt(15))^n + (4-sqrt(15))^n.

The programs for A174502, the canonical program `A174502.P15741957104404457730` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174502 has offset 0).

The definition of A174502 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174502.P595685659722328720

`ogf((1+6x-8x^2+6x^3+x^4)/(1-9x^2+9x^4-x^6))`
-/

namespace A174502.P595685659722328720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -8, 6, 1] [1, 0, -9, 0, 9, 0, -1] n

end

end A174502.P595685659722328720

namespace A174502

/-- `ogf((1+6x-8x^2+6x^3+x^4)/(1-9x^2+9x^4-x^6))` -/
def P595685659722328720.Spec : Prop :=
  ∀ n, P595685659722328720.a n = A174502 n

/-- Found by the tactic `generating_function`. -/
theorem P595685659722328720.correct : P595685659722328720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174502, Nat.add_sub_cancel, A174502.P595685659722328720.a, A174502.P15741957104404457730.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174502

/-! ## A174502.P15741957104404457730

`9*a(n-2)-9*a(n-4)+a(n-6)` with `a(0)=1, a(1)=6, a(2)=1, a(3)=60, a(4)=1, a(5)=486`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174502

/-- `9*a(n-2)-9*a(n-4)+a(n-6)` -/
def P15741957104404457730.Spec : Prop :=
  ∀ n, P15741957104404457730.a n = A174502 n

theorem P15741957104404457730.correct : P15741957104404457730.Spec := by
  intro n
  simp only [A174502]

end A174502

/-! ## A174502.P1085513457976533485

`Δ[A057080(A004526(n))-A028242(n)]`
-/

namespace A174502.P1085513457976533485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057080 (A004526 n).toNat - A028242 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174502.P1085513457976533485

namespace A174502

/-- `Δ[A057080(A004526(n))-A028242(n)]` -/
def P1085513457976533485.Spec : Prop :=
  ∀ n, P1085513457976533485.a n = A174502 n

end A174502

/-! ## A174502.P6332528507407649627

`A070997(n)%A041022(n)*A000034(n)`
-/

namespace A174502.P6332528507407649627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070997 n) (A041022 n) * A000034 n

end

end A174502.P6332528507407649627

namespace A174502

/-- `A070997(n)%A041022(n)*A000034(n)` -/
def P6332528507407649627.Spec : Prop :=
  ∀ n, P6332528507407649627.a n = A174502 n

end A174502

/-! ## A174502.P16788730274581881827

`A305438(∑[A199338(n+1)])`
-/

namespace A174502.P16788730274581881827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199338 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305438 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A174502.P16788730274581881827

namespace A174502

/-- `A305438(∑[A199338(n+1)])` -/
def P16788730274581881827.Spec : Prop :=
  ∀ n, P16788730274581881827.a n = A174502 n

end A174502

/-!
# A174503: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A087799(n)) ), where A087799(n) = (5+sqrt(24))^n + (5-sqrt(24))^n.

The programs for A174503, the canonical program `A174503.P4096718648432343968` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174503 has offset 0).

The definition of A174503 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174503.P13084558004754108613

`ogf((1+8x-10x^2+8x^3+x^4)/(1-11x^2+11x^4-x^6))`
-/

namespace A174503.P13084558004754108613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, -10, 8, 1] [1, 0, -11, 0, 11, 0, -1] n

end

end A174503.P13084558004754108613

namespace A174503

/-- `ogf((1+8x-10x^2+8x^3+x^4)/(1-11x^2+11x^4-x^6))` -/
def P13084558004754108613.Spec : Prop :=
  ∀ n, P13084558004754108613.a n = A174503 n

/-- Found by the tactic `generating_function`. -/
theorem P13084558004754108613.correct : P13084558004754108613.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174503, Nat.add_sub_cancel, A174503.P13084558004754108613.a, A174503.P4096718648432343968.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174503

/-! ## A174503.P4096718648432343968

`11*a(n-2)-11*a(n-4)+a(n-6)` with `a(0)=1, a(1)=8, a(2)=1, a(3)=96, a(4)=1, a(5)=968`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174503

/-- `11*a(n-2)-11*a(n-4)+a(n-6)` -/
def P4096718648432343968.Spec : Prop :=
  ∀ n, P4096718648432343968.a n = A174503 n

theorem P4096718648432343968.correct : P4096718648432343968.Spec := by
  intro n
  simp only [A174503]

end A174503

/-! ## A174503.P14918021630803358038

`record[A221074(n)]^(n%2)`
-/

namespace A174503.P14918021630803358038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221074 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ (n % 2)

end

end A174503.P14918021630803358038

namespace A174503

/-- `record[A221074(n)]^(n%2)` -/
def P14918021630803358038.Spec : Prop :=
  ∀ n, P14918021630803358038.a n = A174503 n

end A174503

/-! ## A174503.P6984028131546390523

`gcd(∑[A216073(n+1)], A056594(n))`
-/

namespace A174503.P6984028131546390523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216073 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A056594 n)

end

end A174503.P6984028131546390523

namespace A174503

/-- `gcd(∑[A216073(n+1)], A056594(n))` -/
def P6984028131546390523.Spec : Prop :=
  ∀ n, (P6984028131546390523.a n : ℤ) = A174503 n

end A174503

/-! ## A174503.P991234565421397600

`and(∑[A216073(n+1)], A033999(n))`
-/

namespace A174503.P991234565421397600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216073 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A033999 n)

end

end A174503.P991234565421397600

namespace A174503

/-- `and(∑[A216073(n+1)], A033999(n))` -/
def P991234565421397600.Spec : Prop :=
  ∀ n, P991234565421397600.a n = A174503 n

end A174503

/-! ## A174503.P7101021950907977475

`∑[A216073(n+1)]^∑[A062157(n)]`
-/

namespace A174503.P7101021950907977475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

end

end A174503.P7101021950907977475

namespace A174503

/-- `∑[A216073(n+1)]^∑[A062157(n)]` -/
def P7101021950907977475.Spec : Prop :=
  ∀ n, P7101021950907977475.a n = (A174503 n : ℚ)

end A174503

/-! ## A174503.P9925304832635298001

`∑[A216073(n+1)]^A215036(n+1)`
-/

namespace A174503.P9925304832635298001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216073 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (A215036 (n + 1) : ℤ)

end

end A174503.P9925304832635298001

namespace A174503

/-- `∑[A216073(n+1)]^A215036(n+1)` -/
def P9925304832635298001.Spec : Prop :=
  ∀ n, P9925304832635298001.a n = (A174503 n : ℚ)

end A174503

/-! ## A174503.P3982597731952081423

`and(∑[A216073(n+1)], A009001(2*n))`
-/

namespace A174503.P3982597731952081423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216073 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A009001 (2 * n))

end

end A174503.P3982597731952081423

namespace A174503

/-- `and(∑[A216073(n+1)], A009001(2*n))` -/
def P3982597731952081423.Spec : Prop :=
  ∀ n, P3982597731952081423.a n = A174503 n

end A174503

/-! ## A174503.P17809762133650875594

`A221074(xor(2, A014601(n)))`
-/

namespace A174503.P17809762133650875594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221074 (Int.xor 2 (A014601 n)).toNat

end

end A174503.P17809762133650875594

namespace A174503

/-- `A221074(xor(2, A014601(n)))` -/
def P17809762133650875594.Spec : Prop :=
  ∀ n, P17809762133650875594.a n = A174503 n

end A174503

/-!
# A174504: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A002203(n)) ), where A002203(n) = (1+sqrt(2))^n + (1-sqrt(2))^n.

The programs for A174504, the canonical program `A174504.P98403034331570939` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174504 has offset 0).

The definition of A174504 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174504.P98403034331570939

`7*a(n-3)-7*a(n-6)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=1, a(4)=13, a(5)=33, a(6)=1, a(7)=81, a(8)=197`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174504

/-- `7*a(n-3)-7*a(n-6)+a(n-9)` -/
def P98403034331570939.Spec : Prop :=
  ∀ n, P98403034331570939.a n = A174504 n

theorem P98403034331570939.correct : P98403034331570939.Spec := by
  intro n
  simp only [A174504]

end A174504

/-! ## A174504.P9779119998213478303

`ogf((1+x+5x^2-6x^3+6x^4-2x^5+x^6-3x^7+x^8)/(1-7x^3+7x^6-x^9))`
-/

namespace A174504.P9779119998213478303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 5, -6, 6, -2, 1, -3, 1] [1, 0, 0, -7, 0, 0, 7, 0, 0, -1] n

end

end A174504.P9779119998213478303

namespace A174504

/-- `ogf((1+x+5x^2-6x^3+6x^4-2x^5+x^6-3x^7+x^8)/(1-7x^3+7x^6-x^9))` -/
def P9779119998213478303.Spec : Prop :=
  ∀ n, P9779119998213478303.a n = A174504 n

/-- Found by the tactic `generating_function`. -/
theorem P9779119998213478303.correct : P9779119998213478303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174504, Nat.add_sub_cancel, A174504.P9779119998213478303.a, A174504.P98403034331570939.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174504

/-! ## A174504.P15773400015149561588

`A100227(A152271(A006369(n)))`
-/

namespace A174504.P15773400015149561588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100227 (A152271 (A006369 n).toNat).toNat

end

end A174504.P15773400015149561588

namespace A174504

/-- `A100227(A152271(A006369(n)))` -/
def P15773400015149561588.Spec : Prop :=
  ∀ n, P15773400015149561588.a n = A174504 n

end A174504

/-!
# A174505: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*Lucas(n)) ), where Lucas(n) = A000032(n) = ((1+sqrt(5))/2)^n + ((1-sqrt(5))/2)^n.

The programs for A174505, the canonical program `A174505.P16395804017395574250` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174505 has offset 0).

The definition of A174505 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174505.P16395804017395574250

`4*a(n-3)-4*a(n-6)+a(n-9)` with `a(0)=3, a(1)=1, a(2)=3, a(3)=6, a(4)=1, a(5)=10, a(6)=17, a(7)=1, a(8)=28, a(9)=46`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174505

/-- `4*a(n-3)-4*a(n-6)+a(n-9)` -/
def P16395804017395574250.Spec : Prop :=
  ∀ n, P16395804017395574250.a n = A174505 n

theorem P16395804017395574250.correct : P16395804017395574250.Spec := by
  intro n
  simp only [A174505]

end A174505

/-! ## A174505.P14605801158435146892

`ogf((3+x+3x^2-6x^3-3x^4-2x^5+5x^6+x^7-x^9)/(1-4x^3+4x^6-x^9))`
-/

namespace A174505.P14605801158435146892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, 3, -6, -3, -2, 5, 1, 0, -1] [1, 0, 0, -4, 0, 0, 4, 0, 0, -1] n

end

end A174505.P14605801158435146892

namespace A174505

/-- `ogf((3+x+3x^2-6x^3-3x^4-2x^5+5x^6+x^7-x^9)/(1-4x^3+4x^6-x^9))` -/
def P14605801158435146892.Spec : Prop :=
  ∀ n, P14605801158435146892.a n = A174505 n

/-- Found by the tactic `generating_function`. -/
theorem P14605801158435146892.correct : P14605801158435146892.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174505, Nat.add_sub_cancel, A174505.P14605801158435146892.a, A174505.P16395804017395574250.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174505

/-! ## A174505.P5966652953532882567

`A057428(n)+A000032(A117909(n+1))`
-/

namespace A174505.P5966652953532882567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A000032 (A117909 (n + 1)).toNat

end

end A174505.P5966652953532882567

namespace A174505

/-- `A057428(n)+A000032(A117909(n+1))` -/
def P5966652953532882567.Spec : Prop :=
  ∀ n, P5966652953532882567.a n = A174505 n

end A174505

/-! ## A174505.P13014566573569629299

`A000032(A117909(n+1))-A057427(n)`
-/

namespace A174505.P13014566573569629299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A117909 (n + 1)).toNat - A057427 n

end

end A174505.P13014566573569629299

namespace A174505

/-- `A000032(A117909(n+1))-A057427(n)` -/
def P13014566573569629299.Spec : Prop :=
  ∀ n, P13014566573569629299.a n = A174505 n

end A174505

/-! ## A174505.P9835877601324782763

`A000032(A117909(n+1))-char[A052938(n)]`
-/

namespace A174505.P9835877601324782763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A117909 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A174505.P9835877601324782763

namespace A174505

/-- `A000032(A117909(n+1))-char[A052938(n)]` -/
def P9835877601324782763.Spec : Prop :=
  ∀ n, P9835877601324782763.a n = A174505 n

end A174505

/-!
# A174506: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A014448(n)) ), where A014448(n) = (2+sqrt(5))^n + (2-sqrt(5))^n.

The programs for A174506, the canonical program `A174506.P6155879228581808879` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174506 has offset 0).

The definition of A174506 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174506.P6155879228581808879

`ogf((1+3x+17x^2-18x^3+18x^4-2x^5+x^6-5x^7+x^8)/(1-19x^3+19x^6-x^9))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174506

/-- `ogf((1+3x+17x^2-18x^3+18x^4-2x^5+x^6-5x^7+x^8)/(1-19x^3+19x^6-x^9))` -/
def P6155879228581808879.Spec : Prop :=
  ∀ n, P6155879228581808879.a n = A174506 n

theorem P6155879228581808879.correct : P6155879228581808879.Spec := by
  intro n
  simp only [A174506]

end A174506

/-! ## A174506.P2268346309834605195

`A138123(A347838(1+n))`
-/

namespace A174506.P2268346309834605195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138123 (A347838 (1 + n)).toNat

end

end A174506.P2268346309834605195

namespace A174506

/-- `A138123(A347838(1+n))` -/
def P2268346309834605195.Spec : Prop :=
  ∀ n, P2268346309834605195.a n = A174506 n

end A174506

/-! ## A174506.P7839599024648545347

`A100233(1-A087507(n)+n)`
-/

namespace A174506.P7839599024648545347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100233 (1 - A087507 n + (n : ℤ)).toNat

end

end A174506.P7839599024648545347

namespace A174506

/-- `A100233(1-A087507(n)+n)` -/
def P7839599024648545347.Spec : Prop :=
  ∀ n, P7839599024648545347.a n = A174506 n

end A174506

/-!
# A174507: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A085447(n)) ), where A085447(n) = (3+sqrt(10))^n + (3-sqrt(10))^n.

The programs for A174507, the canonical program `A174507.P13459725306505299526` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174507 has offset 0).

The definition of A174507 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174507.P13459725306505299526

`ogf((1+5x+37x^2-38x^3+38x^4-2x^5+x^6-7x^7+x^8)/(1-39x^3+39x^6-x^9))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174507

/-- `ogf((1+5x+37x^2-38x^3+38x^4-2x^5+x^6-7x^7+x^8)/(1-39x^3+39x^6-x^9))` -/
def P13459725306505299526.Spec : Prop :=
  ∀ n, P13459725306505299526.a n = A174507 n

theorem P13459725306505299526.correct : P13459725306505299526.Spec := by
  intro n
  simp only [A174507]

end A174507

/-!
# A174508: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A086594(n)) ), where A086594(n) = (4+sqrt(17))^n + (4-sqrt(17))^n.

The programs for A174508, the canonical program `A174508.P18315863763629439617` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174508 has offset 0).

The definition of A174508 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174508.P18315863763629439617

`ogf((1+7x+65x^2-66x^3+66x^4-2x^5+x^6-9x^7+x^8)/(1-67x^3+67x^6-x^9))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174508

/-- `ogf((1+7x+65x^2-66x^3+66x^4-2x^5+x^6-9x^7+x^8)/(1-67x^3+67x^6-x^9))` -/
def P18315863763629439617.Spec : Prop :=
  ∀ n, P18315863763629439617.a n = A174508 n

theorem P18315863763629439617.correct : P18315863763629439617.Spec := by
  intro n
  simp only [A174508]

end A174508

/-!
# A174509: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A086927(n)) ), where A086927(n) = (5+sqrt(26))^n + (5-sqrt(26))^n.

The programs for A174509, the canonical program `A174509.P15685232536993035814` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174509 has offset 0).

The definition of A174509 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174509.P15685232536993035814

`ogf((1+9x+101x^2-102x^3+102x^4-2x^5+x^6-11x^7+x^8)/(1-103x^3+103x^6-x^9))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174509

/-- `ogf((1+9x+101x^2-102x^3+102x^4-2x^5+x^6-11x^7+x^8)/(1-103x^3+103x^6-x^9))` -/
def P15685232536993035814.Spec : Prop :=
  ∀ n, P15685232536993035814.a n = A174509 n

theorem P15685232536993035814.correct : P15685232536993035814.Spec := by
  intro n
  simp only [A174509]

end A174509

/-! ## A174509.P11970212056125818704

`A007092(A174507(n)+1)-1`
-/

namespace A174509.P11970212056125818704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 (A174507 n + 1).toNat - 1

end

end A174509.P11970212056125818704

namespace A174509

/-- `A007092(A174507(n)+1)-1` -/
def P11970212056125818704.Spec : Prop :=
  ∀ n, P11970212056125818704.a n = A174509 n

end A174509

/-!
# A174510: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A080040(n)) ), where A080040(n) = (1+sqrt(3))^n + (1-sqrt(3))^n.

The programs for A174510, the canonical program `A174510.P13026545790460382958` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174510 has offset 0).

The definition of A174510 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174510.P13026545790460382958

`5*a(n-3)-5*a(n-6)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=1, a(4)=9, a(5)=13, a(6)=1, a(7)=37, a(8)=51`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174510

/-- `5*a(n-3)-5*a(n-6)+a(n-9)` -/
def P13026545790460382958.Spec : Prop :=
  ∀ n, P13026545790460382958.a n = A174510 n

theorem P13026545790460382958.correct : P13026545790460382958.Spec := by
  intro n
  simp only [A174510]

end A174510

/-! ## A174510.P803673980446388291

`ogf((1+x+3x^2-4x^3+4x^4-2x^5+x^6-3x^7+x^8)/(1-5x^3+5x^6-x^9))`
-/

namespace A174510.P803673980446388291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, -4, 4, -2, 1, -3, 1] [1, 0, 0, -5, 0, 0, 5, 0, 0, -1] n

end

end A174510.P803673980446388291

namespace A174510

/-- `ogf((1+x+3x^2-4x^3+4x^4-2x^5+x^6-3x^7+x^8)/(1-5x^3+5x^6-x^9))` -/
def P803673980446388291.Spec : Prop :=
  ∀ n, P803673980446388291.a n = A174510 n

/-- Found by the tactic `generating_function`. -/
theorem P803673980446388291.correct : P803673980446388291.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174510, Nat.add_sub_cancel, A174510.P803673980446388291.a, A174510.P13026545790460382958.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174510

/-!
# A174511: The number of isomorphism classes of subgroups of the symmetric group S_n.

The programs for A174511, there is no canonical definition to state claims against.
-/

/-! ## A174511.P4576237389346936285

`∑[A212319(n+1)]`
-/

namespace A174511.P4576237389346936285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174511.P4576237389346936285

/-! ## A174511.P16124690696048897275

`A073189(A154654(n))+A004275(A065955(n+1))`
-/

namespace A174511.P16124690696048897275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073189 (A154654 n).toNat + A004275 (A065955 (n + 1)).toNat

end

end A174511.P16124690696048897275

/-!
# A174512: G.f. satisfies: A(x) = A(x^2)^2 + x*A(x^2)^3.

The programs for A174512, there is no canonical definition to state claims against.
-/

/-! ## A174512.P13424179362353997375

`A144064(lt[A144064(n+3), A096926(n+1)%4])`
-/

namespace A174512.P13424179362353997375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144064 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A096926 (n + 1)) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144064 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A174512.P13424179362353997375

/-!
# A174514: Partial sums of A048995.

The programs for A174514, there is no canonical definition to state claims against.
-/

/-! ## A174514.P144463712885343618

`∑[A048995(1+n)]`
-/

namespace A174514.P144463712885343618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048995 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174514.P144463712885343618

/-! ## A174514.P15071086001353669639

`∑[A005114(1+n)-1]`
-/

namespace A174514.P15071086001353669639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174514.P15071086001353669639

/-! ## A174514.P10698856852664868896

`A048995(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A174514.P10698856852664868896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A048995 (n + 1) + a (n - 1)

end

end A174514.P10698856852664868896

/-! ## A174514.P15725486989558984327

`A005114(n+1)+a(n-1)-1` with `a(0)=1`
-/

namespace A174514.P15725486989558984327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005114 (n + 1) + (a (n - 1) - 1)

end

end A174514.P15725486989558984327

/-! ## A174514.P1924912648192486178

`∑[record[A048995(A065648(n))]]`
-/

namespace A174514.P1924912648192486178
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048995 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174514.P1924912648192486178

/-! ## A174514.P9225178131675885743

`∑[record[A048995(A117910(n))]]`
-/

namespace A174514.P9225178131675885743
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048995 (A117910 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174514.P9225178131675885743

/-! ## A174514.P7033582289895726904

`∑[record[A048995(A133310(n))]]`
-/

namespace A174514.P7033582289895726904
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048995 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174514.P7033582289895726904

/-! ## A174514.P11848670460373776698

`∑[record[A048995(A263111(n))]]`
-/

namespace A174514.P11848670460373776698
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048995 (A263111 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174514.P11848670460373776698

/-! ## A174514.P16902944075970010489

`A001478(n+1)+∑[A005114(n+1)]`
-/

namespace A174514.P16902944075970010489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174514.P16902944075970010489

/-! ## A174514.P10377939457342399459

`A001489(n+1)+∑[A005114(n+1)]`
-/

namespace A174514.P10377939457342399459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174514.P10377939457342399459

/-!
# A174515: Expansion of g.f. exp( Sum_{n>=1} (2^n+3^n)^2*x^n/n ).

The programs for A174515, the canonical program `A174515.P5868489995045131620` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174515 has offset 0).

The definition of A174515 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174515.P15773436653977484163

`(9^(2+n)-4^(2+n)-5*6^(1+n)*(2+n))/5`
-/

namespace A174515.P15773436653977484163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (2 + n) : ℤ) - (4 ^ (2 + n) : ℤ) - (5 * 6 ^ (1 + n) * (2 + n) : ℤ) : ℚ) / 5

end

end A174515.P15773436653977484163

namespace A174515

/-- `(9^(2+n)-4^(2+n)-5*6^(1+n)*(2+n))/5` -/
def P15773436653977484163.Spec : Prop :=
  ∀ n, P15773436653977484163.a n = (A174515 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15773436653977484163.correct : P15773436653977484163.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A174515] [A174515.P15773436653977484163.a, A174515.P5868489995045131620.a] [A019443, A019443.P1733080711529265469.a]

end A174515

/-! ## A174515.P5868489995045131620

`A019443(n)+6*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174515

/-- `A019443(n)+6*a(n-1)` -/
def P5868489995045131620.Spec : Prop :=
  ∀ n, P5868489995045131620.a n = A174515 n

theorem P5868489995045131620.correct : P5868489995045131620.Spec := by
  intro n
  simp only [A174515]

end A174515

/-!
# A174516: Partial sums of A002896.

The programs for A174516, there is no canonical definition to state claims against.
-/

/-! ## A174516.P5714017425918283606

`∑[A002896(n)]`
-/

namespace A174516.P5714017425918283606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174516.P5714017425918283606

/-! ## A174516.P5487882339640637371

`∑[C(2*n, n)*A002893(n)]`
-/

namespace A174516.P5487882339640637371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℤ) * A002893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174516.P5487882339640637371

/-! ## A174516.P2320465485481320821

`∑[C(2*n, n)*A338934(∑[4*n])]`
-/

namespace A174516.P2320465485481320821
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℤ) * A338934 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174516.P2320465485481320821

/-! ## A174516.P16228349204853510517

`∑[A000984(n)*A002893(n)]`
-/

namespace A174516.P16228349204853510517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n * A002893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174516.P16228349204853510517

/-! ## A174516.P3333146415617782184

`A002896(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A174516.P3333146415617782184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002896 n + a (A023443 n).toNat

end

end A174516.P3333146415617782184

/-! ## A174516.P2962460755113826172

`∑[sqrt(A002894(n))*A002893(n)]`
-/

namespace A174516.P2962460755113826172
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A002894 n : ℝ) * (A002893 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174516.P2962460755113826172

/-! ## A174516.P5404715370354958516

`∑[record[A081668(n)]*A002893(n)]`
-/

namespace A174516.P5404715370354958516
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081668 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * A002893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174516.P5404715370354958516

/-! ## A174516.P14345571494094577325

`∑[A002893(n)*A081668(2*n)]`
-/

namespace A174516.P14345571494094577325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002893 n * A081668 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174516.P14345571494094577325

/-! ## A174516.P13172347358981775922

`∑[A002893(n)*A007318(A046092(n))]`
-/

namespace A174516.P13172347358981775922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002893 n * A007318 (A046092 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174516.P13172347358981775922

/-! ## A174516.P14244354842185129895

`a(n-1)+A001405(A005843(n))*A002893(n)` with `a(0)=1`
-/

namespace A174516.P14244354842185129895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A001405 (A005843 n).toNat * A002893 n

end

end A174516.P14244354842185129895

/-!
# A174517: Partial sums of A077482.

The programs for A174517, there is no canonical definition to state claims against.
-/

/-! ## A174517.P13338549528088573988

`∑[A077482(n+7)]`
-/

namespace A174517.P13338549528088573988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077482 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174517.P13338549528088573988

/-! ## A174517.P1279908227541697647

`A077482(n+7)+a(A023443(n))` with `a(0)=1`
-/

namespace A174517.P1279908227541697647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A077482 (n + 7) + a (A023443 n).toNat

end

end A174517.P1279908227541697647

/-!
# A174518: Sums of two consecutive primes and composite numbers in-between.

The programs for A174518, the canonical program `A174518.P14184656564776018990` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174518 has offset 1).

The definition of A174518 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174518.P14184656564776018990

`∑{#}[A000040(n+2)-A000040(n+1), #+A000040(n+1)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174518

/-- `∑{#}[A000040(n+2)-A000040(n+1), #+A000040(n+1)]` -/
def P14184656564776018990.Spec : Prop :=
  ∀ n, P14184656564776018990.a n = A174518 (n + 1)

theorem P14184656564776018990.correct : P14184656564776018990.Spec := by
  intro n
  simp only [A174518, Nat.add_sub_cancel]

end A174518

/-! ## A174518.P7557133266017401610

`A286901(p?[Δ[n²]])`
-/

namespace A174518.P7557133266017401610
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286901 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A174518.P7557133266017401610

namespace A174518

/-- `A286901(p?[Δ[n²]])` -/
def P7557133266017401610.Spec : Prop :=
  ∀ n, P7557133266017401610.a n = A174518 (n + 1)

end A174518

/-! ## A174518.P9021594602050365878

`A138383(n+1)+p?[xor(1, n)+1]`
-/

namespace A174518.P9021594602050365878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138383 (n + 1) + (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ)

end

end A174518.P9021594602050365878

namespace A174518

/-- `A138383(n+1)+p?[xor(1, n)+1]` -/
def P9021594602050365878.Spec : Prop :=
  ∀ n, P9021594602050365878.a n = A174518 (n + 1)

end A174518

/-! ## A174518.P1400025543835604575

`p?[2*n+1]+Δ[A008837(n+1)]`
-/

namespace A174518.P1400025543835604575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) + (f2 (n + 1) - f2 n)

end

end A174518.P1400025543835604575

namespace A174518

/-- `p?[2*n+1]+Δ[A008837(n+1)]` -/
def P1400025543835604575.Spec : Prop :=
  ∀ n, P1400025543835604575.a n = A174518 (n + 1)

end A174518

/-! ## A174518.P3260427186486066106

`A286900(Δ[A007504(n)])`
-/

namespace A174518.P3260427186486066106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286900 (f1 (n + 1) - f1 n).toNat

end

end A174518.P3260427186486066106

namespace A174518

/-- `A286900(Δ[A007504(n)])` -/
def P3260427186486066106.Spec : Prop :=
  ∀ n, P3260427186486066106.a n = A174518 (n + 1)

end A174518

/-! ## A174518.P802239645565955845

`A054265(n+1)+A001043(n+1)`
-/

namespace A174518.P802239645565955845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054265 (n + 1) + A001043 (n + 1)

end

end A174518.P802239645565955845

namespace A174518

/-- `A054265(n+1)+A001043(n+1)` -/
def P802239645565955845.Spec : Prop :=
  ∀ n, P802239645565955845.a n = A174518 (n + 1)

end A174518

/-! ## A174518.P7043680703922322105

`A138383(n+1)+A000040(n+1)`
-/

namespace A174518.P7043680703922322105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138383 (n + 1) + A000040 (n + 1)

end

end A174518.P7043680703922322105

namespace A174518

/-- `A138383(n+1)+A000040(n+1)` -/
def P7043680703922322105.Spec : Prop :=
  ∀ n, P7043680703922322105.a n = A174518 (n + 1)

end A174518

/-! ## A174518.P10757195947982135079

`A069482(n+1)-A054265(n+1)`
-/

namespace A174518.P10757195947982135079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069482 (n + 1) - A054265 (n + 1)

end

end A174518.P10757195947982135079

namespace A174518

/-- `A069482(n+1)-A054265(n+1)` -/
def P10757195947982135079.Spec : Prop :=
  ∀ n, P10757195947982135079.a n = A174518 (n + 1)

end A174518

/-! ## A174518.P7260845420440453812

`A144519(n+1)-A008837(n+1)`
-/

namespace A174518.P7260845420440453812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144519 (n + 1) - A008837 (n + 1)

end

end A174518.P7260845420440453812

namespace A174518

/-- `A144519(n+1)-A008837(n+1)` -/
def P7260845420440453812.Spec : Prop :=
  ∀ n, P7260845420440453812.a n = A174518 (n + 1)

end A174518

/-! ## A174518.P9051879892999767885

`A371201(n+1)+A000040(n+2)`
-/

namespace A174518.P9051879892999767885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371201 (n + 1) + A000040 (n + 2)

end

end A174518.P9051879892999767885

namespace A174518

/-- `A371201(n+1)+A000040(n+2)` -/
def P9051879892999767885.Spec : Prop :=
  ∀ n, P9051879892999767885.a n = A174518 (n + 1)

end A174518

/-!
# A174519: Sum of 3 consecutive primes and of all composite numbers in-between.

The programs for A174519, there is no canonical definition to state claims against.
-/

/-! ## A174519.P17689017918496280557

`A174520(n+1)+A034961(n+1)`
-/

namespace A174519.P17689017918496280557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174520 (n + 1) + A034961 (n + 1)

end

end A174519.P17689017918496280557

/-! ## A174519.P6984435960686808807

`A174518(n+1)+A138383(n+2)`
-/

namespace A174519.P6984435960686808807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174518 (n + 1) + A138383 (n + 2)

end

end A174519.P6984435960686808807

/-! ## A174519.P13374079834236988215

`A144519(n+2)-A008837(n+1)`
-/

namespace A174519.P13374079834236988215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144519 (n + 2) - A008837 (n + 1)

end

end A174519.P13374079834236988215

/-! ## A174519.P1989125108887723013

`A034953(n+3)-A008837(n+1)`
-/

namespace A174519.P1989125108887723013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034953 (n + 3) - A008837 (n + 1)

end

end A174519.P1989125108887723013

/-! ## A174519.P12795291621741249922

`A147846(2*n+5)-A008837(n+1)`
-/

namespace A174519.P12795291621741249922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147846 (2 * n + 5) - A008837 (n + 1)

end

end A174519.P12795291621741249922

/-!
# A174520: Sum of all composite numbers in-between prime numbers p(n) and p(n+2).

The programs for A174520, the canonical program `A174520.P16860900759774181259` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174520 has offset 1).

The definition of A174520 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174520.P17102351419337936577

`A054265(1+n)+A054265(n+2)`
-/

namespace A174520.P17102351419337936577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054265 (1 + n) + A054265 (n + 2)

end

end A174520.P17102351419337936577

namespace A174520

/-- `A054265(1+n)+A054265(n+2)` -/
def P17102351419337936577.Spec : Prop :=
  ∀ n, P17102351419337936577.a n = A174520 (n + 1)

end A174520

/-! ## A174520.P3617316099527648996

`A371201(n+2)+A060325(n+2)`
-/

namespace A174520.P3617316099527648996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371201 (n + 2) + A060325 (n + 2)

end

end A174520.P3617316099527648996

namespace A174520

/-- `A371201(n+2)+A060325(n+2)` -/
def P3617316099527648996.Spec : Prop :=
  ∀ n, P3617316099527648996.a n = A174520 (n + 1)

end A174520

/-! ## A174520.P16860900759774181259

`A045717(n+3)-A045717(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A174520

/-- `A045717(n+3)-A045717(n+1)` -/
def P16860900759774181259.Spec : Prop :=
  ∀ n, P16860900759774181259.a n = A174520 (n + 1)

theorem P16860900759774181259.correct : P16860900759774181259.Spec := by
  intro n
  simp only [A174520, Nat.add_sub_cancel]

end A174520

/-! ## A174520.P2234054945605495138

`A079725(n+3)-A079725(n+1)`
-/

namespace A174520.P2234054945605495138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079725 (n + 3) - A079725 (n + 1)

end

end A174520.P2234054945605495138

namespace A174520

/-- `A079725(n+3)-A079725(n+1)` -/
def P2234054945605495138.Spec : Prop :=
  ∀ n, P2234054945605495138.a n = A174520 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2234054945605495138.correct : P2234054945605495138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174520] [A174520.P2234054945605495138.a, A174520.P16860900759774181259.a] [A045717, A045717.P14974844081395038994.f1, A045717.P14974844081395038994.a, A079725, A079725.P10248526912911121059.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A034953, A034953.P12568728140146877898.a, A000217, A000217.P10269402890581615239.a]

end A174520

/-! ## A174520.P5075522424089246890

`A162153(n+1)+Δ[A034953(n+1)]`
-/

namespace A174520.P5075522424089246890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034953 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162153 (n + 1) + (f1 (n + 1) - f1 n)

end

end A174520.P5075522424089246890

namespace A174520

/-- `A162153(n+1)+Δ[A034953(n+1)]` -/
def P5075522424089246890.Spec : Prop :=
  ∀ n, P5075522424089246890.a n = A174520 (n + 1)

end A174520

/-! ## A174520.P9791409355651297151

`Δ[A045717(n+1)+A045717(n+2)]`
-/

namespace A174520.P9791409355651297151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045717 (n + 1) + A045717 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174520.P9791409355651297151

namespace A174520

/-- `Δ[A045717(n+1)+A045717(n+2)]` -/
def P9791409355651297151.Spec : Prop :=
  ∀ n, P9791409355651297151.a n = A174520 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9791409355651297151.correct : P9791409355651297151.Spec := by
  intro n
  simp only [A174520, Nat.add_sub_cancel, A174520.P9791409355651297151.f1, A174520.P9791409355651297151.a, A174520.P16860900759774181259.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A174520

/-! ## A174520.P12230381979049176282

`A060325(n+2)+Δ[A008837(n+2)]`
-/

namespace A174520.P12230381979049176282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060325 (n + 2) + (f1 (n + 1) - f1 n)

end

end A174520.P12230381979049176282

namespace A174520

/-- `A060325(n+2)+Δ[A008837(n+2)]` -/
def P12230381979049176282.Spec : Prop :=
  ∀ n, P12230381979049176282.a n = A174520 (n + 1)

end A174520

/-! ## A174520.P11818185770910118273

`A162153(n+1)+Δ[A000124(A000040(n+1))]`
-/

namespace A174520.P11818185770910118273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162153 (n + 1) + (f1 (n + 1) - f1 n)

end

end A174520.P11818185770910118273

namespace A174520

/-- `A162153(n+1)+Δ[A000124(A000040(n+1))]` -/
def P11818185770910118273.Spec : Prop :=
  ∀ n, P11818185770910118273.a n = A174520 (n + 1)

end A174520

/-! ## A174520.P3366072919950480509

`A008837(n+3)-A001043(n+1)-A008837(n+1)`
-/

namespace A174520.P3366072919950480509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 3) - A001043 (n + 1) - A008837 (n + 1)

end

end A174520.P3366072919950480509

namespace A174520

/-- `A008837(n+3)-A001043(n+1)-A008837(n+1)` -/
def P3366072919950480509.Spec : Prop :=
  ∀ n, P3366072919950480509.a n = A174520 (n + 1)

end A174520

/-! ## A174520.P6557719283522002740

`Δ[∑{p}[A006094(n+1), A101203(#)]]`
-/

namespace A174520.P6557719283522002740
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, A101203 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174520.P6557719283522002740

namespace A174520

/-- `Δ[∑{p}[A006094(n+1), A101203(#)]]` -/
def P6557719283522002740.Spec : Prop :=
  ∀ n, P6557719283522002740.a n = A174520 (n + 1)

end A174520

/-!
# A174521: Primes that are the sum of all composite numbers in-between prime numbers p(n) and p(n+2).

The programs for A174521, the canonical program `A174521.P15415351291785473139` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174521 has offset 1).

The definition of A174521 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 176 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174521.P17418938577459693552

`p?[A054265(n+2)+A054265(n+1)]`
-/

namespace A174521.P17418938577459693552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054265 (n + 2) + A054265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174521.P17418938577459693552

namespace A174521

/-- `p?[A054265(n+2)+A054265(n+1)]` -/
def P17418938577459693552.Spec : Prop :=
  ∀ n, P17418938577459693552.a n = A174521 (n + 1)

end A174521

/-! ## A174521.P15415351291785473139

`p?[A045717(n+3)-A045717(n+1)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A174521

/-- `p?[A045717(n+3)-A045717(n+1)]` -/
def P15415351291785473139.Spec : Prop :=
  ∀ n, P15415351291785473139.a n = A174521 (n + 1)

theorem P15415351291785473139.correct : P15415351291785473139.Spec := by
  intro n
  simp only [A174521, Nat.add_sub_cancel]

end A174521

/-! ## A174521.P12767714739960740257

`p?[A008837(n+3)-A001043(n+1)-A008837(n+1)]`
-/

namespace A174521.P12767714739960740257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 3) - A001043 (n + 1) - A008837 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174521.P12767714739960740257

namespace A174521

/-- `p?[A008837(n+3)-A001043(n+1)-A008837(n+1)]` -/
def P12767714739960740257.Spec : Prop :=
  ∀ n, P12767714739960740257.a n = A174521 (n + 1)

end A174521

/-! ## A174521.P13777857534545930022

`p?[A034953(n+3)-A008837(n+1)-A034961(n+1)]`
-/

namespace A174521.P13777857534545930022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034953 (n + 3) - A008837 (n + 1) - A034961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174521.P13777857534545930022

namespace A174521

/-- `p?[A034953(n+3)-A008837(n+1)-A034961(n+1)]` -/
def P13777857534545930022.Spec : Prop :=
  ∀ n, P13777857534545930022.a n = A174521 (n + 1)

end A174521

/-! ## A174521.P14975775206618790800

`p?[A008837(n+3)-(A034953(n+1)+A008578(n+3))]`
-/

namespace A174521.P14975775206618790800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 3) - (A034953 (n + 1) + A008578 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174521.P14975775206618790800

namespace A174521

/-- `p?[A008837(n+3)-(A034953(n+1)+A008578(n+3))]` -/
def P14975775206618790800.Spec : Prop :=
  ∀ n, P14975775206618790800.a n = A174521 (n + 1)

end A174521

/-! ## A174521.P11263870811041219081

`p?[A174520(n+1)]`
-/

namespace A174521.P11263870811041219081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174521.P11263870811041219081

namespace A174521

/-- `p?[A174520(n+1)]` -/
def P11263870811041219081.Spec : Prop :=
  ∀ n, P11263870811041219081.a n = A174521 (n + 1)

end A174521

/-!
# A174522: Expansion of 1/(1 - x - x^4 + x^6).

The programs for A174522, the canonical program `A174522.P13546930335532265165` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174522 has offset 0).

The definition of A174522 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^4+x^6))` (program `A174522.P13546930335532265165`, by `A174522.P13546930335532265165.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174522.P13546930335532265165

`ogf(1/(1-x-x^4+x^6))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174522

/-- `ogf(1/(1-x-x^4+x^6))` -/
def P13546930335532265165.Spec : Prop :=
  ∀ n, P13546930335532265165.a n = A174522 n

theorem P13546930335532265165.correct : P13546930335532265165.Spec := by
  intro n
  simp only [A174522]

end A174522

/-! ## A174522.P10684410669137190289

`∑[a(n-4)+a(n-5)]` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=1`
-/

namespace A174522.P10684410669137190289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 0, 1] fun n f1 =>
  f1 (n - 4) + f1 (n - 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174522.P10684410669137190289

namespace A174522

/-- `∑[a(n-4)+a(n-5)]` -/
def P10684410669137190289.Spec : Prop :=
  ∀ n, (P10684410669137190289.a n : ℤ) = A174522 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10684410669137190289.correct : P10684410669137190289.Spec := by
  sequence_tactic Tactics.keepers_merged [A174522] [A174522.P10684410669137190289.f1, A174522.P10684410669137190289.a, A174522.P13546930335532265165.a] []

end A174522

/-! ## A174522.P606888985135619822

`a(n-4)+a(n-5)+1` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2`
-/

namespace A174522.P606888985135619822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 2] fun n a =>
  a (n - 4) + (a (n - 5) + 1)

end

end A174522.P606888985135619822

namespace A174522

/-- `a(n-4)+a(n-5)+1` -/
def P606888985135619822.Spec : Prop :=
  ∀ n, (P606888985135619822.a n : ℤ) = A174522 n

/-- Found by the tactic `generating_function`. -/
theorem P606888985135619822.correct : P606888985135619822.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174522, Nat.add_sub_cancel, A174522.P606888985135619822.a, A174522.P13546930335532265165.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174522

/-! ## A174522.P14420148733816296937

`∑[A017827(n)]`
-/

namespace A174522.P14420148733816296937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017827 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174522.P14420148733816296937

namespace A174522

/-- `∑[A017827(n)]` -/
def P14420148733816296937.Spec : Prop :=
  ∀ n, P14420148733816296937.a n = A174522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14420148733816296937.correct : P14420148733816296937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174522] [A174522.P14420148733816296937.f1, A174522.P14420148733816296937.a, A174522.P13546930335532265165.a] [A017827, A017827.P16570646416445995920.a]

end A174522

/-! ## A174522.P14049351681059861829

`∑[A127839(n+6)]`
-/

namespace A174522.P14049351681059861829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127839 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174522.P14049351681059861829

namespace A174522

/-- `∑[A127839(n+6)]` -/
def P14049351681059861829.Spec : Prop :=
  ∀ n, P14049351681059861829.a n = A174522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14049351681059861829.correct : P14049351681059861829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174522] [A174522.P14049351681059861829.f1, A174522.P14049351681059861829.a, A174522.P13546930335532265165.a] [A127839, A127839.P15318313136610786691.a]

end A174522

/-! ## A174522.P95077242715938273

`A103372(n+6)-1`
-/

namespace A174522.P95077242715938273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103372 (n + 6) - 1

end

end A174522.P95077242715938273

namespace A174522

/-- `A103372(n+6)-1` -/
def P95077242715938273.Spec : Prop :=
  ∀ n, P95077242715938273.a n = A174522 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P95077242715938273.correct : P95077242715938273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174522] [A174522.P95077242715938273.a, A174522.P13546930335532265165.a] [A103372, A103372.P15102452209428766929.a]

end A174522

/-! ## A174522.P10210383490072882597

`∑[abs(Δ[A103372(n+5)])]`
-/

namespace A174522.P10210383490072882597
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103372 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174522.P10210383490072882597

namespace A174522

/-- `∑[abs(Δ[A103372(n+5)])]` -/
def P10210383490072882597.Spec : Prop :=
  ∀ n, P10210383490072882597.a n = A174522 n

end A174522

/-!
# A174523: Triangle T(n,1) = A117989(n+1) in the first column and recursively T(n,k) = 2*T(n-1,k-1).

The programs for A174523, there is no canonical definition to state claims against.
-/

/-! ## A174523.P10775584071895427833

`A059268(n)*A218572(A025581(n))`
-/

namespace A174523.P10775584071895427833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A218572 ((A025581 n).toNat + 11)

end

end A174523.P10775584071895427833

/-! ## A174523.P17188101562336574106

`A000079(A002262(n))*A218572(A025581(n))`
-/

namespace A174523.P17188101562336574106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A218572 ((A025581 n).toNat + 11)

end

end A174523.P17188101562336574106

/-! ## A174523.P11100802836058803330

`2^(n-C(∑[char[∑[n]]], 2))*A194917(3^(C(comp[∑[n]]-n, 2)-(n+1)))`
-/

namespace A174523.P11100802836058803330
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) : ℤ) * (A194917 (SequenceMachineLib.roundAway ((3 : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ) : ℤ))).toNat : ℚ)

end

end A174523.P11100802836058803330

/-!
# A174524: The total number of factors in unordered factorizations of A025487(n).

The programs for A174524, there is no canonical definition to state claims against.
-/

/-! ## A174524.P10383382180072083942

`A066637(A025487(n+1))`
-/

namespace A174524.P10383382180072083942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066637 (A025487 (n + 1)).toNat

end

end A174524.P10383382180072083942

/-!
# A174525: Bases N in which ab and ba are different squares, for some a and b.

The programs for A174525, there is no canonical definition to state claims against.
-/

/-! ## A174525.P9874748398826712841

`A356842(∑[A185037(3*n+1)+1])`
-/

namespace A174525.P9874748398826712841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185037 (3 * n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356842 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A174525.P9874748398826712841

/-! ## A174525.P6106896497848689641

`A055096(n+3)-A267635(A000389(2*n+1))`
-/

namespace A174525.P6106896497848689641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055096 (n + 3) - A267635 (A000389 (2 * n + 1)).toNat

end

end A174525.P6106896497848689641

/-!
# A174526: Triangle t(n,m) = 2*A022166(n,m)-binomial(n,m), read by rows, 0<=m<=n.

The programs for A174526, the canonical program `A174526.P12350979069020580248` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174526 has offset 0).

The definition of A174526 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022166, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A174526.P12350979069020580248

`2*A022166(C(row(n)+1, 2)+col(n))-C(row(n), col(n))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A174526

/-- `2*A022166(C(row(n)+1, 2)+col(n))-C(row(n), col(n))` -/
def P12350979069020580248.Spec : Prop :=
  ∀ n, P12350979069020580248.a n = A174526 n

theorem P12350979069020580248.correct : P12350979069020580248.Spec := by
  intro n
  simp only [A174526]

end A174526

/-! ## A174526.P3903936680407996452

`A022166(n)+A176420(n)-1`
-/

namespace A174526.P3903936680407996452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (A176420 n - 1)

end

end A174526.P3903936680407996452

namespace A174526

/-- `A022166(n)+A176420(n)-1` -/
def P3903936680407996452.Spec : Prop :=
  ∀ n, P3903936680407996452.a n = A174526 n

end A174526

/-! ## A174526.P7485552326043979706

`2*A022166(n)-A007318(n)`
-/

namespace A174526.P7485552326043979706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022166 n - A007318 n

end

end A174526.P7485552326043979706

namespace A174526

/-- `2*A022166(n)-A007318(n)` -/
def P7485552326043979706.Spec : Prop :=
  ∀ n, P7485552326043979706.a n = A174526 n

end A174526

/-! ## A174526.P12152162034853624084

`2*A022166(n)-abs(A117440(n))`
-/

namespace A174526.P12152162034853624084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022166 n - |A117440 n|

end

end A174526.P12152162034853624084

namespace A174526

/-- `2*A022166(n)-abs(A117440(n))` -/
def P12152162034853624084.Spec : Prop :=
  ∀ n, P12152162034853624084.a n = A174526 n

end A174526

/-! ## A174526.P17649194019689883477

`2*A022166(n)-abs(A130595(n))`
-/

namespace A174526.P17649194019689883477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022166 n - |A130595 n|

end

end A174526.P17649194019689883477

namespace A174526

/-- `2*A022166(n)-abs(A130595(n))` -/
def P17649194019689883477.Spec : Prop :=
  ∀ n, P17649194019689883477.a n = A174526 n

end A174526

/-! ## A174526.P1006665914030635358

`2*A022166(n)-sqrt(A008459(n))`
-/

namespace A174526.P1006665914030635358
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * A022166 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A174526.P1006665914030635358

namespace A174526

/-- `2*A022166(n)-sqrt(A008459(n))` -/
def P1006665914030635358.Spec : Prop :=
  ∀ n, P1006665914030635358.a n = (A174526 n : ℝ)

end A174526

/-! ## A174526.P15389776662727383176

`2*A022166(n)-Δ[A102363(n)]`
-/

namespace A174526.P15389776662727383176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022166 n - (f1 (n + 1) - f1 n)

end

end A174526.P15389776662727383176

namespace A174526

/-- `2*A022166(n)-Δ[A102363(n)]` -/
def P15389776662727383176.Spec : Prop :=
  ∀ n, P15389776662727383176.a n = A174526 n

end A174526

/-! ## A174526.P7815959218725285036

`A007318(n)-2*(1-A176420(n))`
-/

namespace A174526.P7815959218725285036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - 2 * (1 - A176420 n)

end

end A174526.P7815959218725285036

namespace A174526

/-- `A007318(n)-2*(1-A176420(n))` -/
def P7815959218725285036.Spec : Prop :=
  ∀ n, P7815959218725285036.a n = A174526 n

end A174526

/-! ## A174526.P5094155139885325856

`2*A022166(n)-A008480(A036561(n))`
-/

namespace A174526.P5094155139885325856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022166 n - A008480 (A036561 n).toNat

end

end A174526.P5094155139885325856

namespace A174526

/-- `2*A022166(n)-A008480(A036561(n))` -/
def P5094155139885325856.Spec : Prop :=
  ∀ n, P5094155139885325856.a n = A174526 n

end A174526

/-! ## A174526.P12915378622563493918

`2*A022166(n)-A008619(A109128(n))`
-/

namespace A174526.P12915378622563493918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022166 n - A008619 (A109128 n).toNat

end

end A174526.P12915378622563493918

namespace A174526

/-- `2*A022166(n)-A008619(A109128(n))` -/
def P12915378622563493918.Spec : Prop :=
  ∀ n, P12915378622563493918.a n = A174526 n

end A174526

/-!
# A174527: Triangle T(n,m) = 2*A022167(n,m) - binomial(n, m), 0 <= m <= n, read by rows.

The programs for A174527, the canonical program `A174527.P12771011255235992420` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174527 has offset 0).

The definition of A174527 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022167, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A174527.P12771011255235992420

`2*A022167(C(row(n)+1, 2)+col(n))-C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174527

/-- `2*A022167(C(row(n)+1, 2)+col(n))-C(row(n), col(n))` -/
def P12771011255235992420.Spec : Prop :=
  ∀ n, P12771011255235992420.a n = A174527 n

theorem P12771011255235992420.correct : P12771011255235992420.Spec := by
  intro n
  simp only [A174527]

end A174527

/-! ## A174527.P12653886323773693845

`A022167(n)+A176421(n)-1`
-/

namespace A174527.P12653886323773693845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n + (A176421 n - 1)

end

end A174527.P12653886323773693845

namespace A174527

/-- `A022167(n)+A176421(n)-1` -/
def P12653886323773693845.Spec : Prop :=
  ∀ n, P12653886323773693845.a n = A174527 n

end A174527

/-! ## A174527.P13172940157930059710

`2*A022167(n)-A007318(n)`
-/

namespace A174527.P13172940157930059710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022167 n - A007318 n

end

end A174527.P13172940157930059710

namespace A174527

/-- `2*A022167(n)-A007318(n)` -/
def P13172940157930059710.Spec : Prop :=
  ∀ n, P13172940157930059710.a n = A174527 n

end A174527

/-! ## A174527.P8605596911149405162

`2*A022167(n)-abs(A130595(n))`
-/

namespace A174527.P8605596911149405162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022167 n - |A130595 n|

end

end A174527.P8605596911149405162

namespace A174527

/-- `2*A022167(n)-abs(A130595(n))` -/
def P8605596911149405162.Spec : Prop :=
  ∀ n, P8605596911149405162.a n = A174527 n

end A174527

/-! ## A174527.P9782097901222822275

`2*A022167(n)-sqrt(A008459(n))`
-/

namespace A174527.P9782097901222822275
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * A022167 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A174527.P9782097901222822275

namespace A174527

/-- `2*A022167(n)-sqrt(A008459(n))` -/
def P9782097901222822275.Spec : Prop :=
  ∀ n, P9782097901222822275.a n = (A174527 n : ℝ)

end A174527

/-!
# A174528: Triangle T(n,m) = 2*A022168(n,m) - binomial(n, m), 0 <= m <= n, read by rows.

The programs for A174528, the canonical program `A174528.P3251683887779713222` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174528 has offset 0).

The definition of A174528 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022168, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A174528.P3251683887779713222

`2*A022168(C(row(n)+1, 2)+col(n))-C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174528

/-- `2*A022168(C(row(n)+1, 2)+col(n))-C(row(n), col(n))` -/
def P3251683887779713222.Spec : Prop :=
  ∀ n, P3251683887779713222.a n = A174528 n

theorem P3251683887779713222.correct : P3251683887779713222.Spec := by
  intro n
  simp only [A174528]

end A174528

/-! ## A174528.P16772058501362173284

`A022168(n)+A176422(n)-1`
-/

namespace A174528.P16772058501362173284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n + (A176422 n - 1)

end

end A174528.P16772058501362173284

namespace A174528

/-- `A022168(n)+A176422(n)-1` -/
def P16772058501362173284.Spec : Prop :=
  ∀ n, P16772058501362173284.a n = A174528 n

end A174528

/-! ## A174528.P16483912330028342782

`2*A022168(n)-A007318(n)`
-/

namespace A174528.P16483912330028342782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022168 n - A007318 n

end

end A174528.P16483912330028342782

namespace A174528

/-- `2*A022168(n)-A007318(n)` -/
def P16483912330028342782.Spec : Prop :=
  ∀ n, P16483912330028342782.a n = A174528 n

end A174528

/-! ## A174528.P12314381655579380097

`2*A022168(n)-abs(A108086(n))`
-/

namespace A174528.P12314381655579380097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022168 n - |A108086 n|

end

end A174528.P12314381655579380097

namespace A174528

/-- `2*A022168(n)-abs(A108086(n))` -/
def P12314381655579380097.Spec : Prop :=
  ∀ n, P12314381655579380097.a n = A174528 n

end A174528

/-! ## A174528.P7403388569646374833

`2*A022168(n)-sqrt(A008459(n))`
-/

namespace A174528.P7403388569646374833
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * A022168 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A174528.P7403388569646374833

namespace A174528

/-- `2*A022168(n)-sqrt(A008459(n))` -/
def P7403388569646374833.Spec : Prop :=
  ∀ n, P7403388569646374833.a n = (A174528 n : ℝ)

end A174528

/-! ## A174528.P11903623902794557633

`2*A022168(n)-Δ[A102363(n)]`
-/

namespace A174528.P11903623902794557633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022168 n - (f1 (n + 1) - f1 n)

end

end A174528.P11903623902794557633

namespace A174528

/-- `2*A022168(n)-Δ[A102363(n)]` -/
def P11903623902794557633.Spec : Prop :=
  ∀ n, P11903623902794557633.a n = A174528 n

end A174528

/-!
# A174529: a(3n) = a(3n-1)+a(3n-2), a(3n+1) = a(3n)*a(3n-1), a(3n+2) = a(3n+1)/a(3n).

The programs for A174529, the canonical program `A174529.P7917916598914796450` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174529 has offset 1).

The definition of A174529 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174529.P7917916598914796450

`6*a(n-3)-5*a(n-6)` with `a(0)=3, a(1)=5, a(2)=8, a(3)=40, a(4)=5, a(5)=45`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174529

/-- `6*a(n-3)-5*a(n-6)` -/
def P7917916598914796450.Spec : Prop :=
  ∀ n, P7917916598914796450.a n = A174529 (n + 1)

theorem P7917916598914796450.correct : P7917916598914796450.Spec := by
  intro n
  simp only [A174529, Nat.add_sub_cancel]

end A174529

/-! ## A174529.P5640632158625617503

`ogf((3+5x+8x^2+22x^3-25x^4-3x^5)/(1-6x^3+5x^6))`
-/

namespace A174529.P5640632158625617503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 5, 8, 22, -25, -3] [1, 0, 0, -6, 0, 0, 5] n

end

end A174529.P5640632158625617503

namespace A174529

/-- `ogf((3+5x+8x^2+22x^3-25x^4-3x^5)/(1-6x^3+5x^6))` -/
def P5640632158625617503.Spec : Prop :=
  ∀ n, P5640632158625617503.a n = A174529 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5640632158625617503.correct : P5640632158625617503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174529, Nat.add_sub_cancel, A174529.P5640632158625617503.a, A174529.P7917916598914796450.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174529

/-!
# A174530: Numerators of the second row of the Akiyama-Tanigawa table for the sequence 1/n!.

The programs for A174530, there is no canonical definition to state claims against.
-/

/-! ## A174530.P242324465912820654

`A165795(A347553(n+3))*A257088(A014973(n+1))`
-/

namespace A174530.P242324465912820654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165795 (A347553 (n + 3)).toNat * A257088 (A014973 (n + 1)).toNat

end

end A174530.P242324465912820654

/-! ## A174530.P11820479382161101748

`A014973(n+1)+A002448(A203175(n+1))`
-/

namespace A174530.P11820479382161101748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014973 (n + 1) + A002448 (A203175 (n + 1)).toNat

end

end A174530.P11820479382161101748

/-! ## A174530.P2950778625632247156

`A082564(A282259(n))+A014973(n+1)`
-/

namespace A174530.P2950778625632247156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082564 (A282259 n).toNat + A014973 (n + 1)

end

end A174530.P2950778625632247156

/-!
# A174532: Expansion of x^5/((1-x)*(1+x-x^5)).

The programs for A174532, the canonical program `A174532.P1300356688993745760` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174532 has offset 0).

The definition of A174532 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x^5/(1-x^2-x^5+x^6))` (program `A174532.P1300356688993745760`, by `A174532.P1300356688993745760.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174532.P1300356688993745760

`ogf(x^5/(1-x^2-x^5+x^6))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174532

/-- `ogf(x^5/(1-x^2-x^5+x^6))` -/
def P1300356688993745760.Spec : Prop :=
  ∀ n, P1300356688993745760.a n = A174532 n

theorem P1300356688993745760.correct : P1300356688993745760.Spec := by
  intro n
  simp only [A174532]

end A174532

/-! ## A174532.P13235438017624341785

`1-a(n-1)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A174532.P13235438017624341785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0] fun n a =>
  1 - a (n - 1) + a (n - 5)

end

end A174532.P13235438017624341785

namespace A174532

/-- `1-a(n-1)+a(n-5)` -/
def P13235438017624341785.Spec : Prop :=
  ∀ n, P13235438017624341785.a n = A174532 n

/-- Found by the tactic `generating_function`. -/
theorem P13235438017624341785.correct : P13235438017624341785.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174532, Nat.add_sub_cancel, A174532.P13235438017624341785.a, A174532.P1300356688993745760.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174532

/-! ## A174532.P121684582237483875

`1-(a(n-1)-a(n-5))` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A174532.P121684582237483875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0] fun n a =>
  1 - (a (n - 1) - a (n - 5))

end

end A174532.P121684582237483875

namespace A174532

/-- `1-(a(n-1)-a(n-5))` -/
def P121684582237483875.Spec : Prop :=
  ∀ n, P121684582237483875.a n = A174532 n

/-- Found by the tactic `generating_function`. -/
theorem P121684582237483875.correct : P121684582237483875.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174532, Nat.add_sub_cancel, A174532.P121684582237483875.a, A174532.P1300356688993745760.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174532

/-! ## A174532.P3771376374279497387

`A365658(n+1)-A051731(A035342(n+1))`
-/

namespace A174532.P3771376374279497387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365658 (n + 1) - A051731 (A035342 (n + 1)).toNat

end

end A174532.P3771376374279497387

namespace A174532

/-- `A365658(n+1)-A051731(A035342(n+1))` -/
def P3771376374279497387.Spec : Prop :=
  ∀ n, P3771376374279497387.a n = A174532 n

end A174532

/-!
# A174533: Almost practical numbers.

The programs for A174533, there is no canonical definition to state claims against.
-/

/-! ## A174533.P18377901936897372494

`∪[A174534(n+1), A174535(n+1)]`
-/

namespace A174533.P18377901936897372494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174534 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A174533.P18377901936897372494

/-!
# A174534: Even almost practical numbers.

The programs for A174534, there is no canonical definition to state claims against.
-/

/-! ## A174534.P4983270856876417574

`filter[A174533(1+n), A217586(#)]`
-/

namespace A174534.P4983270856876417574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A217586 (f1 j).toNat = 1) n)

end

end A174534.P4983270856876417574

/-! ## A174534.P13504158532016614724

`∩[A174533(n+1), A237719(n+1)]`
-/

namespace A174534.P13504158532016614724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237719 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174534.P13504158532016614724

/-! ## A174534.P17355113790463418725

`record[A106610(A174533(n+1))]`
-/

namespace A174534.P17355113790463418725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106610 (A174533 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174534.P17355113790463418725

/-! ## A174534.P10782599338715172794

`filter[A174533(n+1), A011655(#)]`
-/

namespace A174534.P10782599338715172794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011655 (f1 j).toNat = 1) n)

end

end A174534.P10782599338715172794

/-! ## A174534.P3211080239694612106

`filter[A174533(n+1), A059841(#)]`
-/

namespace A174534.P3211080239694612106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A174534.P3211080239694612106

/-!
# A174535: Odd almost practical numbers.

The programs for A174535, there is no canonical definition to state claims against.
-/

/-! ## A174535.P7135558368928555259

`∩[A005231(n+1), A174533(n+1)]`
-/

namespace A174535.P7135558368928555259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P7135558368928555259

/-! ## A174535.P17768663513350596684

`∩[A174533(n+1), A174830(n+1)]`
-/

namespace A174535.P17768663513350596684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174830 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P17768663513350596684

/-! ## A174535.P3556191833901171778

`∩[A174533(n+1), A294576(n+1)]`
-/

namespace A174535.P3556191833901171778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294576 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P3556191833901171778

/-! ## A174535.P4488786057045514621

`∩[A036798(n+1), A174533(n+1)]`
-/

namespace A174535.P4488786057045514621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036798 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P4488786057045514621

/-! ## A174535.P5995710345964209655

`∩[A119434(n+1), A174533(n+1)]`
-/

namespace A174535.P5995710345964209655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119434 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P5995710345964209655

/-! ## A174535.P3556021659861299088

`∩[A174533(n+1), A392653(n+1)]`
-/

namespace A174535.P3556021659861299088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P3556021659861299088

/-! ## A174535.P13367366885053881137

`∩[A068355(n+1), A174533(n+1)]`
-/

namespace A174535.P13367366885053881137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068355 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P13367366885053881137

/-! ## A174535.P1047843152830627431

`∩[A174533(n+1), A378885(n+1)]`
-/

namespace A174535.P1047843152830627431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P1047843152830627431

/-! ## A174535.P483576682381800900

`∩[A072703(2*n+1)+A072703(2*(n+1)), A174533(n+2)]`
-/

namespace A174535.P483576682381800900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072703 (2 * n + 1) + A072703 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174535.P483576682381800900

/-! ## A174535.P2461249123674766318

`filter[A174533(n+1), A379952(#)]`
-/

namespace A174535.P2461249123674766318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379952 (f1 j).toNat = 1) n)

end

end A174535.P2461249123674766318

/-! ## A174535.P5980661923368355452

`filter[A174533(n+1), A035263(#)]`
-/

namespace A174535.P5980661923368355452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035263 (f1 j).toNat = 1) n)

end

end A174535.P5980661923368355452

/-!
# A174536: Partial sums of A040082.

The programs for A174536, there is no canonical definition to state claims against.
-/

/-! ## A174536.P16795231011554565086

`∑[A040082(1+n)]`
-/

namespace A174536.P16795231011554565086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040082 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174536.P16795231011554565086

/-! ## A174536.P1474142001093968039

`∑[A162544(∑[n+1])]`
-/

namespace A174536.P1474142001093968039
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162544 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174536.P1474142001093968039

/-! ## A174536.P14169008513707257746

`A040082(n+1)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A174536.P14169008513707257746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A040082 (n + 1) + a (n - 1)

end

end A174536.P14169008513707257746

/-! ## A174536.P12386135667796247454

`∑[A162545(∑[n+1])]`
-/

namespace A174536.P12386135667796247454
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162545 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174536.P12386135667796247454

/-!
# A174537: Partial sums of A000372.

The programs for A174537, there is no canonical definition to state claims against.
-/

/-! ## A174537.P9391494598065939903

`∑[A000372(n)]`
-/

namespace A174537.P9391494598065939903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000372 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174537.P9391494598065939903

/-! ## A174537.P15205910241080750039

`∑[1+A014466(n)]`
-/

namespace A174537.P15205910241080750039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A014466 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174537.P15205910241080750039

/-! ## A174537.P268722265009956366

`∑[2+A007153(n)]`
-/

namespace A174537.P268722265009956366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A007153 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174537.P268722265009956366

/-! ## A174537.P1550760393093034041

`∑[∑{#}[n-1, C(n, #+1)*A006126(#+1)]+2]`
-/

namespace A174537.P1550760393093034041
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, (Nat.choose n (k + 1) : ℤ) * A006126 (k + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174537.P1550760393093034041

/-!
# A174538: The smallest k such that the number of steps in the n Collatz sequences starting at k+i, i=0..n-1, is always prime.

The programs for A174538, there is no canonical definition to state claims against.
-/

/-! ## A174538.P14623355766267771872

`3*A237595((n+2)!)`
-/

namespace A174538.P14623355766267771872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A237595 (Nat.factorial (n + 2))

end

end A174538.P14623355766267771872

/-!
# A174539: Starting numbers n such that the number of halving and tripling steps to reach 1 under the Collatz 3x+1 map is a perfect square.

The programs for A174539, there is no canonical definition to state claims against.
-/

/-! ## A174539.P13804290635478447878

`record[A010052(A006577(n+1))*(n+1)]`
-/

namespace A174539.P13804290635478447878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A006577 (n + 1)).toNat * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174539.P13804290635478447878

/-! ## A174539.P3633971743407310361

`lt[A327860(A193231(3*n+4)), A196006(n+1)]`
-/

namespace A174539.P3633971743407310361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 (A193231 (3 * n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196006 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A174539.P3633971743407310361

/-!
# A174540: Partial sums of A036983.

The programs for A174540, there is no canonical definition to state claims against.
-/

/-! ## A174540.P7287486019291953851

`∑[A036983(n+2)]`
-/

namespace A174540.P7287486019291953851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036983 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174540.P7287486019291953851

/-! ## A174540.P8716046237709535420

`∑[A126668(n+2)-A036984(n+2)]`
-/

namespace A174540.P8716046237709535420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126668 (n + 2) - A036984 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174540.P8716046237709535420

/-!
# A174541: Baron Münchhausen's Sequence.

The programs for A174541, there is no canonical definition to state claims against.
-/

/-! ## A174541.P6632551718597677797

`A040000(n)-A073424(A088617(n+1))`
-/

namespace A174541.P6632551718597677797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n - A073424 (A088617 (n + 1)).toNat

end

end A174541.P6632551718597677797

/-! ## A174541.P13364843065473718201

`A000032(C(2, n+2))-A073424(A088617(n+1))`
-/

namespace A174541.P13364843065473718201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (Nat.choose 2 (n + 2)) - A073424 (A088617 (n + 1)).toNat

end

end A174541.P13364843065473718201

/-! ## A174541.P15841178799510191148

`A156259(A278984(n+1))-A057428(n)`
-/

namespace A174541.P15841178799510191148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156259 (A278984 (n + 1)).toNat - A057428 n

end

end A174541.P15841178799510191148

/-! ## A174541.P7817209726002677264

`A353745(A154715(n))`
-/

namespace A174541.P7817209726002677264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353745 (A154715 n).toNat

end

end A174541.P7817209726002677264

/-!
# A174542: Partial sums of odd Fibonacci numbers (A014437).

The programs for A174542, the canonical program `A174542.P7912428898660191701` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174542 has offset 1).

The definition of A174542 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174542.P11183832155184023899

`ogf((1+x-x^2+x^3)/(1-x-4x^2+4x^3-x^4+x^5))`
-/

namespace A174542.P11183832155184023899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 1] [1, -1, -4, 4, -1, 1] n

end

end A174542.P11183832155184023899

namespace A174542

/-- `ogf((1+x-x^2+x^3)/(1-x-4x^2+4x^3-x^4+x^5))` -/
def P11183832155184023899.Spec : Prop :=
  ∀ n, P11183832155184023899.a n = A174542 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11183832155184023899.correct : P11183832155184023899.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174542, Nat.add_sub_cancel, A174542.P11183832155184023899.a, A174542.P7912428898660191701.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174542

/-! ## A174542.P7912428898660191701

`a(n-1)+4*a(n-2)-4*a(n-3)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=10, a(4)=23`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174542

/-- `a(n-1)+4*a(n-2)-4*a(n-3)+a(n-4)-a(n-5)` -/
def P7912428898660191701.Spec : Prop :=
  ∀ n, P7912428898660191701.a n = A174542 (n + 1)

theorem P7912428898660191701.correct : P7912428898660191701.Spec := by
  intro n
  simp only [A174542, Nat.add_sub_cancel]

end A174542

/-! ## A174542.P6905734717559473088

`∑[ogf((1+x-x^2+x^3)/(1-4x^2-x^4))]`
-/

namespace A174542.P6905734717559473088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 1] [1, 0, -4, 0, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P6905734717559473088

namespace A174542

/-- `∑[ogf((1+x-x^2+x^3)/(1-4x^2-x^4))]` -/
def P6905734717559473088.Spec : Prop :=
  ∀ n, P6905734717559473088.a n = A174542 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6905734717559473088.correct : P6905734717559473088.Spec := by
  sequence_tactic Tactics.keepers_merged [A174542] [A174542.P6905734717559473088.f1, A174542.P6905734717559473088.a, A174542.P7912428898660191701.a] []

end A174542

/-! ## A174542.P15092475804354834747

`∑[a(n-4)+4*a(n-2)]` with `a(0)=1, a(1)=1, a(2)=3, a(3)=5`
-/

namespace A174542.P15092475804354834747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3, 5] fun n f1 =>
  f1 (n - 4) + 4 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P15092475804354834747

namespace A174542

/-- `∑[a(n-4)+4*a(n-2)]` -/
def P15092475804354834747.Spec : Prop :=
  ∀ n, (P15092475804354834747.a n : ℤ) = A174542 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15092475804354834747.correct : P15092475804354834747.Spec := by
  sequence_tactic Tactics.keepers_merged [A174542] [A174542.P15092475804354834747.f1, A174542.P15092475804354834747.a, A174542.P7912428898660191701.a] []

end A174542

/-! ## A174542.P12450543106661196455

`∑[A014437(n)]`
-/

namespace A174542.P12450543106661196455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014437 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P12450543106661196455

namespace A174542

/-- `∑[A014437(n)]` -/
def P12450543106661196455.Spec : Prop :=
  ∀ n, P12450543106661196455.a n = A174542 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12450543106661196455.correct : P12450543106661196455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174542] [A174542.P12450543106661196455.f1, A174542.P12450543106661196455.a, A174542.P7912428898660191701.a] [A014437, A014437.P3348506842956370509.a]

end A174542

/-! ## A174542.P7631659094649001024

`∑[record[A167808(n)]]+1`
-/

namespace A174542.P7631659094649001024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167808 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A174542.P7631659094649001024

namespace A174542

/-- `∑[record[A167808(n)]]+1` -/
def P7631659094649001024.Spec : Prop :=
  ∀ n, P7631659094649001024.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P6460106149868561941

`∑[A000045(comp[3*n])]`
-/

namespace A174542.P6460106149868561941
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P6460106149868561941

namespace A174542

/-- `∑[A000045(comp[3*n])]` -/
def P6460106149868561941.Spec : Prop :=
  ∀ n, P6460106149868561941.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P9509063056299929193

`∑[A167808(comp[3*n])]`
-/

namespace A174542.P9509063056299929193
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167808 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P9509063056299929193

namespace A174542

/-- `∑[A167808(comp[3*n])]` -/
def P9509063056299929193.Spec : Prop :=
  ∀ n, P9509063056299929193.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P14872466704397192844

`∑[A212804(∑[gcd(2, n)])]`
-/

namespace A174542.P14872466704397192844
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P14872466704397192844

namespace A174542

/-- `∑[A212804(∑[gcd(2, n)])]` -/
def P14872466704397192844.Spec : Prop :=
  ∀ n, P14872466704397192844.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P5534070044660208729

`∑[A103609(3*n+2)]`
-/

namespace A174542.P5534070044660208729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P5534070044660208729

namespace A174542

/-- `∑[A103609(3*n+2)]` -/
def P5534070044660208729.Spec : Prop :=
  ∀ n, P5534070044660208729.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P17340915467502068166

`∑[A001611(comp[3*n])-1]`
-/

namespace A174542.P17340915467502068166
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P17340915467502068166

namespace A174542

/-- `∑[A001611(comp[3*n])-1]` -/
def P17340915467502068166.Spec : Prop :=
  ∀ n, P17340915467502068166.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P11956489933407972729

`∑[A212804(comp[3*n-1]+2)]`
-/

namespace A174542.P11956489933407972729
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P11956489933407972729

namespace A174542

/-- `∑[A212804(comp[3*n-1]+2)]` -/
def P11956489933407972729.Spec : Prop :=
  ∀ n, P11956489933407972729.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P7846403722651067500

`∑[A141325(A001651(n+1))]`
-/

namespace A174542.P7846403722651067500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141325 (A001651 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P7846403722651067500

namespace A174542

/-- `∑[A141325(A001651(n+1))]` -/
def P7846403722651067500.Spec : Prop :=
  ∀ n, P7846403722651067500.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P15452915327080428898

`∑[A303427(A014601(n+1)+n)]`
-/

namespace A174542.P15452915327080428898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303427 (A014601 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P15452915327080428898

namespace A174542

/-- `∑[A303427(A014601(n+1)+n)]` -/
def P15452915327080428898.Spec : Prop :=
  ∀ n, P15452915327080428898.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P367078903793211423

`A000045(A002265(2*n)+1+n)+a(n-1)` with `a(0)=1`
-/

namespace A174542.P367078903793211423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000045 (A002265 (2 * n) + 1 + (n : ℤ)).toNat + a (n - 1)

end

end A174542.P367078903793211423

namespace A174542

/-- `A000045(A002265(2*n)+1+n)+a(n-1)` -/
def P367078903793211423.Spec : Prop :=
  ∀ n, P367078903793211423.a n = A174542 (n + 1)

end A174542

/-! ## A174542.P11126715256589353856

`A339572(3*(n+1))/2`
-/

namespace A174542.P11126715256589353856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A339572 (3 * (n + 1)) : ℚ) / 2

end

end A174542.P11126715256589353856

namespace A174542

/-- `A339572(3*(n+1))/2` -/
def P11126715256589353856.Spec : Prop :=
  ∀ n, P11126715256589353856.a n = (A174542 (n + 1) : ℚ)

end A174542

/-! ## A174542.P17308945760772489214

`∑[sqrt(A014728(n))]`
-/

namespace A174542.P17308945760772489214
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014728 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174542.P17308945760772489214

namespace A174542

/-- `∑[sqrt(A014728(n))]` -/
def P17308945760772489214.Spec : Prop :=
  ∀ n, P17308945760772489214.a n = (A174542 (n + 1) : ℝ)

end A174542

/-!
# A174544: A mirrored symmetrical triangle of the Stirling numbers of the second kind.

The programs for A174544, there is no canonical definition to state claims against.
-/

/-! ## A174544.P12188797864813359000

`A174545(n)/A144464(n)`
-/

namespace A174544.P12188797864813359000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174545 n : ℚ) / (A144464 n : ℚ)

end

end A174544.P12188797864813359000

/-! ## A174544.P2676854365890594646

`A174545(n)/A000079(A004197(n))`
-/

namespace A174544.P2676854365890594646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174545 n : ℚ) / (A000079 (A004197 n).toNat : ℚ)

end

end A174544.P2676854365890594646

/-! ## A174544.P18157927770131136917

`A174546(n)/A152714(n)`
-/

namespace A174544.P18157927770131136917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174546 n : ℚ) / (A152714 n : ℚ)

end

end A174544.P18157927770131136917

/-! ## A174544.P16526704025355489000

`gcd(A174545(n), A174546(n))`
-/

namespace A174544.P16526704025355489000
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A174545 n) (A174546 n)

end

end A174544.P16526704025355489000

/-! ## A174544.P1001600856312677546

`A174546(n)/A294370(A144464(n))`
-/

namespace A174544.P1001600856312677546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174546 n : ℚ) / (A294370 (A144464 n).toNat : ℚ)

end

end A174544.P1001600856312677546

/-! ## A174544.P15940197238046736794

`A174545(n)/A062050(A131816(n))`
-/

namespace A174544.P15940197238046736794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174545 n : ℚ) / (A062050 (A131816 n).toNat : ℚ)

end

end A174544.P15940197238046736794

/-!
# A174545: Triangle read by rows: T(n,0) = T(n,n) = 1, T(n,k) = Stirling2(n,m) * 2^m where m = min(k,n-k).

The programs for A174545, there is no canonical definition to state claims against.
-/

/-! ## A174545.P9384658504277378876

`A144464(n)*A174544(n)`
-/

namespace A174545.P9384658504277378876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144464 n * A174544 n

end

end A174545.P9384658504277378876

/-! ## A174545.P13358663891656146428

`sqrt(A152716(n))*A174544(n)`
-/

namespace A174545.P13358663891656146428
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A152716 n : ℝ) * (A174544 n : ℝ)

end

end A174545.P13358663891656146428

/-! ## A174545.P7376471733178457678

`2^A004197(n)*A174544(n)`
-/

namespace A174545.P7376471733178457678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A004197 n : ℤ) * (A174544 n : ℚ)

end

end A174545.P7376471733178457678

/-! ## A174545.P16771324145907884694

`A000079(A004197(n))*A174544(n)`
-/

namespace A174545.P16771324145907884694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A004197 n).toNat * A174544 n

end

end A174545.P16771324145907884694

/-! ## A174545.P16511752135054440462

`A011782(A003983(n+1))*A174544(n)`
-/

namespace A174545.P16511752135054440462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A003983 (n + 1)).toNat * A174544 n

end

end A174545.P16511752135054440462

/-! ## A174545.P4412857682219867509

`A174544(n)*A238745(A152714(n))`
-/

namespace A174545.P4412857682219867509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174544 n * A238745 (A152714 n).toNat

end

end A174545.P4412857682219867509

/-!
# A174546: Triangle read by rows: T(n,0) = T(n,n) = 1, T(n,k) = Stirling2(n,m) * 3^m where m = min(k,n-k).

The programs for A174546, there is no canonical definition to state claims against.
-/

/-! ## A174546.P3595142171821931854

`A152714(n)*A174544(n)`
-/

namespace A174546.P3595142171821931854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152714 n * A174544 n

end

end A174546.P3595142171821931854

/-! ## A174546.P16513996949334447775

`3^A004197(n)*A174544(n)`
-/

namespace A174546.P16513996949334447775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A004197 n : ℤ) * (A174544 n : ℚ)

end

end A174546.P16513996949334447775

/-! ## A174546.P464639521156513270

`A152714(n)/A144464(n)*A174545(n)`
-/

namespace A174546.P464639521156513270
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152714 n : ℚ) / (A144464 n : ℚ) * (A174545 n : ℚ)

end

end A174546.P464639521156513270

/-! ## A174546.P2454708900204957359

`3^A004197(n)/A174544(n)^(A198954(n)-1)`
-/

namespace A174546.P2454708900204957359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A004197 n : ℤ) / (A174544 n : ℚ) ^ (A198954 n - 1 : ℤ)

end

end A174546.P2454708900204957359

/-! ## A174546.P6090605699284641367

`A174544(n)*A294370(A144464(n))`
-/

namespace A174546.P6090605699284641367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174544 n * A294370 (A144464 n).toNat

end

end A174546.P6090605699284641367

/-!
# A174549: a(n) = (2*n-1)! + (2*n)!.

The programs for A174549, the canonical program `A174549.P4684324771407201370` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174549 has offset 1).

The definition of A174549 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)!+(2*(n+1))!` (program `A174549.P4684324771407201370`, by `A174549.P4684324771407201370.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174549.P4684324771407201370

`(2*(n+1)-1)!+(2*(n+1))!`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174549

/-- `(2*(n+1)-1)!+(2*(n+1))!` -/
def P4684324771407201370.Spec : Prop :=
  ∀ n, (P4684324771407201370.a n : ℤ) = A174549 (n + 1)

theorem P4684324771407201370.correct : P4684324771407201370.Spec := by
  intro n
  simp only [A174549, Nat.add_sub_cancel]

end A174549

/-! ## A174549.P12259376774062940450

`3*A165457(n)`
-/

namespace A174549.P12259376774062940450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A165457 n

end

end A174549.P12259376774062940450

namespace A174549

/-- `3*A165457(n)` -/
def P12259376774062940450.Spec : Prop :=
  ∀ n, P12259376774062940450.a n = A174549 (n + 1)

end A174549

/-! ## A174549.P4406036091892952121

`A001048(2*(n+1))`
-/

namespace A174549.P4406036091892952121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001048 (2 * (n + 1))

end

end A174549.P4406036091892952121

namespace A174549

/-- `A001048(2*(n+1))` -/
def P4406036091892952121.Spec : Prop :=
  ∀ n, P4406036091892952121.a n = A174549 (n + 1)

end A174549

/-! ## A174549.P2031940071015264346

`record[Δ[∏[-(n+1)]]]`
-/

namespace A174549.P2031940071015264346
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174549.P2031940071015264346

namespace A174549

/-- `record[Δ[∏[-(n+1)]]]` -/
def P2031940071015264346.Spec : Prop :=
  ∀ n, P2031940071015264346.a n = A174549 (n + 1)

end A174549

/-! ## A174549.P17276280892733899626

`Δ[∑{#}[2*n, #!]]`
-/

namespace A174549.P17276280892733899626
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), Nat.factorial k

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A174549.P17276280892733899626

namespace A174549

/-- `Δ[∑{#}[2*n, #!]]` -/
def P17276280892733899626.Spec : Prop :=
  ∀ n, P17276280892733899626.a n = A174549 (n + 1)

end A174549

/-!
# A174551: Triangular array T(n,k): functions f:{1,2,...,n}-> {1,2,...,n} such that each of k fixed (but arbitrary) elements are in the image of f.

The programs for A174551, there is no canonical definition to state claims against.
-/

/-! ## A174551.P18344921600237065917

`A281485(n+1)/A002260(n+1)`
-/

namespace A174551.P18344921600237065917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A281485 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A174551.P18344921600237065917

/-! ## A174551.P4642743859319619220

`A281485(n+1)/(A002262(n)+1)`
-/

namespace A174551.P4642743859319619220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A281485 (n + 1) : ℚ) / (A002262 n + 1 : ℚ)

end

end A174551.P4642743859319619220

/-! ## A174551.P3441882861643529368

`abs(A281485(n+1)/A140756(n+1))`
-/

namespace A174551.P3441882861643529368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A281485 (n + 1) : ℚ) / (A140756 (n + 1) : ℚ)|

end

end A174551.P3441882861643529368

/-! ## A174551.P9716410832581507703

`A281485(n+1)/sqrt(A133819(n+1))`
-/

namespace A174551.P9716410832581507703
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A281485 (n + 1) : ℝ) / Real.sqrt (A133819 (n + 1) : ℝ)

end

end A174551.P9716410832581507703

/-! ## A174551.P1687301941141264602

`A281485(n+1)/A000005(A059268(n))`
-/

namespace A174551.P1687301941141264602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A281485 (n + 1) : ℚ) / (A000005 (A059268 n).toNat : ℚ)

end

end A174551.P1687301941141264602

/-!
# A174552: Triangular array T(n,k): The differences in the columns of A174551.

The programs for A174552, there is no canonical definition to state claims against.
-/

/-! ## A174552.P10490497861141300329

`A174551(n)-A174551(n+1)%A281485(n+2)`
-/

namespace A174552.P10490497861141300329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174551 n - Int.tmod (A174551 (n + 1)) (A281485 (n + 2))

end

end A174552.P10490497861141300329

/-!
# A174554: Smallest k > 2 such that 2|k, 3|k+1, 4|k+2,..., n|k+n-2.

The programs for A174554, the canonical program `A174554.P964044573545116008` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174554 has offset 2).

The definition of A174554 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174554.P964044573545116008

`A003418(n+2)+2`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174554

/-- `A003418(n+2)+2` -/
def P964044573545116008.Spec : Prop :=
  ∀ n, P964044573545116008.a n = A174554 (n + 2)

theorem P964044573545116008.correct : P964044573545116008.Spec := by
  intro n
  simp only [A174554, Nat.add_sub_cancel]

end A174554

/-! ## A174554.P6664870187860933841

`lcm(n+2, 2-a(n-1))+2` with `a(0)=4`
-/

namespace A174554.P6664870187860933841
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  Int.lcm (n + 2 : ℤ) (2 - (a (n - 1) : ℤ)) + 2

end

end A174554.P6664870187860933841

namespace A174554

/-- `lcm(n+2, 2-a(n-1))+2` -/
def P6664870187860933841.Spec : Prop :=
  ∀ n, (P6664870187860933841.a n : ℤ) = A174554 (n + 2)

end A174554

/-! ## A174554.P15565534396006434359

`A075059(2+n)+1`
-/

namespace A174554.P15565534396006434359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075059 (2 + n) + 1

end

end A174554.P15565534396006434359

namespace A174554

/-- `A075059(2+n)+1` -/
def P15565534396006434359.Spec : Prop :=
  ∀ n, P15565534396006434359.a n = A174554 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P15565534396006434359.correct : P15565534396006434359.Spec := by
  intro n
  simp only [A174554, Nat.add_sub_cancel, A174554.P15565534396006434359.a, A174554.P964044573545116008.a, A003418, A003418.P6976248655893080794.a, A075059, A075059.P13005941669399506084.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174554

/-! ## A174554.P1730945771745214918

`A070198(1+n)+3`
-/

namespace A174554.P1730945771745214918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070198 (1 + n) + 3

end

end A174554.P1730945771745214918

namespace A174554

/-- `A070198(1+n)+3` -/
def P1730945771745214918.Spec : Prop :=
  ∀ n, P1730945771745214918.a n = A174554 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P1730945771745214918.correct : P1730945771745214918.Spec := by
  intro n
  simp only [A174554, Nat.add_sub_cancel, A174554.P1730945771745214918.a, A174554.P964044573545116008.a, A003418, A003418.P6976248655893080794.a, A070198, A070198.P18115024891889206898.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174554

/-! ## A174554.P5691783033392866423

`A121934(n+2)+3`
-/

namespace A174554.P5691783033392866423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121934 (n + 2) + 3

end

end A174554.P5691783033392866423

namespace A174554

/-- `A121934(n+2)+3` -/
def P5691783033392866423.Spec : Prop :=
  ∀ n, P5691783033392866423.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P9363181040388934952

`A060401(n+2)-n`
-/

namespace A174554.P9363181040388934952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060401 (n + 2) - (n : ℤ)

end

end A174554.P9363181040388934952

namespace A174554

/-- `A060401(n+2)-n` -/
def P9363181040388934952.Spec : Prop :=
  ∀ n, P9363181040388934952.a n = A174554 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P9363181040388934952.correct : P9363181040388934952.Spec := by
  intro n
  simp only [A174554, Nat.add_sub_cancel, A174554.P9363181040388934952.a, A174554.P964044573545116008.a, A003418, A003418.P6976248655893080794.a, A060401, A060401.P17035692861748186501.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174554

/-! ## A174554.P14578330418069138378

`∑[A119944(n+1)]+3`
-/

namespace A174554.P14578330418069138378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119944 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A174554.P14578330418069138378

namespace A174554

/-- `∑[A119944(n+1)]+3` -/
def P14578330418069138378.Spec : Prop :=
  ∀ n, P14578330418069138378.a n = A174554 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14578330418069138378.correct : P14578330418069138378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174554] [A174554.P14578330418069138378.f1, A174554.P14578330418069138378.a, A174554.P964044573545116008.a] [A003418, A003418.P6976248655893080794.a, A119944, A119944.P17068462013719077516.a]

end A174554

/-! ## A174554.P11702022707644929649

`Δ[A173185(n+1)]+2`
-/

namespace A174554.P11702022707644929649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A174554.P11702022707644929649

namespace A174554

/-- `Δ[A173185(n+1)]+2` -/
def P11702022707644929649.Spec : Prop :=
  ∀ n, P11702022707644929649.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P10623529809918372259

`Δ[A236856(n+1)]+2`
-/

namespace A174554.P10623529809918372259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A174554.P10623529809918372259

namespace A174554

/-- `Δ[A236856(n+1)]+2` -/
def P10623529809918372259.Spec : Prop :=
  ∀ n, P10623529809918372259.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P8642670349518982782

`∏[A014963(n+2)]+2`
-/

namespace A174554.P8642670349518982782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 2

end

end A174554.P8642670349518982782

namespace A174554

/-- `∏[A014963(n+2)]+2` -/
def P8642670349518982782.Spec : Prop :=
  ∀ n, P8642670349518982782.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P2722360632776314429

`∏[A020500(n+2)]+2`
-/

namespace A174554.P2722360632776314429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020500 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 2

end

end A174554.P2722360632776314429

namespace A174554

/-- `∏[A020500(n+2)]+2` -/
def P2722360632776314429.Spec : Prop :=
  ∀ n, P2722360632776314429.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P1232104085886802242

`2*(A025555(n+1)+1)`
-/

namespace A174554.P1232104085886802242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A025555 (n + 1) + 1)

end

end A174554.P1232104085886802242

namespace A174554

/-- `2*(A025555(n+1)+1)` -/
def P1232104085886802242.Spec : Prop :=
  ∀ n, P1232104085886802242.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P15713096462464716239

`A065500(n+2)-(n-1)`
-/

namespace A174554.P15713096462464716239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065500 (n + 2) - ((n : ℤ) - 1)

end

end A174554.P15713096462464716239

namespace A174554

/-- `A065500(n+2)-(n-1)` -/
def P15713096462464716239.Spec : Prop :=
  ∀ n, P15713096462464716239.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P17267696635326925765

`A195507(n+3)-(n+1)`
-/

namespace A174554.P17267696635326925765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195507 (n + 3) - (n + 1 : ℤ)

end

end A174554.P17267696635326925765

namespace A174554

/-- `A195507(n+3)-(n+1)` -/
def P17267696635326925765.Spec : Prop :=
  ∀ n, P17267696635326925765.a n = A174554 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P17267696635326925765.correct : P17267696635326925765.Spec := by
  intro n
  simp only [A174554, Nat.add_sub_cancel, A174554.P17267696635326925765.a, A174554.P964044573545116008.a, A003418, A003418.P6976248655893080794.a, A195507, A195507.P13812271573965113829.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174554

/-! ## A174554.P7950169697721971230

`A051451(A065515(n+2))+2`
-/

namespace A174554.P7950169697721971230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051451 (A065515 (n + 2)).toNat + 2

end

end A174554.P7950169697721971230

namespace A174554

/-- `A051451(A065515(n+2))+2` -/
def P7950169697721971230.Spec : Prop :=
  ∀ n, P7950169697721971230.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P7119320812350644965

`A075061(∑[n+1]+2)`
-/

namespace A174554.P7119320812350644965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075061 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A174554.P7119320812350644965

namespace A174554

/-- `A075061(∑[n+1]+2)` -/
def P7119320812350644965.Spec : Prop :=
  ∀ n, P7119320812350644965.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P3714678793521654572

`A139547(∑[n+1])+2`
-/

namespace A174554.P3714678793521654572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139547 (∑ j ∈ Finset.range (n + 1), f1 j) + 2

end

end A174554.P3714678793521654572

namespace A174554

/-- `A139547(∑[n+1])+2` -/
def P3714678793521654572.Spec : Prop :=
  ∀ n, P3714678793521654572.a n = A174554 (n + 2)

end A174554

/-! ## A174554.P5098093067222370232

`A120108(∑[n+1])+2`
-/

namespace A174554.P5098093067222370232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120108 (∑ j ∈ Finset.range (n + 1), f1 j) + 2

end

end A174554.P5098093067222370232

namespace A174554

/-- `A120108(∑[n+1])+2` -/
def P5098093067222370232.Spec : Prop :=
  ∀ n, P5098093067222370232.a n = A174554 (n + 2)

end A174554

/-!
# A174557: Triangle T(n, k) = -floor(n/k) with T(n, n) = 1, read by rows.

The programs for A174557, the canonical program `A174557.P5505119269089589923` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174557 has offset 1).

The definition of A174557 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174557.P5505119269089589923

`A013942(2*(n+1))*A154990(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A174557

/-- `A013942(2*(n+1))*A154990(n+1)` -/
def P5505119269089589923.Spec : Prop :=
  ∀ n, P5505119269089589923.a n = A174557 (n + 1)

theorem P5505119269089589923.correct : P5505119269089589923.Spec := by
  intro n
  simp only [A174557, Nat.add_sub_cancel]

end A174557

/-! ## A174557.P4210247866494231920

`A010766(n+1)*A023900(2^(row(n)-col(n)))`
-/

namespace A174557.P4210247866494231920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (n + 1) * A023900 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ))).toNat

end

end A174557.P4210247866494231920

namespace A174557

/-- `A010766(n+1)*A023900(2^(row(n)-col(n)))` -/
def P4210247866494231920.Spec : Prop :=
  ∀ n, P4210247866494231920.a n = A174557 (n + 1)

end A174557

/-! ## A174557.P2255980068421610439

`A174820(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A174557.P2255980068421610439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A174820 (n + 1) + SequenceMachineLib.triUp a n

end

end A174557.P2255980068421610439

namespace A174557

/-- `A174820(n+1)+T(n-1,k)` -/
def P2255980068421610439.Spec : Prop :=
  ∀ n, P2255980068421610439.a n = A174557 (n + 1)

end A174557

/-! ## A174557.P12049134622052702547

`A010766(n+1)*A153881(A169659(n+1))`
-/

namespace A174557.P12049134622052702547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (n + 1) * A153881 (A169659 (n + 1)).toNat

end

end A174557.P12049134622052702547

namespace A174557

/-- `A010766(n+1)*A153881(A169659(n+1))` -/
def P12049134622052702547.Spec : Prop :=
  ∀ n, P12049134622052702547.a n = A174557 (n + 1)

end A174557

/-! ## A174557.P12089553858399510959

`A010766(A000027(n+1))/A153881(A169659(n+1))`
-/

namespace A174557.P12089553858399510959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010766 (A000027 (n + 1)).toNat : ℚ) / (A153881 (A169659 (n + 1)).toNat : ℚ)

end

end A174557.P12089553858399510959

namespace A174557

/-- `A010766(A000027(n+1))/A153881(A169659(n+1))` -/
def P12089553858399510959.Spec : Prop :=
  ∀ n, P12089553858399510959.a n = (A174557 (n + 1) : ℚ)

end A174557

/-! ## A174557.P7949259709454950979

`A174820(n+1)+A154990(n+2)*A176808(n+1)`
-/

namespace A174557.P7949259709454950979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174820 (n + 1) + A154990 (n + 2) * A176808 (n + 1)

end

end A174557.P7949259709454950979

namespace A174557

/-- `A174820(n+1)+A154990(n+2)*A176808(n+1)` -/
def P7949259709454950979.Spec : Prop :=
  ∀ n, P7949259709454950979.a n = A174557 (n + 1)

end A174557

/-!
# A174559: Triangle T(n,k)of the coefficients [x^(n-k)] of the polynomials q(0,x)=-1, q(1,x)=3*x, q(n,x)=x*q(n-1,x)-q(n-2,x) in row n,column k. A companion to A193002(n).

The programs for A174559, there is no canonical definition to state claims against.
-/

/-! ## A174559.P10260868391832781406

`T(n-1,k)-T(row(n)-2, col(n)-2)` with `a(0)=-1, a(1)=3`
-/

namespace A174559.P10260868391832781406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 3] fun n a =>
  SequenceMachineLib.triUp a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A174559.P10260868391832781406

/-! ## A174559.P5100783500030186388

`A053119(n)+2*A192174(n)`
-/

namespace A174559.P5100783500030186388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053119 n + 2 * A192174 n

end

end A174559.P5100783500030186388

/-! ## A174559.P8808909559385797942

`A193002(n)+2*A053119(n)`
-/

namespace A174559.P8808909559385797942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193002 n + 2 * A053119 n

end

end A174559.P8808909559385797942

/-! ## A174559.P14596041088466658745

`2*A192011(n)-A192174(n)`
-/

namespace A174559.P14596041088466658745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192011 n - A192174 n

end

end A174559.P14596041088466658745

/-! ## A174559.P17183774650235986772

`3*A192011(n)-A195673(n)`
-/

namespace A174559.P17183774650235986772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A192011 n - A195673 n

end

end A174559.P17183774650235986772

/-! ## A174559.P12766618022447282343

`4*A192174(n)-A193002(n)`
-/

namespace A174559.P12766618022447282343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A192174 n - A193002 n

end

end A174559.P12766618022447282343

/-! ## A174559.P17634768059472271437

`A195662(n)+A127672(A061579(n))`
-/

namespace A174559.P17634768059472271437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195662 n + A127672 (A061579 n).toNat

end

end A174559.P17634768059472271437

/-! ## A174559.P8928629218556474353

`A049310(A061579(n))+2*A192174(n)`
-/

namespace A174559.P8928629218556474353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 (A061579 n).toNat + 2 * A192174 n

end

end A174559.P8928629218556474353

/-! ## A174559.P14061290283310357978

`A192011(n)+A192575(n)-A053119(n)`
-/

namespace A174559.P14061290283310357978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192011 n + (A192575 n - A053119 n)

end

end A174559.P14061290283310357978

/-! ## A174559.P12618321118033159964

`A259875(A004202(n+1))+2*A192174(n)`
-/

namespace A174559.P12618321118033159964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259875 (A004202 (n + 1)).toNat + 2 * A192174 n

end

end A174559.P12618321118033159964

/-!
# A174562: a(1)=2, a(2)=3, then a(n)=a(n-1)+a(n-2) if n odd, a(n)=a(n-1)-a(n-2) if n even.

The programs for A174562, the canonical program `A174562.P13324836692451272266` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174562 has offset 1).

The definition of A174562 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174562.P9940800210943396210

`ogf((2+3x+3x^2-x^3)/(1-x^2-x^4))`
-/

namespace A174562.P9940800210943396210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, 3, -1] [1, 0, -1, 0, -1] n

end

end A174562.P9940800210943396210

namespace A174562

/-- `ogf((2+3x+3x^2-x^3)/(1-x^2-x^4))` -/
def P9940800210943396210.Spec : Prop :=
  ∀ n, P9940800210943396210.a n = A174562 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9940800210943396210.correct : P9940800210943396210.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174562, Nat.add_sub_cancel, A174562.P9940800210943396210.a, A174562.P13324836692451272266.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174562

/-! ## A174562.P13324836692451272266

`a(n-2)+a(n-4)` with `a(0)=2, a(1)=3, a(2)=5, a(3)=2`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174562

/-- `a(n-2)+a(n-4)` -/
def P13324836692451272266.Spec : Prop :=
  ∀ n, (P13324836692451272266.a n : ℤ) = A174562 (n + 1)

theorem P13324836692451272266.correct : P13324836692451272266.Spec := by
  intro n
  simp only [A174562, Nat.add_sub_cancel]

end A174562

/-! ## A174562.P1483229334585347477

`A013655(∑[1-a(n-1)]-1)` with `a(0)=2`
-/

namespace A174562.P1483229334585347477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat

end

end A174562.P1483229334585347477

namespace A174562

/-- `A013655(∑[1-a(n-1)]-1)` -/
def P1483229334585347477.Spec : Prop :=
  ∀ n, P1483229334585347477.a n = A174562 (n + 1)

end A174562

/-! ## A174562.P9966804849256109091

`a(n-1)-A165326(n)*a(n-2)` with `a(0)=2, a(1)=3`
-/

namespace A174562.P9966804849256109091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - A165326 n * a (n - 2)

end

end A174562.P9966804849256109091

namespace A174562

/-- `a(n-1)-A165326(n)*a(n-2)` -/
def P9966804849256109091.Spec : Prop :=
  ∀ n, P9966804849256109091.a n = A174562 (n + 1)

end A174562

/-! ## A174562.P1984678583695485731

`A053602(n+1)+A000032(A028242(n))`
-/

namespace A174562.P1984678583695485731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (n + 1) + A000032 (A028242 n).toNat

end

end A174562.P1984678583695485731

namespace A174562

/-- `A053602(n+1)+A000032(A028242(n))` -/
def P1984678583695485731.Spec : Prop :=
  ∀ n, P1984678583695485731.a n = A174562 (n + 1)

end A174562

/-!
# A174565: Expansion of g.f. (1+3*x)/((1-x)*(1+3*x+4*x^2)).

The programs for A174565, the canonical program `A174565.P3986510254959388076` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174565 has offset 0).

The definition of A174565 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x)/(1+2x+x^2-4x^3))` (program `A174565.P3986510254959388076`, by `A174565.P3986510254959388076.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174565.P3986510254959388076

`ogf((1+3x)/(1+2x+x^2-4x^3))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174565

/-- `ogf((1+3x)/(1+2x+x^2-4x^3))` -/
def P3986510254959388076.Spec : Prop :=
  ∀ n, P3986510254959388076.a n = A174565 n

theorem P3986510254959388076.correct : P3986510254959388076.Spec := by
  intro n
  simp only [A174565]

end A174565

/-! ## A174565.P1379073765936799486

`(1-A087168(n+1))/2`
-/

namespace A174565.P1379073765936799486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A087168 (n + 1) : ℚ) / 2

end

end A174565.P1379073765936799486

namespace A174565

/-- `(1-A087168(n+1))/2` -/
def P1379073765936799486.Spec : Prop :=
  ∀ n, P1379073765936799486.a n = (A174565 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1379073765936799486.correct : P1379073765936799486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174565, Nat.add_sub_cancel, A174565.P1379073765936799486.a, A174565.P3986510254959388076.a, A087168, A087168.P7603726310030451564.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, 2, 1, -4] [1] [1, 2, 1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2] [1, 3, 4] [1, -1] [1, 2, 1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A174565

/-! ## A174565.P16731759970449086903

`∑[ogf((1+3x)/(1+3x+4x^2))]`
-/

namespace A174565.P16731759970449086903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, 3, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174565.P16731759970449086903

namespace A174565

/-- `∑[ogf((1+3x)/(1+3x+4x^2))]` -/
def P16731759970449086903.Spec : Prop :=
  ∀ n, P16731759970449086903.a n = A174565 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16731759970449086903.correct : P16731759970449086903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174565, Nat.add_sub_cancel, A174565.P16731759970449086903.f1, A174565.P16731759970449086903.a, A174565.P3986510254959388076.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, 2, 1, -4] [1] [1, 2, 1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, 3, 4] [1] [1, 3, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A174565

/-! ## A174565.P5768177231325158470

`4*(1-a(n-2))-3*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A174565.P5768177231325158470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  4 * (1 - a (n - 2)) - 3 * a (n - 1)

end

end A174565.P5768177231325158470

namespace A174565

/-- `4*(1-a(n-2))-3*a(n-1)` -/
def P5768177231325158470.Spec : Prop :=
  ∀ n, P5768177231325158470.a n = A174565 n

/-- Found by the tactic `generating_function`. -/
theorem P5768177231325158470.correct : P5768177231325158470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174565, Nat.add_sub_cancel, A174565.P5768177231325158470.a, A174565.P3986510254959388076.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174565

/-! ## A174565.P8250902955556609709

`A077876(2*n)`
-/

namespace A174565.P8250902955556609709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077876 (2 * n)

end

end A174565.P8250902955556609709

namespace A174565

/-- `A077876(2*n)` -/
def P8250902955556609709.Spec : Prop :=
  ∀ n, P8250902955556609709.a n = A174565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8250902955556609709.correct : P8250902955556609709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174565] [A174565.P8250902955556609709.a, A174565.P3986510254959388076.a] [A077876, A077876.P5623919709410208341.a]

end A174565

/-! ## A174565.P11765744593150590123

`A107443(2*n)`
-/

namespace A174565.P11765744593150590123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107443 (2 * n)

end

end A174565.P11765744593150590123

namespace A174565

/-- `A107443(2*n)` -/
def P11765744593150590123.Spec : Prop :=
  ∀ n, P11765744593150590123.a n = A174565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11765744593150590123.correct : P11765744593150590123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174565] [A174565.P11765744593150590123.a, A174565.P3986510254959388076.a] [A107443, A107443.P500269338530592121.a]

end A174565

/-! ## A174565.P15420810746142976472

`∑[A078050(2*n)]`
-/

namespace A174565.P15420810746142976472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078050 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174565.P15420810746142976472

namespace A174565

/-- `∑[A078050(2*n)]` -/
def P15420810746142976472.Spec : Prop :=
  ∀ n, P15420810746142976472.a n = A174565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15420810746142976472.correct : P15420810746142976472.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174565] [A174565.P15420810746142976472.f1, A174565.P15420810746142976472.a, A174565.P3986510254959388076.a] [A078050, A078050.P4999203539271542598.a]

end A174565

/-! ## A174565.P10394643162939663347

`-A078033(2*n+1)`
-/

namespace A174565.P10394643162939663347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A078033 (2 * n + 1)

end

end A174565.P10394643162939663347

namespace A174565

/-- `-A078033(2*n+1)` -/
def P10394643162939663347.Spec : Prop :=
  ∀ n, P10394643162939663347.a n = A174565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10394643162939663347.correct : P10394643162939663347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174565] [A174565.P10394643162939663347.a, A174565.P3986510254959388076.a] [A078033, A078033.P285535081601527789.a]

end A174565

/-! ## A174565.P8356401219184336761

`1-A105578(2*(n+1))`
-/

namespace A174565.P8356401219184336761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A105578 (2 * (n + 1))

end

end A174565.P8356401219184336761

namespace A174565

/-- `1-A105578(2*(n+1))` -/
def P8356401219184336761.Spec : Prop :=
  ∀ n, P8356401219184336761.a n = A174565 n

end A174565

/-! ## A174565.P12561121540193413482

`Δ[n-∑[A105578(2*n)]]`
-/

namespace A174565.P12561121540193413482
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105578 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174565.P12561121540193413482

namespace A174565

/-- `Δ[n-∑[A105578(2*n)]]` -/
def P12561121540193413482.Spec : Prop :=
  ∀ n, P12561121540193413482.a n = A174565 n

end A174565

/-! ## A174565.P10285905902790788872

`(A169998(2*n+1)+1)/2`
-/

namespace A174565.P10285905902790788872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169998 (2 * n + 1) + 1 : ℚ) / 2

end

end A174565.P10285905902790788872

namespace A174565

/-- `(A169998(2*n+1)+1)/2` -/
def P10285905902790788872.Spec : Prop :=
  ∀ n, P10285905902790788872.a n = (A174565 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10285905902790788872.correct : P10285905902790788872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174565] [A174565.P10285905902790788872.a, A174565.P3986510254959388076.a] [A169998, A169998.P15842103652807418110.a]

end A174565

/-! ## A174565.P6553499982851314081

`A078050(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A174565.P6553499982851314081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A078050 (n + n) + a (n - 1)

end

end A174565.P6553499982851314081

namespace A174565

/-- `A078050(n+n)+a(n-1)` -/
def P6553499982851314081.Spec : Prop :=
  ∀ n, P6553499982851314081.a n = A174565 n

end A174565

/-! ## A174565.P8090815878982779908

`A105578(2*n)-A001607(2*n)`
-/

namespace A174565.P8090815878982779908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105578 (2 * n) - A001607 (2 * n)

end

end A174565.P8090815878982779908

namespace A174565

/-- `A105578(2*n)-A001607(2*n)` -/
def P8090815878982779908.Spec : Prop :=
  ∀ n, P8090815878982779908.a n = A174565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8090815878982779908.correct : P8090815878982779908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174565] [A174565.P8090815878982779908.a, A174565.P3986510254959388076.a] [A001607, A001607.P10841151072452066061.a, A105578, A105578.P12844340327487295390.a]

end A174565

/-! ## A174565.P13596936386766211145

`Δ[A077887(2*n)-A077912(2*n)]`
-/

namespace A174565.P13596936386766211145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077887 (2 * n) - A077912 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174565.P13596936386766211145

namespace A174565

/-- `Δ[A077887(2*n)-A077912(2*n)]` -/
def P13596936386766211145.Spec : Prop :=
  ∀ n, P13596936386766211145.a n = A174565 n

end A174565

/-! ## A174565.P11383887578583571505

`A077912(2*n+1)+A077912(2*n)`
-/

namespace A174565.P11383887578583571505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077912 (2 * n + 1) + A077912 (2 * n)

end

end A174565.P11383887578583571505

namespace A174565

/-- `A077912(2*n+1)+A077912(2*n)` -/
def P11383887578583571505.Spec : Prop :=
  ∀ n, P11383887578583571505.a n = A174565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11383887578583571505.correct : P11383887578583571505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174565] [A174565.P11383887578583571505.a, A174565.P3986510254959388076.a] [A077912, A077912.P8287871289366667193.a]

end A174565

/-! ## A174565.P11998782355412841495

`A110512(2*n+1)+A078033(2*n)`
-/

namespace A174565.P11998782355412841495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110512 (2 * n + 1) + A078033 (2 * n)

end

end A174565.P11998782355412841495

namespace A174565

/-- `A110512(2*n+1)+A078033(2*n)` -/
def P11998782355412841495.Spec : Prop :=
  ∀ n, P11998782355412841495.a n = A174565 n

end A174565

/-! ## A174565.P4822472700781670663

`A077963(2*n)-A077963(2*n+1)`
-/

namespace A174565.P4822472700781670663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077963 (2 * n) - A077963 (2 * n + 1)

end

end A174565.P4822472700781670663

namespace A174565

/-- `A077963(2*n)-A077963(2*n+1)` -/
def P4822472700781670663.Spec : Prop :=
  ∀ n, P4822472700781670663.a n = A174565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4822472700781670663.correct : P4822472700781670663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174565] [A174565.P4822472700781670663.a, A174565.P3986510254959388076.a] [A077963, A077963.P14190776719442698230.a]

end A174565

/-! ## A174565.P15826537136749555414

`A078033(2*n)-A078020(2*n+1)`
-/

namespace A174565.P15826537136749555414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078033 (2 * n) - A078020 (2 * n + 1)

end

end A174565.P15826537136749555414

namespace A174565

/-- `A078033(2*n)-A078020(2*n+1)` -/
def P15826537136749555414.Spec : Prop :=
  ∀ n, P15826537136749555414.a n = A174565 n

end A174565

/-! ## A174565.P7527371380168097260

`A078020(2*n)+1-A105225(2*n)`
-/

namespace A174565.P7527371380168097260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078020 (2 * n) + (1 - A105225 (2 * n))

end

end A174565.P7527371380168097260

namespace A174565

/-- `A078020(2*n)+1-A105225(2*n)` -/
def P7527371380168097260.Spec : Prop :=
  ∀ n, P7527371380168097260.a n = A174565 n

end A174565

/-!
# A174566: Partial sums of A003214.

The programs for A174566, there is no canonical definition to state claims against.
-/

/-! ## A174566.P9177691149014430226

`∑[A003214(n)]`
-/

namespace A174566.P9177691149014430226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174566.P9177691149014430226

/-! ## A174566.P18030313457020827612

`A003214(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A174566.P18030313457020827612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003214 n + a (A023443 n).toNat

end

end A174566.P18030313457020827612

/-! ## A174566.P8914825464433552042

`a(n-1)+A003214(n)+A000007(n)` with `a(0)=1`
-/

namespace A174566.P8914825464433552042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A003214 n + A000007 n)

end

end A174566.P8914825464433552042

/-! ## A174566.P5775715711504707732

`A003214(n)+a(A123108(A004275(n)))` with `a(0)=1`
-/

namespace A174566.P5775715711504707732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003214 n + a (A123108 (A004275 n).toNat).toNat

end

end A174566.P5775715711504707732

/-! ## A174566.P15723930164735331815

`a(n-1)+A003214(n)%A250119(A167614(n+1))` with `a(0)=1`
-/

namespace A174566.P15723930164735331815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A003214 n) (A250119 (A167614 (n + 1)).toNat)

end

end A174566.P15723930164735331815

/-!
# A174567: Numbers n such that sum of squares of digits of n is a power of 2.

The programs for A174567, there is no canonical definition to state claims against.
-/

/-! ## A174567.P10561209277920869305

`eq[1, A000120(A003132(n))]`
-/

namespace A174567.P10561209277920869305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A003132 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A174567.P10561209277920869305

/-! ## A174567.P10939653314040759715

`eq[1, A000120(A376270(n))]`
-/

namespace A174567.P10939653314040759715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A376270 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A174567.P10939653314040759715

/-! ## A174567.P12203884850747543322

`eq[2, A001316(A055013(n))]`
-/

namespace A174567.P12203884850747543322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A055013 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A174567.P12203884850747543322

/-! ## A174567.P931107494561995718

`A000027(eq[1, A002487(A003132(n))])`
-/

namespace A174567.P931107494561995718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A003132 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A174567.P931107494561995718

/-! ## A174567.P12326112296558277352

`∩[A028838(n+1), A113586(n+1)]`
-/

namespace A174567.P12326112296558277352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174567.P12326112296558277352

/-!
# A174568: Numbers n such that phi(n) + sigma(n) = sigma(n + phi(n)).

The programs for A174568, there is no canonical definition to state claims against.
-/

/-! ## A174568.P8254953647236360724

`record[A137589(A137288(n+1))]`
-/

namespace A174568.P8254953647236360724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137589 (A137288 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174568.P8254953647236360724

/-! ## A174568.P11786162564693895186

`∪[A005382(n+1), A117555(A117559(n))]`
-/

namespace A174568.P11786162564693895186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117555 (A117559 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A174568.P11786162564693895186

/-! ## A174568.P14586750463066197930

`∪[A005382(n+1), A117555(A026963(n+2))]`
-/

namespace A174568.P14586750463066197930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117555 (A026963 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A174568.P14586750463066197930

/-!
# A174569: Numbers n such that sum of factorials of digits of n is a power of 2.

The programs for A174569, the canonical program `A174569.P12933791284576447416` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174569 has offset 1).

The definition of A174569 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 122 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174569.P12933791284576447416

`eq[(2^(row(n+1)-1))%A061602(n), A000007(n)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174569

/-- `eq[(2^(row(n+1)-1))%A061602(n), A000007(n)]` -/
def P12933791284576447416.Spec : Prop :=
  ∀ n, (P12933791284576447416.a n : ℤ) = A174569 (n + 1)

theorem P12933791284576447416.correct : P12933791284576447416.Spec := by
  intro n
  simp only [A174569, Nat.add_sub_cancel]

end A174569

/-! ## A174569.P11129827546355743939

`filter[A007093(n+1), A000120(A061602(#))]`
-/

namespace A174569.P11129827546355743939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000120 (A061602 (f1 j).toNat).toNat = 1) n)

end

end A174569.P11129827546355743939

namespace A174569

/-- `filter[A007093(n+1), A000120(A061602(#))]` -/
def P11129827546355743939.Spec : Prop :=
  ∀ n, P11129827546355743939.a n = A174569 (n + 1)

end A174569

/-!
# A174570: Numbers k such that sum of squares of factorials of digits of k is a power of 2.

The programs for A174570, there is no canonical definition to state claims against.
-/

/-! ## A174570.P11472403926972509562

`∩[A174569(n+1), A272322(n+1)]`
-/

namespace A174570.P11472403926972509562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272322 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174570.P11472403926972509562

/-!
# A174571: a(4n)=n, a(4n+1)=4, a(4n+2)=1, a(4n+3)=4.

The programs for A174571, the canonical program `A174571.P3761075605204520371` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174571 has offset 0).

The definition of A174571 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174571.P3761075605204520371

`2*a(n-4)-a(n-8)` with `a(0)=0, a(1)=4, a(2)=1, a(3)=4, a(4)=1, a(5)=4, a(6)=1, a(7)=4`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174571

/-- `2*a(n-4)-a(n-8)` -/
def P3761075605204520371.Spec : Prop :=
  ∀ n, P3761075605204520371.a n = A174571 n

theorem P3761075605204520371.correct : P3761075605204520371.Spec := by
  intro n
  simp only [A174571]

end A174571

/-! ## A174571.P9234169323185440197

`ogf((4x+x^2+4x^3+x^4-4x^5-x^6-4x^7)/(1-2x^4+x^8))`
-/

namespace A174571.P9234169323185440197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 1, 4, 1, -4, -1, -4] [1, 0, 0, 0, -2, 0, 0, 0, 1] n

end

end A174571.P9234169323185440197

namespace A174571

/-- `ogf((4x+x^2+4x^3+x^4-4x^5-x^6-4x^7)/(1-2x^4+x^8))` -/
def P9234169323185440197.Spec : Prop :=
  ∀ n, P9234169323185440197.a n = A174571 n

/-- Found by the tactic `generating_function`. -/
theorem P9234169323185440197.correct : P9234169323185440197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174571, Nat.add_sub_cancel, A174571.P9234169323185440197.a, A174571.P3761075605204520371.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174571

/-! ## A174571.P18282354400535970663

`A188134(gcd(n², ∑[and(4, n²)]))`
-/

namespace A174571.P18282354400535970663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 4 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188134 (Nat.gcd (n ^ 2) (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A174571.P18282354400535970663

namespace A174571

/-- `A188134(gcd(n², ∑[and(4, n²)]))` -/
def P18282354400535970663.Spec : Prop :=
  ∀ n, P18282354400535970663.a n = A174571 n

end A174571

/-! ## A174571.P1695436228042758059

`A006370(gcd(n, A004524(n)))`
-/

namespace A174571.P1695436228042758059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (Int.gcd (n : ℤ) (A004524 n))

end

end A174571.P1695436228042758059

namespace A174571

/-- `A006370(gcd(n, A004524(n)))` -/
def P1695436228042758059.Spec : Prop :=
  ∀ n, P1695436228042758059.a n = A174571 n

end A174571

/-! ## A174571.P7617119647064451819

`gcd(n+1-A097362(A097362(n+1)), and(n, n+1))`
-/

namespace A174571.P7617119647064451819
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n + 1 : ℤ) - A097362 (A097362 (n + 1)).toNat) (Nat.land n (n + 1) : ℤ)

end

end A174571.P7617119647064451819

namespace A174571

/-- `gcd(n+1-A097362(A097362(n+1)), and(n, n+1))` -/
def P7617119647064451819.Spec : Prop :=
  ∀ n, (P7617119647064451819.a n : ℤ) = A174571 n

end A174571

/-! ## A174571.P17930128002071443238

`A057979(A057979(n+1)+A000034(n)^3)`
-/

namespace A174571.P17930128002071443238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A057979 (n + 1) + A000034 n ^ 3).toNat

end

end A174571.P17930128002071443238

namespace A174571

/-- `A057979(A057979(n+1)+A000034(n)^3)` -/
def P17930128002071443238.Spec : Prop :=
  ∀ n, P17930128002071443238.a n = A174571 n

end A174571

/-! ## A174571.P5180634908996707509

`A174239(n+3)-A029579(A026741(n))`
-/

namespace A174571.P5180634908996707509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174239 (n + 3) - A029579 (A026741 n).toNat

end

end A174571.P5180634908996707509

namespace A174571

/-- `A174239(n+3)-A029579(A026741(n))` -/
def P5180634908996707509.Spec : Prop :=
  ∀ n, P5180634908996707509.a n = A174571 n

end A174571

/-!
# A174572: Highly abundant odd numbers: odd n such that sigma(n) is a record.

The programs for A174572, there is no canonical definition to state claims against.
-/

/-! ## A174572.P16207246614583054154

`record[A171435(or(2, A128689(n+1)))]`
-/

namespace A174572.P16207246614583054154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (Int.lor 2 (A128689 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174572.P16207246614583054154

/-! ## A174572.P17944327039576423100

`record[A302044(A128689(2+n))]`
-/

namespace A174572.P17944327039576423100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (A128689 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174572.P17944327039576423100

/-! ## A174572.P5827419140349156783

`record[A246277(A128689(3+n))]`
-/

namespace A174572.P5827419140349156783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (A128689 (3 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174572.P5827419140349156783

/-! ## A174572.P12701756520062464315

`record[A032742(or(2, A128689(n+1)))]`
-/

namespace A174572.P12701756520062464315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (Int.lor 2 (A128689 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174572.P12701756520062464315

/-! ## A174572.P15754320414960873724

`record[A004525(A128689(A037037(n+1)))]`
-/

namespace A174572.P15754320414960873724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A128689 (A037037 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174572.P15754320414960873724

/-!
# A174573: Partial sums of A049369.

The programs for A174573, there is no canonical definition to state claims against.
-/

/-! ## A174573.P1863545480040442487

`∑[A049369(1+n)]`
-/

namespace A174573.P1863545480040442487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049369 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174573.P1863545480040442487

/-! ## A174573.P3118616460034895966

`Δ[A173310(n)]-1`
-/

namespace A174573.P3118616460034895966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A174573.P3118616460034895966

/-! ## A174573.P5182954622128928376

`∑[abs(Δ[A005470(n)])]`
-/

namespace A174573.P5182954622128928376
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005470 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174573.P5182954622128928376

/-! ## A174573.P1496798539158827285

`A005470(1+n)-1`
-/

namespace A174573.P1496798539158827285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005470 (1 + n) - 1

end

end A174573.P1496798539158827285

/-! ## A174573.P14808032645336869068

`record[Δ[A005470(∑[n+1]%(n+2))]]`
-/

namespace A174573.P14808032645336869068
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005470 ((∑ j ∈ Finset.range (n + 1), f3 j) % (n + 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174573.P14808032645336869068

/-!
# A174574: Partial sums of A065363.

The programs for A174574, the canonical program `A174574.P9281296430949688215` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174574 has offset 0).

The definition of A174574 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174574.P9281296430949688215

`a(n-1)+A065363(n)` with `a(0)=0`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A174574

/-- `a(n-1)+A065363(n)` -/
def P9281296430949688215.Spec : Prop :=
  ∀ n, P9281296430949688215.a n = A174574 n

theorem P9281296430949688215.correct : P9281296430949688215.Spec := by
  intro n
  simp only [A174574]

end A174574

/-! ## A174574.P12814506489224710610

`∑[n-∑[val((1-2*n)², 3)]]`
-/

namespace A174574.P12814506489224710610
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((1 - (2 * n : ℤ)) ^ 2).toNat 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P12814506489224710610

namespace A174574

/-- `∑[n-∑[val((1-2*n)², 3)]]` -/
def P12814506489224710610.Spec : Prop :=
  ∀ n, P12814506489224710610.a n = A174574 n

end A174574

/-! ## A174574.P18026544445324690183

`∑[A065363(n)]`
-/

namespace A174574.P18026544445324690183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P18026544445324690183

namespace A174574

/-- `∑[A065363(n)]` -/
def P18026544445324690183.Spec : Prop :=
  ∀ n, P18026544445324690183.a n = A174574 n

end A174574

/-! ## A174574.P12352813379120958912

`n-A343754(n)`
-/

namespace A174574.P12352813379120958912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A343754 n

end

end A174574.P12352813379120958912

namespace A174574

/-- `n-A343754(n)` -/
def P12352813379120958912.Spec : Prop :=
  ∀ n, P12352813379120958912.a n = A174574 n

/-- Found by the tactic `unfold_references`. -/
theorem P12352813379120958912.correct : P12352813379120958912.Spec := by
  intro n
  simp only [A174574, Nat.add_sub_cancel, A174574.P12352813379120958912.a, A174574.P9281296430949688215.a, A065363, A065363.P10338292447349607337.a, A343754, A343754.P7504119164661584635.a, A053735, A053735.P3640341592284089632.a, A054861, A054861.P6137810495506521191.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A174574

/-! ## A174574.P3720208602658383460

`∑[A350229(n)-n]`
-/

namespace A174574.P3720208602658383460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350229 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P3720208602658383460

namespace A174574

/-- `∑[A350229(n)-n]` -/
def P3720208602658383460.Spec : Prop :=
  ∀ n, P3720208602658383460.a n = A174574 n

end A174574

/-! ## A174574.P2237008311656709060

`∑[n-∑[2*A253786(n)]]`
-/

namespace A174574.P2237008311656709060
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A253786 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P2237008311656709060

namespace A174574

/-- `∑[n-∑[2*A253786(n)]]` -/
def P2237008311656709060.Spec : Prop :=
  ∀ n, P2237008311656709060.a n = A174574 n

end A174574

/-! ## A174574.P15579966597273903056

`∑[A134024(n)-A134022(n)]`
-/

namespace A174574.P15579966597273903056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134024 n - A134022 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P15579966597273903056

namespace A174574

/-- `∑[A134024(n)-A134022(n)]` -/
def P15579966597273903056.Spec : Prop :=
  ∀ n, P15579966597273903056.a n = A174574 n

end A174574

/-! ## A174574.P12310457548157031434

`∑[2*A134024(n)-A005812(n)]`
-/

namespace A174574.P12310457548157031434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A134024 n - A005812 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P12310457548157031434

namespace A174574

/-- `∑[2*A134024(n)-A005812(n)]` -/
def P12310457548157031434.Spec : Prop :=
  ∀ n, P12310457548157031434.a n = A174574 n

end A174574

/-! ## A174574.P9314929747756357297

`∑[A065359(A006288(n))]`
-/

namespace A174574.P9314929747756357297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065359 (A006288 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P9314929747756357297

namespace A174574

/-- `∑[A065359(A006288(n))]` -/
def P9314929747756357297.Spec : Prop :=
  ∀ n, P9314929747756357297.a n = A174574 n

end A174574

/-! ## A174574.P525861145344168360

`∑[A053735(2*n)-A053735(n)]`
-/

namespace A174574.P525861145344168360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (2 * n) - A053735 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P525861145344168360

namespace A174574

/-- `∑[A053735(2*n)-A053735(n)]` -/
def P525861145344168360.Spec : Prop :=
  ∀ n, P525861145344168360.a n = A174574 n

end A174574

/-! ## A174574.P18036440517998928874

`∑[A096288(2*n)-A096288(n)]`
-/

namespace A174574.P18036440517998928874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096288 (2 * n) - A096288 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P18036440517998928874

namespace A174574

/-- `∑[A096288(2*n)-A096288(n)]` -/
def P18036440517998928874.Spec : Prop :=
  ∀ n, P18036440517998928874.a n = A174574 n

end A174574

/-! ## A174574.P9395412216233681311

`∑[A180017(2*n)-A180017(n)]`
-/

namespace A174574.P9395412216233681311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180017 (2 * n) - A180017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174574.P9395412216233681311

namespace A174574

/-- `∑[A180017(2*n)-A180017(n)]` -/
def P9395412216233681311.Spec : Prop :=
  ∀ n, P9395412216233681311.a n = A174574 n

end A174574

/-! ## A174574.P15214169010401287802

`n-val(A131889(n), 3)`
-/

namespace A174574.P15214169010401287802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.valuation (A131889 n).toNat 3 : ℤ)

end

end A174574.P15214169010401287802

namespace A174574

/-- `n-val(A131889(n), 3)` -/
def P15214169010401287802.Spec : Prop :=
  ∀ n, P15214169010401287802.a n = A174574 n

end A174574

/-!
# A174575: a(n) = floor( (alpha^n-beta^n)/(alpha-beta) ), where alpha=(1 + 3^(1/4))/2 and beta = (1 - 3^(1/4))/2.

The programs for A174575, there is no canonical definition to state claims against.
-/

/-! ## A174575.P14724895029224393509

`row(A103221(∑[A072493(n+1)]))`
-/

namespace A174575.P14724895029224393509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072493 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A103221 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A174575.P14724895029224393509

/-! ## A174575.P14492167325846232527

`A204551(A114736(n))%A002878(n)`
-/

namespace A174575.P14492167325846232527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A204551 (A114736 n).toNat) (A002878 n)

end

end A174575.P14492167325846232527

/-! ## A174575.P8805421637427774371

`ceil(A001109(n)/A096267(n+1))`
-/

namespace A174575.P8805421637427774371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001109 n : ℚ) / (A096267 (n + 1) : ℚ)⌉

end

end A174575.P8805421637427774371

/-! ## A174575.P9916581828559474108

`A008621(A000700(2*(n+1)))%A120924(2*(n+1))`
-/

namespace A174575.P9916581828559474108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008621 (A000700 (2 * (n + 1))).toNat) (A120924 (2 * (n + 1)))

end

end A174575.P9916581828559474108

/-! ## A174575.P5945547146830379536

`A048766(floor(sqrt(A084081(n))))`
-/

namespace A174575.P5945547146830379536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (Int.sqrt (A084081 n)).toNat

end

end A174575.P5945547146830379536

/-!
# A174576: a(n) = Floor[(alpha^n-beta^n)(alpha-beta)], with alpha = (1 + Sqrt(a0))/2; beta = (1 - Sqrt(a0))/2; a0=(1 + Sqrt(5))/2.

The programs for A174576, there is no canonical definition to state claims against.
-/

/-! ## A174576.P15747184485739921711

`A048766(round(A001634(n)/3))`
-/

namespace A174576.P15747184485739921711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (SequenceMachineLib.roundAway ((A001634 n : ℚ) / 3)).toNat

end

end A174576.P15747184485739921711

/-! ## A174576.P11509614023255608777

`A048766(A216656(n+1))%(n+1)`
-/

namespace A174576.P11509614023255608777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048766 (A216656 (n + 1)).toNat) (n + 1 : ℤ)

end

end A174576.P11509614023255608777

/-!
# A174577: Expansion of 1/(1-x^2-x^3+x^7-x^8+x^10).

The programs for A174577, the canonical program `A174577.P8632890173970670664` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174577 has offset 0).

The definition of A174577 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^2-x^3+x^7-x^8+x^10))` (program `A174577.P8632890173970670664`, by `A174577.P8632890173970670664.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174577.P8632890173970670664

`ogf(1/(1-x^2-x^3+x^7-x^8+x^10))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174577

/-- `ogf(1/(1-x^2-x^3+x^7-x^8+x^10))` -/
def P8632890173970670664.Spec : Prop :=
  ∀ n, P8632890173970670664.a n = A174577 n

theorem P8632890173970670664.correct : P8632890173970670664.Spec := by
  intro n
  simp only [A174577]

end A174577

/-! ## A174577.P13621693957498328285

`A245369(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A174577.P13621693957498328285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A245369 n + a (n - 2)

end

end A174577.P13621693957498328285

namespace A174577

/-- `A245369(n)+a(n-2)` -/
def P13621693957498328285.Spec : Prop :=
  ∀ n, P13621693957498328285.a n = A174577 n

end A174577

/-! ## A174577.P5313597147106783072

`∑[A245369(n)-a(n-A000038(n)-1)]` with `a(0)=1`
-/

namespace A174577.P5313597147106783072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A245369 n - f1 ((n : ℤ) - A000038 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174577.P5313597147106783072

namespace A174577

/-- `∑[A245369(n)-a(n-A000038(n)-1)]` -/
def P5313597147106783072.Spec : Prop :=
  ∀ n, P5313597147106783072.a n = A174577 n

end A174577

/-!
# A174578: Expansion of g.f.: -1/(-1 + x + x^4 - x^10 + x^13 + x^14).

The programs for A174578, the canonical program `A174578.P12509187245335039130` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174578 has offset 0).

The definition of A174578 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^4+x^10-x^13-x^14))` (program `A174578.P12509187245335039130`, by `A174578.P12509187245335039130.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174578.P12509187245335039130

`ogf(1/(1-x-x^4+x^10-x^13-x^14))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174578

/-- `ogf(1/(1-x-x^4+x^10-x^13-x^14))` -/
def P12509187245335039130.Spec : Prop :=
  ∀ n, P12509187245335039130.a n = A174578 n

theorem P12509187245335039130.correct : P12509187245335039130.Spec := by
  intro n
  simp only [A174578]

end A174578

/-! ## A174578.P1108506779251424799

`A356944(A160333(n))`
-/

namespace A174578.P1108506779251424799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356944 (A160333 n).toNat

end

end A174578.P1108506779251424799

namespace A174578

/-- `A356944(A160333(n))` -/
def P1108506779251424799.Spec : Prop :=
  ∀ n, P1108506779251424799.a n = A174578 n

end A174578

/-! ## A174578.P16750403954898492892

`A357875(A160333(n)%A022127(n))`
-/

namespace A174578.P16750403954898492892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357875 (Int.tmod (A160333 n) (A022127 n)).toNat

end

end A174578.P16750403954898492892

namespace A174578

/-- `A357875(A160333(n)%A022127(n))` -/
def P16750403954898492892.Spec : Prop :=
  ∀ n, P16750403954898492892.a n = A174578 n

end A174578

/-!
# A174579: Number of spanning trees in the n-triangular grid graph.

The programs for A174579, there is no canonical definition to state claims against.
-/

/-! ## A174579.P16126030834822419409

`A000244(n)*A351888(n+1)`
-/

namespace A174579.P16126030834822419409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A351888 (n + 1)

end

end A174579.P16126030834822419409

/-! ## A174579.P7403594146759113294

`∑[A025192(n)]*A351888(n+1)`
-/

namespace A174579.P7403594146759113294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A351888 (n + 1)

end

end A174579.P7403594146759113294

/-! ## A174579.P10265583067987502510

`Δ[A003462(n)]*A351888(n+1)`
-/

namespace A174579.P10265583067987502510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A351888 (n + 1)

end

end A174579.P10265583067987502510

/-! ## A174579.P4852325224705931489

`record[A175840(n)]*A351888(n+1)`
-/

namespace A174579.P4852325224705931489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175840 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A351888 (n + 1)

end

end A174579.P4852325224705931489

/-! ## A174579.P6114634504634942145

`A175840(A000217(n))*A351888(n+1)`
-/

namespace A174579.P6114634504634942145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175840 (A000217 n).toNat * A351888 (n + 1)

end

end A174579.P6114634504634942145

/-!
# A174583: a(k) is the least n such that the concatenation (n - k)"n is a prime number, for k >= 0.

The programs for A174583, there is no canonical definition to state claims against.
-/

/-! ## A174583.P14278502491886038450

`A032662(n)+n`
-/

namespace A174583.P14278502491886038450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032662 n + (n : ℤ)

end

end A174583.P14278502491886038450

/-! ## A174583.P17547566134005670660

`A011776(A032663(1+n)-n)+n`
-/

namespace A174583.P17547566134005670660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (A032663 (1 + n) - (n : ℤ)).toNat + (n : ℤ)

end

end A174583.P17547566134005670660

/-! ## A174583.P3815873631401938585

`A033676(A032663(1+n)-n)+n`
-/

namespace A174583.P3815873631401938585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A032663 (1 + n) - (n : ℤ)).toNat + (n : ℤ)

end

end A174583.P3815873631401938585

/-! ## A174583.P2733615986318318144

`A051119(A032663(n+1)-n)+n`
-/

namespace A174583.P2733615986318318144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051119 (A032663 (n + 1) - (n : ℤ)).toNat + (n : ℤ)

end

end A174583.P2733615986318318144

/-! ## A174583.P8513492803498429034

`A052126(A032663(n+1)-n)+n`
-/

namespace A174583.P8513492803498429034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A032663 (n + 1) - (n : ℤ)).toNat + (n : ℤ)

end

end A174583.P8513492803498429034

/-! ## A174583.P14544651445526507311

`A052128(A032663(n+1)-n)+n`
-/

namespace A174583.P14544651445526507311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052128 (A032663 (n + 1) - (n : ℤ)).toNat + (n : ℤ)

end

end A174583.P14544651445526507311

/-! ## A174583.P10149672220360455616

`A123492(A123492(n))-A001489(A032662(n))`
-/

namespace A174583.P10149672220360455616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123492 (A123492 n).toNat - A001489 (A032662 n).toNat

end

end A174583.P10149672220360455616

/-!
# A174586: Number of n X n (0,1) matrices with two 1's in each row having positive permanent.

The programs for A174586, there is no canonical definition to state claims against.
-/

/-! ## A174586.P9146437015898282968

`A051493(A047993(n+1)+A001720(n+4))`
-/

namespace A174586.P9146437015898282968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051493 (A047993 (n + 1) + A001720 (n + 4)).toNat

end

end A174586.P9146437015898282968

/-!
# A174587: Triangle read by rows: T(n,k) = S(n,k) - S(n,0) + 1 where S(n,k) = Sum_{j=0..n} (-1)^j * (k-j)^n * Eulerian1(n+1, j) with S(0,k)=1.

The programs for A174587, there is no canonical definition to state claims against.
-/

/-! ## A174587.P1661174858592100258

`A251551(A172378(n+1)+1)`
-/

namespace A174587.P1661174858592100258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251551 (A172378 (n + 1) + 1).toNat

end

end A174587.P1661174858592100258

/-! ## A174587.P2043270477825412859

`and(A015143(n), A047369(A001572(n)))`
-/

namespace A174587.P2043270477825412859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A015143 n) (A047369 (A001572 n).toNat)

end

end A174587.P2043270477825412859

/-! ## A174587.P1158299685214772371

`A364722(A086617(n)^(A086617(n)-1))`
-/

namespace A174587.P1158299685214772371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364722 (SequenceMachineLib.roundAway ((A086617 n : ℚ) ^ (A086617 n - 1 : ℤ))).toNat

end

end A174587.P1158299685214772371

/-! ## A174587.P2737740987417544243

`A246674(A341531(n)²)`
-/

namespace A174587.P2737740987417544243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246674 (A341531 n ^ 2).toNat

end

end A174587.P2737740987417544243

/-! ## A174587.P1879521565317874390

`A248601(A279787(n+1))`
-/

namespace A174587.P1879521565317874390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248601 (A279787 (n + 1)).toNat

end

end A174587.P1879521565317874390

/-!
# A174588: Triangle read by rows: T(n,k) = S(n,k) - S(n,0) + 1 where S(n,k) = Sum_{j=0..n} (-1)^j * (k-j)^n * binomial(n, j)* Eulerian1(n+1, j) with S(0,k)=1.

The programs for A174588, there is no canonical definition to state claims against.
-/

/-! ## A174588.P1388279821508177636

`A008621(A158303(n)!)`
-/

namespace A174588.P1388279821508177636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (Nat.factorial (A158303 n).toNat)

end

end A174588.P1388279821508177636

/-! ## A174588.P14325129410069863448

`A241985(A134409(floor(n/ϕ)!))`
-/

namespace A174588.P14325129410069863448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241985 (A134409 (Nat.factorial ⌊(n : ℝ) / Real.goldenRatio⌋.toNat)).toNat

end

end A174588.P14325129410069863448

/-! ## A174588.P7338171069710225095

`A038502(A102877(n*A173920(n)))`
-/

namespace A174588.P7338171069710225095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038502 (A102877 ((n : ℤ) * A173920 n).toNat).toNat

end

end A174588.P7338171069710225095

/-!
# A174589: Number of directed Hamiltonian cycles in the n X n X n triangular grid.

The programs for A174589, there is no canonical definition to state claims against.
-/

/-! ## A174589.P7805034789885615354

`A040000(n)*A112676(n+1)`
-/

namespace A174589.P7805034789885615354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A112676 (n + 1)

end

end A174589.P7805034789885615354

/-! ## A174589.P1439588309964359640

`A036452(n+1)*A112676(n+1)`
-/

namespace A174589.P1439588309964359640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036452 (n + 1) * A112676 (n + 1)

end

end A174589.P1439588309964359640

/-! ## A174589.P755582963695128844

`((A377673(n+1)-1)%2+1)*A112676(n+1)`
-/

namespace A174589.P755582963695128844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A377673 (n + 1) - 1) 2 + 1) * A112676 (n + 1)

end

end A174589.P755582963695128844

/-! ## A174589.P9543431005527521096

`A014963(A001316(n))*A112676(n+1)`
-/

namespace A174589.P9543431005527521096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A001316 n).toNat * A112676 (n + 1)

end

end A174589.P9543431005527521096

/-!
# A174590: a(n) = (k-1)/lambda(k), the index of the n-th Carmichael number k.

The programs for A174590, there is no canonical definition to state claims against.
-/

/-! ## A174590.P1743614818386122051

`(A002997(n+1)-1)/A306414(n+1)`
-/

namespace A174590.P1743614818386122051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002997 (n + 1) - 1 : ℚ) / (A306414 (n + 1) : ℚ)

end

end A174590.P1743614818386122051

/-! ## A174590.P9036450374692172429

`floor(A002997(n+1)/A306414(n+1))`
-/

namespace A174590.P9036450374692172429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002997 (n + 1) : ℚ) / (A306414 (n + 1) : ℚ)⌋

end

end A174590.P9036450374692172429

/-! ## A174590.P11312824858842726487

`round(A002997(A000027(n+1))/A306414(n+1))`
-/

namespace A174590.P11312824858842726487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A002997 (A000027 (n + 1)).toNat : ℚ) / (A306414 (n + 1) : ℚ))

end

end A174590.P11312824858842726487

/-! ## A174590.P16789099077435797537

`floor(A081703(n+1)*A141710(n+1)/A306414(n+1))`
-/

namespace A174590.P16789099077435797537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A081703 (n + 1) * A141710 (n + 1) : ℚ) / (A306414 (n + 1) : ℚ)⌋

end

end A174590.P16789099077435797537

/-! ## A174590.P8023298920156383912

`(∪[A087788(n+1), A141711(n+1)]-1)/A306414(n+1)`
-/

namespace A174590.P8023298920156383912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087788 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141711 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1 : ℚ) / (A306414 (n + 1) : ℚ)

end

end A174590.P8023298920156383912

/-!
# A174592: Numbers n such that n^2 + 2*(n+2)^2 is a square.

The programs for A174592, the canonical program `A174592.P9457635710116252661` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174592 has offset 1).

The definition of A174592 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174592.P16854981326680490069

`ogf((2+16x-2x^2)/(1-15x+15x^2-x^3))`
-/

namespace A174592.P16854981326680490069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 16, -2] [1, -15, 15, -1] n

end

end A174592.P16854981326680490069

namespace A174592

/-- `ogf((2+16x-2x^2)/(1-15x+15x^2-x^3))` -/
def P16854981326680490069.Spec : Prop :=
  ∀ n, P16854981326680490069.a n = A174592 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16854981326680490069.correct : P16854981326680490069.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174592, Nat.add_sub_cancel, A174592.P16854981326680490069.a, A174592.P9457635710116252661.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174592

/-! ## A174592.P9457635710116252661

`15*a(n-1)-15*a(n-2)+a(n-3)` with `a(0)=2, a(1)=46, a(2)=658`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174592

/-- `15*a(n-1)-15*a(n-2)+a(n-3)` -/
def P9457635710116252661.Spec : Prop :=
  ∀ n, P9457635710116252661.a n = A174592 (n + 1)

theorem P9457635710116252661.correct : P9457635710116252661.Spec := by
  intro n
  simp only [A174592, Nat.add_sub_cancel]

end A174592

/-! ## A174592.P691616585342767941

`A239450(n+2)-1`
-/

namespace A174592.P691616585342767941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239450 (n + 2) - 1

end

end A174592.P691616585342767941

namespace A174592

/-- `A239450(n+2)-1` -/
def P691616585342767941.Spec : Prop :=
  ∀ n, P691616585342767941.a n = A174592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P691616585342767941.correct : P691616585342767941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174592] [A174592.P691616585342767941.a, A174592.P9457635710116252661.a] [A239450, A239450.P13853442307730766420.a]

end A174592

/-! ## A174592.P7673592467983843243

`2*A217233(Δ[n²])`
-/

namespace A174592.P7673592467983843243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A217233 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A174592.P7673592467983843243

namespace A174592

/-- `2*A217233(Δ[n²])` -/
def P7673592467983843243.Spec : Prop :=
  ∀ n, P7673592467983843243.a n = A174592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7673592467983843243.correct : P7673592467983843243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174592] [A174592.P7673592467983843243.f1, A174592.P7673592467983843243.a, A174592.P9457635710116252661.a] [A217233, A217233.P16953981567978296025.a]

end A174592

/-! ## A174592.P11816893951208644465

`2*(A081065(n+1)-1)`
-/

namespace A174592.P11816893951208644465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A081065 (n + 1) - 1)

end

end A174592.P11816893951208644465

namespace A174592

/-- `2*(A081065(n+1)-1)` -/
def P11816893951208644465.Spec : Prop :=
  ∀ n, P11816893951208644465.a n = A174592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11816893951208644465.correct : P11816893951208644465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174592] [A174592.P11816893951208644465.a, A174592.P9457635710116252661.a] [A081065, A081065.P526074215347818451.a]

end A174592

/-! ## A174592.P1935978493558219746

`∑[2*A003699(2*n+1)]`
-/

namespace A174592.P1935978493558219746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003699 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174592.P1935978493558219746

namespace A174592

/-- `∑[2*A003699(2*n+1)]` -/
def P1935978493558219746.Spec : Prop :=
  ∀ n, P1935978493558219746.a n = A174592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1935978493558219746.correct : P1935978493558219746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174592] [A174592.P1935978493558219746.f1, A174592.P1935978493558219746.a, A174592.P9457635710116252661.a] [A003699, A003699.P12714379156896456777.a]

end A174592

/-! ## A174592.P14020261170378022872

`2*(2*A046174(n+1)-1)`
-/

namespace A174592.P14020261170378022872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A046174 (n + 1) - 1)

end

end A174592.P14020261170378022872

namespace A174592

/-- `2*(2*A046174(n+1)-1)` -/
def P14020261170378022872.Spec : Prop :=
  ∀ n, P14020261170378022872.a n = A174592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14020261170378022872.correct : P14020261170378022872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174592] [A174592.P14020261170378022872.a, A174592.P9457635710116252661.a] [A046174, A046174.P17970074796578722677.a]

end A174592

/-! ## A174592.P7465755486501048630

`2*(A028231(n)+A001353(n)²)`
-/

namespace A174592.P7465755486501048630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A028231 n + A001353 n ^ 2)

end

end A174592.P7465755486501048630

namespace A174592

/-- `2*(A028231(n)+A001353(n)²)` -/
def P7465755486501048630.Spec : Prop :=
  ∀ n, P7465755486501048630.a n = A174592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7465755486501048630.correct : P7465755486501048630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174592] [A174592.P7465755486501048630.a, A174592.P9457635710116252661.a] [A001353, A001353.P13512861713370832559.a, A028231, A028231.P16425202620939525785.a]

end A174592

/-! ## A174592.P2753618156566882296

`A011916(n+1)+A011916(n)-1`
-/

namespace A174592.P2753618156566882296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011916 (n + 1) + (A011916 n - 1)

end

end A174592.P2753618156566882296

namespace A174592

/-- `A011916(n+1)+A011916(n)-1` -/
def P2753618156566882296.Spec : Prop :=
  ∀ n, P2753618156566882296.a n = A174592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2753618156566882296.correct : P2753618156566882296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174592] [A174592.P2753618156566882296.a, A174592.P9457635710116252661.a] [A011916, A011916.P8208383540912210976.a]

end A174592

/-! ## A174592.P15020673165844566076

`2*(A045899(n+1)+A028230(n+1))`
-/

namespace A174592.P15020673165844566076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A045899 (n + 1) + A028230 (n + 1))

end

end A174592.P15020673165844566076

namespace A174592

/-- `2*(A045899(n+1)+A028230(n+1))` -/
def P15020673165844566076.Spec : Prop :=
  ∀ n, P15020673165844566076.a n = A174592 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15020673165844566076.correct : P15020673165844566076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174592] [A174592.P15020673165844566076.a, A174592.P9457635710116252661.a] [A028230, A028230.P9524290425764873719.a, A045899, A045899.P14501878135953602085.a]

end A174592

/-!
# A174595: a(n) = 5*n^2/8 - n + 1/2 + (-1)^n*(-3*n^2/8 + n - 1/2).

The programs for A174595, the canonical program `A174595.P557388260933148411` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174595 has offset 0).

The definition of A174595 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*n²/8-n+1/2+(-1)^n*(-3*n²/8+n-1/2)` (program `A174595.P9969445398010566645`, by `A174595.P9969445398010566645.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174595.P6391417224158183441

`ogf((x^2+4x^3+x^4+4x^5)/(1-3x^2+3x^4-x^6))`
-/

namespace A174595.P6391417224158183441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 4, 1, 4] [1, 0, -3, 0, 3, 0, -1] n

end

end A174595.P6391417224158183441

namespace A174595

/-- `ogf((x^2+4x^3+x^4+4x^5)/(1-3x^2+3x^4-x^6))` -/
def P6391417224158183441.Spec : Prop :=
  ∀ n, P6391417224158183441.a n = A174595 n

/-- Found by the tactic `generating_function`. -/
theorem P6391417224158183441.correct : P6391417224158183441.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174595, Nat.add_sub_cancel, A174595.P6391417224158183441.a, A174595.P557388260933148411.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174595

/-! ## A174595.P557388260933148411

`3*a(n-2)-3*a(n-4)+a(n-6)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=4, a(4)=4, a(5)=16`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174595

/-- `3*a(n-2)-3*a(n-4)+a(n-6)` -/
def P557388260933148411.Spec : Prop :=
  ∀ n, P557388260933148411.a n = A174595 n

theorem P557388260933148411.correct : P557388260933148411.Spec := by
  intro n
  simp only [A174595]

end A174595

/-! ## A174595.P16069440740240178002

`(5*n²-8*n+4-(-1)^n*(3*n²-8*n+4))/8`
-/

namespace A174595.P16069440740240178002
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * n ^ 2 : ℤ) - (8 * n : ℤ) + 4 - (-1) ^ n * ((3 * n ^ 2 : ℤ) - (8 * n : ℤ) + 4) : ℚ) / 8

end

end A174595.P16069440740240178002

namespace A174595

/-- `(5*n²-8*n+4-(-1)^n*(3*n²-8*n+4))/8` -/
def P16069440740240178002.Spec : Prop :=
  ∀ n, P16069440740240178002.a n = (A174595 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16069440740240178002.correct : P16069440740240178002.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp [A174595, Nat.add_sub_cancel, A174595.P16069440740240178002.a, A174595.P557388260933148411.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 6 =>
      have h2 := ih (m + 4) (by omega)
      have h4 := ih (m + 2) (by omega)
      have h6 := ih m (by omega)
      simp only [A174595, Nat.add_sub_cancel, A174595.P16069440740240178002.a, A174595.P557388260933148411.a, SequenceMachineLib.memo_apply] at h2 h4 h6 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega, show m + 4 < m + 6 by omega, show m + 2 < m + 6 by omega, show m < m + 6 by omega, ↓reduceIte]
      push_cast at h2 h4 h6 ⊢
      rw [← h2, ← h4, ← h6]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A174595

/-! ## A174595.P9969445398010566645

`5*n²/8-n+1/2+(-1)^n*(-3*n²/8+n-1/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A174595.P9969445398010566645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * n ^ 2 : ℚ) / 8 - (n : ℚ) + (1 : ℚ) / 2 + ((-1) ^ n : ℚ) * (((-3) * (n ^ 2 : ℤ) : ℚ) / 8 + (n : ℚ) - (1 : ℚ) / 2)

end

end A174595.P9969445398010566645

namespace A174595

/-- `5*n²/8-n+1/2+(-1)^n*(-3*n²/8+n-1/2)` -/
def P9969445398010566645.Spec : Prop :=
  ∀ n, P9969445398010566645.a n = (A174595 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9969445398010566645.correct : P9969445398010566645.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp [A174595, Nat.add_sub_cancel, A174595.P9969445398010566645.a, A174595.P557388260933148411.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 6 =>
      have h2 := ih (m + 4) (by omega)
      have h4 := ih (m + 2) (by omega)
      have h6 := ih m (by omega)
      simp only [A174595, Nat.add_sub_cancel, A174595.P9969445398010566645.a, A174595.P557388260933148411.a, SequenceMachineLib.memo_apply] at h2 h4 h6 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega, show m + 4 < m + 6 by omega, show m + 2 < m + 6 by omega, show m < m + 6 by omega, ↓reduceIte]
      push_cast at h2 h4 h6 ⊢
      rw [← h2, ← h4, ← h6]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A174595

/-! ## A174595.P13964054834183259847

`A029578(n)²`
-/

namespace A174595.P13964054834183259847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 n ^ 2

end

end A174595.P13964054834183259847

namespace A174595

/-- `A029578(n)²` -/
def P13964054834183259847.Spec : Prop :=
  ∀ n, P13964054834183259847.a n = A174595 n

end A174595

/-! ## A174595.P4305274625406673699

`floor((1-n)/gcd(2, n))²`
-/

namespace A174595.P4305274625406673699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 - (n : ℤ) : ℚ) / (Nat.gcd 2 n : ℚ)⌋ ^ 2

end

end A174595.P4305274625406673699

namespace A174595

/-- `floor((1-n)/gcd(2, n))²` -/
def P4305274625406673699.Spec : Prop :=
  ∀ n, P4305274625406673699.a n = A174595 n

end A174595

/-! ## A174595.P3042437176453494001

`floor((n-1)/or(n, -2))²`
-/

namespace A174595.P3042437176453494001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ)⌋ ^ 2

end

end A174595.P3042437176453494001

namespace A174595

/-- `floor((n-1)/or(n, -2))²` -/
def P3042437176453494001.Spec : Prop :=
  ∀ n, P3042437176453494001.a n = A174595 n

end A174595

/-! ## A174595.P7487350608156067336

`(1-lcm(2, xor(n, -2))/2)²`
-/

namespace A174595.P7487350608156067336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - (Int.lcm 2 (Int.xor (n : ℤ) (-2)) : ℚ) / 2) ^ 2

end

end A174595.P7487350608156067336

namespace A174595

/-- `(1-lcm(2, xor(n, -2))/2)²` -/
def P7487350608156067336.Spec : Prop :=
  ∀ n, P7487350608156067336.a n = (A174595 n : ℚ)

end A174595

/-! ## A174595.P16865227810355439188

`floor((n-1)/(and(1, n)-2))²`
-/

namespace A174595.P16865227810355439188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / ((Nat.land 1 n : ℤ) - 2 : ℚ)⌋ ^ 2

end

end A174595.P16865227810355439188

namespace A174595

/-- `floor((n-1)/(and(1, n)-2))²` -/
def P16865227810355439188.Spec : Prop :=
  ∀ n, P16865227810355439188.a n = A174595 n

end A174595

/-! ## A174595.P7166240132972169678

`floor(n/2)²*4^(n%2)`
-/

namespace A174595.P7166240132972169678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ ^ 2 * (4 ^ (n % 2) : ℤ)

end

end A174595.P7166240132972169678

namespace A174595

/-- `floor(n/2)²*4^(n%2)` -/
def P7166240132972169678.Spec : Prop :=
  ∀ n, P7166240132972169678.a n = A174595 n

end A174595

/-! ## A174595.P7234931266911927673

`(lcm(2*n, (n+2)²)%(n+1))²`
-/

namespace A174595.P7234931266911927673
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (2 * n) ((n + 2) ^ 2) % (n + 1)) ^ 2

end

end A174595.P7234931266911927673

namespace A174595

/-- `(lcm(2*n, (n+2)²)%(n+1))²` -/
def P7234931266911927673.Spec : Prop :=
  ∀ n, (P7234931266911927673.a n : ℤ) = A174595 n

end A174595

/-! ## A174595.P2076707111696232819

`(gcd(n+1, n+3)*floor(n/2))²`
-/

namespace A174595.P2076707111696232819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.gcd (n + 1) (n + 3) : ℤ) * ⌊(n : ℚ) / 2⌋) ^ 2

end

end A174595.P2076707111696232819

namespace A174595

/-- `(gcd(n+1, n+3)*floor(n/2))²` -/
def P2076707111696232819.Spec : Prop :=
  ∀ n, P2076707111696232819.a n = A174595 n

end A174595

/-! ## A174595.P12164481648260512900

`(1-A029579(n))²`
-/

namespace A174595.P12164481648260512900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A029579 n) ^ 2

end

end A174595.P12164481648260512900

namespace A174595

/-- `(1-A029579(n))²` -/
def P12164481648260512900.Spec : Prop :=
  ∀ n, P12164481648260512900.a n = A174595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12164481648260512900.correct : P12164481648260512900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174595] [A174595.P12164481648260512900.a, A174595.P557388260933148411.a] [A029579, A029579.P18035164306793945485.a]

end A174595

/-! ## A174595.P12779235290672007701

`A008794(n)*A010685(n)`
-/

namespace A174595.P12779235290672007701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 n * A010685 n

end

end A174595.P12779235290672007701

namespace A174595

/-- `A008794(n)*A010685(n)` -/
def P12779235290672007701.Spec : Prop :=
  ∀ n, P12779235290672007701.a n = A174595 n

end A174595

/-! ## A174595.P16000933113032192556

`A000034(n)²*A008794(n)`
-/

namespace A174595.P16000933113032192556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n ^ 2 * A008794 n

end

end A174595.P16000933113032192556

namespace A174595

/-- `A000034(n)²*A008794(n)` -/
def P16000933113032192556.Spec : Prop :=
  ∀ n, P16000933113032192556.a n = A174595 n

end A174595

/-! ## A174595.P768020950479730477

`A004526(n)²*A010685(n)`
-/

namespace A174595.P768020950479730477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n ^ 2 * A010685 n

end

end A174595.P768020950479730477

namespace A174595

/-- `A004526(n)²*A010685(n)` -/
def P768020950479730477.Spec : Prop :=
  ∀ n, P768020950479730477.a n = A174595 n

end A174595

/-! ## A174595.P6288331842096163365

`(A010674(n)+1)*A004526(n)²`
-/

namespace A174595.P6288331842096163365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A010674 n + 1) * A004526 n ^ 2

end

end A174595.P6288331842096163365

namespace A174595

/-- `(A010674(n)+1)*A004526(n)²` -/
def P6288331842096163365.Spec : Prop :=
  ∀ n, P6288331842096163365.a n = A174595 n

end A174595

/-! ## A174595.P15671793680162179852

`(A029578(n+1)-A097140(n))*A029578(n)`
-/

namespace A174595.P15671793680162179852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A029578 (n + 1) - A097140 n) * A029578 n

end

end A174595.P15671793680162179852

namespace A174595

/-- `(A029578(n+1)-A097140(n))*A029578(n)` -/
def P15671793680162179852.Spec : Prop :=
  ∀ n, P15671793680162179852.a n = A174595 n

end A174595

/-! ## A174595.P5179613268084886078

`Δ[A211538(n+1)]²`
-/

namespace A174595.P5179613268084886078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A174595.P5179613268084886078

namespace A174595

/-- `Δ[A211538(n+1)]²` -/
def P5179613268084886078.Spec : Prop :=
  ∀ n, P5179613268084886078.a n = A174595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5179613268084886078.correct : P5179613268084886078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174595] [A174595.P5179613268084886078.f1, A174595.P5179613268084886078.a, A174595.P557388260933148411.a] [A211538, A211538.P18207268511497049019.a]

end A174595

/-! ## A174595.P8137952688077636671

`(A057979(n+1)-n)²`
-/

namespace A174595.P8137952688077636671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057979 (n + 1) - (n : ℤ)) ^ 2

end

end A174595.P8137952688077636671

namespace A174595

/-- `(A057979(n+1)-n)²` -/
def P8137952688077636671.Spec : Prop :=
  ∀ n, P8137952688077636671.a n = A174595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8137952688077636671.correct : P8137952688077636671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174595] [A174595.P8137952688077636671.a, A174595.P557388260933148411.a] [A057979, A057979.P16537735927241777837.a]

end A174595

/-!
# A174598: Numbers n with the property that their digital sum is equal to the number of letters in n when spelled out in Spanish.

The programs for A174598, there is no canonical definition to state claims against.
-/

/-! ## A174598.P11492255170786102187

`eq[A007953(n), A011762(n)]`
-/

namespace A174598.P11492255170786102187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011762 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174598.P11492255170786102187

/-! ## A174598.P18304414829385211490

`eq[A011762(n)², A118881(n)]`
-/

namespace A174598.P18304414829385211490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011762 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174598.P18304414829385211490

/-! ## A174598.P8797232789247864771

`eq[2*A011762(n), A169805(n)]`
-/

namespace A174598.P8797232789247864771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011762 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174598.P8797232789247864771

/-! ## A174598.P15205089462314167754

`eq[A004525(A169805(n)), A011762(n)]`
-/

namespace A174598.P15205089462314167754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A169805 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011762 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174598.P15205089462314167754

/-! ## A174598.P2573889389442489077

`eq[A001222(A329562(n)), A011762(n)]`
-/

namespace A174598.P2573889389442489077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A329562 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011762 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174598.P2573889389442489077

/-!
# A174599: Triangle T(n, k) = A154646(n,k) - A154646(n,0) + 1, 0 <= k <= n.

The programs for A174599, the canonical program `A174599.P14823216202927534643` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174599 has offset 0).

The definition of A174599 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174599.P10632828281279765580

`A154646(C(row(n)+1, 2)+col(n))-A154646(C(row(n)+1, 2)+0)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A174599.P10632828281279765580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154646 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) - A154646 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + 0) + 1

end

end A174599.P10632828281279765580

namespace A174599

/-- `A154646(C(row(n)+1, 2)+col(n))-A154646(C(row(n)+1, 2)+0)+1` -/
def P10632828281279765580.Spec : Prop :=
  ∀ n, P10632828281279765580.a n = A174599 n

end A174599

/-! ## A174599.P14823216202927534643

`A225117(A061579(n))+A225117(n)-A137688(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A174599

/-- `A225117(A061579(n))+A225117(n)-A137688(n)` -/
def P14823216202927534643.Spec : Prop :=
  ∀ n, P14823216202927534643.a n = A174599 n

theorem P14823216202927534643.correct : P14823216202927534643.Spec := by
  intro n
  simp only [A174599]

end A174599

/-! ## A174599.P9987303379180928260

`A225117(n)+A225117(A114327(n)+n)-A137688(n)`
-/

namespace A174599.P9987303379180928260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225117 n + A225117 (A114327 n + (n : ℤ)).toNat - A137688 n

end

end A174599.P9987303379180928260

namespace A174599

/-- `A225117(n)+A225117(A114327(n)+n)-A137688(n)` -/
def P9987303379180928260.Spec : Prop :=
  ∀ n, P9987303379180928260.a n = A174599 n

end A174599

/-! ## A174599.P16657205799183500454

`A154646(n)-∏[char[∑[n+1]]+1]`
-/

namespace A174599.P16657205799183500454
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154646 n - ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A174599.P16657205799183500454

namespace A174599

/-- `A154646(n)-∏[char[∑[n+1]]+1]` -/
def P16657205799183500454.Spec : Prop :=
  ∀ n, P16657205799183500454.a n = A174599 n

end A174599

/-! ## A174599.P10526793191339145993

`abs(A137688(n)-A154646(n))`
-/

namespace A174599.P10526793191339145993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A137688 n - A154646 n|

end

end A174599.P10526793191339145993

namespace A174599

/-- `abs(A137688(n)-A154646(n))` -/
def P10526793191339145993.Spec : Prop :=
  ∀ n, P10526793191339145993.a n = A174599 n

end A174599

