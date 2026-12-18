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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B008.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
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
import Seq.Opaque.C023
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A297900: Number of n X n 0..1 arrays with every element equal to 0, 1, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297900, there is no canonical definition to state claims against.
-/

/-! ## A297900.P18160677449771344493

`A297907(∑[4*n]+1)`
-/

namespace A297900.P18160677449771344493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297907 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297900.P18160677449771344493

/-!
# A297901: Number of n X 2 0..1 arrays with every element equal to 0, 1, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297901, the canonical program `A297901.P15289060228377829767` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297901 has offset 1).

The definition of A297901 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 233 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297901.P15289060228377829767

`a(n-1)+3*a(n-2)+8*a(n-3)-4*a(n-4)-16*a(n-5)` with `a(0)=2, a(1)=4, a(2)=3, a(3)=13, a(4)=34, a(5)=73`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297901

/-- `a(n-1)+3*a(n-2)+8*a(n-3)-4*a(n-4)-16*a(n-5)` -/
def P15289060228377829767.Spec : Prop :=
  ∀ n, P15289060228377829767.a n = A297901 (n + 1)

theorem P15289060228377829767.correct : P15289060228377829767.Spec := by
  intro n
  simp only [A297901, Nat.add_sub_cancel]

end A297901

/-! ## A297901.P11174166789446392483

`ogf((2+2x-7x^2-18x^3-12x^4+24x^5)/(1-x-3x^2-8x^3+4x^4+16x^5))`
-/

namespace A297901.P11174166789446392483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, -7, -18, -12, 24] [1, -1, -3, -8, 4, 16] n

end

end A297901.P11174166789446392483

namespace A297901

/-- `ogf((2+2x-7x^2-18x^3-12x^4+24x^5)/(1-x-3x^2-8x^3+4x^4+16x^5))` -/
def P11174166789446392483.Spec : Prop :=
  ∀ n, P11174166789446392483.a n = A297901 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11174166789446392483.correct : P11174166789446392483.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A297901, Nat.add_sub_cancel, A297901.P11174166789446392483.a, A297901.P15289060228377829767.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A297901

/-! ## A297901.P10240061704869373499

`A297907(∑[n+1]+2)`
-/

namespace A297901.P10240061704869373499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297907 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297901.P10240061704869373499

namespace A297901

/-- `A297907(∑[n+1]+2)` -/
def P10240061704869373499.Spec : Prop :=
  ∀ n, P10240061704869373499.a n = A297901 (n + 1)

end A297901

/-! ## A297901.P4665185245889654671

`A298320(∑[n+1]+2)`
-/

namespace A297901.P4665185245889654671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298320 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297901.P4665185245889654671

namespace A297901

/-- `A298320(∑[n+1]+2)` -/
def P4665185245889654671.Spec : Prop :=
  ∀ n, P4665185245889654671.a n = A297901 (n + 1)

end A297901

/-! ## A297901.P15771977718622383162

`A298501(∑[n+1]+2)`
-/

namespace A297901.P15771977718622383162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298501 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297901.P15771977718622383162

namespace A297901

/-- `A298501(∑[n+1]+2)` -/
def P15771977718622383162.Spec : Prop :=
  ∀ n, P15771977718622383162.a n = A297901 (n + 1)

end A297901

/-!
# A297902: Number of nX3 0..1 arrays with every element equal to 0, 1, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297902, there is no canonical definition to state claims against.
-/

/-! ## A297902.P10309143077927565071

`A297907(∑[n+2]+4)`
-/

namespace A297902.P10309143077927565071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297907 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297902.P10309143077927565071

/-!
# A297903: Number of nX4 0..1 arrays with every element equal to 0, 1, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297903, there is no canonical definition to state claims against.
-/

/-! ## A297903.P12985983461059422004

`A298497(n+1)-val(A297937(n+1), 2)`
-/

namespace A297903.P12985983461059422004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298497 (n + 1) - (SequenceMachineLib.valuation (A297937 (n + 1)).toNat 2 : ℤ)

end

end A297903.P12985983461059422004

/-! ## A297903.P8356517231388882343

`A298497(n+1)-A000040(n+2)²%gcd(3, n)`
-/

namespace A297903.P8356517231388882343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298497 (n + 1) - Int.tmod (A000040 (n + 2) ^ 2) (Nat.gcd 3 n : ℤ)

end

end A297903.P8356517231388882343

/-! ## A297903.P2037965995498497965

`A298497(n+1)-A079978(A028310(n))`
-/

namespace A297903.P2037965995498497965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298497 (n + 1) - A079978 (A028310 n).toNat

end

end A297903.P2037965995498497965

/-! ## A297903.P9904775250390825048

`A298497(n+1)-A057427(n*A079978(n))`
-/

namespace A297903.P9904775250390825048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298497 (n + 1) - A057427 ((n : ℤ) * A079978 n).toNat

end

end A297903.P9904775250390825048

/-! ## A297903.P7696688642302590814

`A297907(∑[n+3]+7)`
-/

namespace A297903.P7696688642302590814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297907 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A297903.P7696688642302590814

/-!
# A297904: Number of nX5 0..1 arrays with every element equal to 0, 1, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297904, there is no canonical definition to state claims against.
-/

/-! ## A297904.P6210712278101322294

`A297907(A374005(n+1))`
-/

namespace A297904.P6210712278101322294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297907 (A374005 (n + 1)).toNat

end

end A297904.P6210712278101322294

/-!
# A297905: Number of nX6 0..1 arrays with every element equal to 0, 1, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297905, there is no canonical definition to state claims against.
-/

/-! ## A297905.P6248422724825116738

`A297907(∑[n+5]+16)`
-/

namespace A297905.P6248422724825116738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297907 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A297905.P6248422724825116738

/-!
# A297906: Number of n X 7 0..1 arrays with every element equal to 0, 1, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297906, there is no canonical definition to state claims against.
-/

/-! ## A297906.P2494389783118958783

`A297907(A374008(n+1))`
-/

namespace A297906.P2494389783118958783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297907 (A374008 (n + 1)).toNat

end

end A297906.P2494389783118958783

/-!
# A297907: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 1, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297907, there is no canonical definition to state claims against.
-/

/-! ## A297907.P15589988145667222452

`A298501(n+1)-A125005(A051597(n))`
-/

namespace A297907.P15589988145667222452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298501 (n + 1) - A125005 (A051597 n).toNat

end

end A297907.P15589988145667222452

/-! ## A297907.P15304949314596106120

`A298501(n+1)-A025465(A111636(n))`
-/

namespace A297907.P15304949314596106120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298501 (n + 1) - A025465 (A111636 n).toNat

end

end A297907.P15304949314596106120

/-! ## A297907.P7169288465023483715

`A298501(n+1)-A126010(A000040(n+1))`
-/

namespace A297907.P7169288465023483715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298501 (n + 1) - A126010 (A000040 (n + 1)).toNat

end

end A297907.P7169288465023483715

/-! ## A297907.P10370753590514725840

`A298501(n+1)-A025456(A279871(n+1))`
-/

namespace A297907.P10370753590514725840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298501 (n + 1) - A025456 (A279871 (n + 1)).toNat

end

end A297907.P10370753590514725840

/-! ## A297907.P6943175914747872776

`A298501(n+1)-A051731(A255622(n+1))`
-/

namespace A297907.P6943175914747872776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298501 (n + 1) - A051731 (A255622 (n + 1)).toNat

end

end A297907.P6943175914747872776

/-!
# A297908: Number of n X n 0..1 arrays with every element equal to 0, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297908, there is no canonical definition to state claims against.
-/

/-! ## A297908.P6316418965206484017

`A297915(∑[4*n]+1)`
-/

namespace A297908.P6316418965206484017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297915 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297908.P6316418965206484017

/-! ## A297908.P17054957179849460203

`record[A003982(n)*A297915(n+1)]`
-/

namespace A297908.P17054957179849460203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A297915 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297908.P17054957179849460203

/-! ## A297908.P15706819547263441488

`record[A214505(n)*A297915(n+1)]`
-/

namespace A297908.P15706819547263441488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A297915 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297908.P15706819547263441488

/-!
# A297909: Number of n X 2 0..1 arrays with every element equal to 0, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297909, the canonical program `A297909.P16315985188429028653` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297909 has offset 1).

The definition of A297909 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297909.P17261065645711841319

`ogf((1+5x+7x^2+4x^3)/(1-5x^2-8x^3-4x^4))`
-/

namespace A297909.P17261065645711841319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 7, 4] [1, 0, -5, -8, -4] n

end

end A297909.P17261065645711841319

namespace A297909

/-- `ogf((1+5x+7x^2+4x^3)/(1-5x^2-8x^3-4x^4))` -/
def P17261065645711841319.Spec : Prop :=
  ∀ n, P17261065645711841319.a n = A297909 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17261065645711841319.correct : P17261065645711841319.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A297909, Nat.add_sub_cancel, A297909.P17261065645711841319.a, A297909.P16315985188429028653.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A297909

/-! ## A297909.P16315985188429028653

`5*a(n-2)+8*a(n-3)+4*a(n-4)` with `a(0)=1, a(1)=5, a(2)=12, a(3)=37`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297909

/-- `5*a(n-2)+8*a(n-3)+4*a(n-4)` -/
def P16315985188429028653.Spec : Prop :=
  ∀ n, (P16315985188429028653.a n : ℤ) = A297909 (n + 1)

theorem P16315985188429028653.correct : P16315985188429028653.Spec := by
  intro n
  simp only [A297909, Nat.add_sub_cancel]

end A297909

/-! ## A297909.P17829391630461567013

`A304013(n+1)-and(-2, 2^n)`
-/

namespace A297909.P17829391630461567013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304013 (n + 1) - Int.land (-2) (2 ^ n : ℤ)

end

end A297909.P17829391630461567013

namespace A297909

/-- `A304013(n+1)-and(-2, 2^n)` -/
def P17829391630461567013.Spec : Prop :=
  ∀ n, P17829391630461567013.a n = A297909 (n + 1)

end A297909

/-! ## A297909.P13975431760764010101

`A304013(n+1)-A155559(n)`
-/

namespace A297909.P13975431760764010101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304013 (n + 1) - A155559 n

end

end A297909.P13975431760764010101

namespace A297909

/-- `A304013(n+1)-A155559(n)` -/
def P13975431760764010101.Spec : Prop :=
  ∀ n, P13975431760764010101.a n = A297909 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13975431760764010101.correct : P13975431760764010101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297909] [A297909.P13975431760764010101.a, A297909.P16315985188429028653.a] [A155559, A155559.P218960338783892964.a, A304013, A304013.P15092692963712782794.a, A131577, A131577.P3998309598604981540.a]

end A297909

/-! ## A297909.P9014445886485169564

`A304013(n+1)+1-A083318(n)`
-/

namespace A297909.P9014445886485169564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304013 (n + 1) + 1 - A083318 n

end

end A297909.P9014445886485169564

namespace A297909

/-- `A304013(n+1)+1-A083318(n)` -/
def P9014445886485169564.Spec : Prop :=
  ∀ n, P9014445886485169564.a n = A297909 (n + 1)

end A297909

/-! ## A297909.P11438313021009156523

`A304013(n+1)-A131572(2*n)`
-/

namespace A297909.P11438313021009156523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304013 (n + 1) - A131572 (2 * n)

end

end A297909.P11438313021009156523

namespace A297909

/-- `A304013(n+1)-A131572(2*n)` -/
def P11438313021009156523.Spec : Prop :=
  ∀ n, P11438313021009156523.a n = A297909 (n + 1)

end A297909

/-! ## A297909.P12654930452595257681

`A304013(n+1)-A077957(A004277(n))`
-/

namespace A297909.P12654930452595257681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304013 (n + 1) - A077957 (A004277 n).toNat

end

end A297909.P12654930452595257681

namespace A297909

/-- `A304013(n+1)-A077957(A004277(n))` -/
def P12654930452595257681.Spec : Prop :=
  ∀ n, P12654930452595257681.a n = A297909 (n + 1)

end A297909

/-! ## A297909.P4860856449360564279

`A304013(n+1)-A000079(n)%A304013(n+1)`
-/

namespace A297909.P4860856449360564279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304013 (n + 1) - Int.tmod (A000079 n) (A304013 (n + 1))

end

end A297909.P4860856449360564279

namespace A297909

/-- `A304013(n+1)-A000079(n)%A304013(n+1)` -/
def P4860856449360564279.Spec : Prop :=
  ∀ n, P4860856449360564279.a n = A297909 (n + 1)

end A297909

/-!
# A297910: Number of nX3 0..1 arrays with every element equal to 0, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297910, there is no canonical definition to state claims against.
-/

/-! ## A297910.P72004942965029943

`A297915(∑[n+2]+4)`
-/

namespace A297910.P72004942965029943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297915 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297910.P72004942965029943

/-!
# A297911: Number of nX4 0..1 arrays with every element equal to 0, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297911, there is no canonical definition to state claims against.
-/

/-! ## A297911.P15354023709130411877

`A297915(A374004(n+1))`
-/

namespace A297911.P15354023709130411877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297915 (A374004 (n + 1)).toNat

end

end A297911.P15354023709130411877

/-! ## A297911.P11832721627912631179

`A297915(A141214(n+1))`
-/

namespace A297911.P11832721627912631179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297915 (A141214 (n + 1)).toNat

end

end A297911.P11832721627912631179

/-!
# A297912: Number of n X 5 0..1 arrays with every element equal to 0, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297912, there is no canonical definition to state claims against.
-/

/-! ## A297912.P7119559276065118665

`A297915(A374005(n+1))`
-/

namespace A297912.P7119559276065118665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297915 (A374005 (n + 1)).toNat

end

end A297912.P7119559276065118665

/-!
# A297913: Number of nX6 0..1 arrays with every element equal to 0, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297913, there is no canonical definition to state claims against.
-/

/-! ## A297913.P1947720323983955321

`A297915(A374007(n+1))`
-/

namespace A297913.P1947720323983955321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297915 (A374007 (n + 1)).toNat

end

end A297913.P1947720323983955321

/-!
# A297914: Number of nX7 0..1 arrays with every element equal to 0, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297914, there is no canonical definition to state claims against.
-/

/-! ## A297914.P17358984174862220242

`A297915(A374008(n+1))`
-/

namespace A297914.P17358984174862220242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297915 (A374008 (n + 1)).toNat

end

end A297914.P17358984174862220242

/-!
# A297915: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297915, there is no canonical definition to state claims against.
-/

/-! ## A297915.P9829061431173017070

`A298508(n+1)-A055641(A059328(n))`
-/

namespace A297915.P9829061431173017070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298508 (n + 1) - A055641 (A059328 n).toNat

end

end A297915.P9829061431173017070

/-! ## A297915.P14988924045720597991

`A298508(n+1)-A011668(A173917(n))`
-/

namespace A297915.P14988924045720597991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298508 (n + 1) - A011668 (A173917 n).toNat

end

end A297915.P14988924045720597991

/-! ## A297915.P2052801677404180507

`xor(A185037(A008288(n)), A298508(n+1))`
-/

namespace A297915.P2052801677404180507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185037 (A008288 n).toNat) (A298508 (n + 1))

end

end A297915.P2052801677404180507

/-! ## A297915.P653406828503468699

`xor(A137579(A117401(n)), A298508(n+1))`
-/

namespace A297915.P653406828503468699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A137579 (A117401 n).toNat) (A298508 (n + 1))

end

end A297915.P653406828503468699

/-! ## A297915.P402817450747377840

`A298508(n+1)-A037800(A300182(n+1))`
-/

namespace A297915.P402817450747377840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298508 (n + 1) - A037800 (A300182 (n + 1)).toNat

end

end A297915.P402817450747377840

/-!
# A297916: Number of n X n 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297916, there is no canonical definition to state claims against.
-/

/-! ## A297916.P16722341617889203144

`A297923(∑[4*n]+1)`
-/

namespace A297916.P16722341617889203144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297916.P16722341617889203144

/-!
# A297917: Number of n X 2 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297917, the canonical program `A297917.P6194486874920180373` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297917 has offset 1).

The definition of A297917 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 178 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297917.P7598832040863031149

`ogf((1+x+4x^2+2x^3-4x^4)/(1-3x-x^2-4x^3-4x^4))`
-/

namespace A297917.P7598832040863031149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 4, 2, -4] [1, -3, -1, -4, -4] n

end

end A297917.P7598832040863031149

namespace A297917

/-- `ogf((1+x+4x^2+2x^3-4x^4)/(1-3x-x^2-4x^3-4x^4))` -/
def P7598832040863031149.Spec : Prop :=
  ∀ n, P7598832040863031149.a n = A297917 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7598832040863031149.correct : P7598832040863031149.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A297917, Nat.add_sub_cancel, A297917.P7598832040863031149.a, A297917.P6194486874920180373.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A297917

/-! ## A297917.P6194486874920180373

`3*a(n-1)+a(n-2)+4*a(n-3)+4*a(n-4)` with `a(0)=1, a(1)=4, a(2)=17, a(3)=61, a(4)=216`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297917

/-- `3*a(n-1)+a(n-2)+4*a(n-3)+4*a(n-4)` -/
def P6194486874920180373.Spec : Prop :=
  ∀ n, (P6194486874920180373.a n : ℤ) = A297917 (n + 1)

theorem P6194486874920180373.correct : P6194486874920180373.Spec := by
  intro n
  simp only [A297917, Nat.add_sub_cancel]

end A297917

/-! ## A297917.P7743427818821208818

`A297923(∑[n+1]+2)`
-/

namespace A297917.P7743427818821208818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297917.P7743427818821208818

namespace A297917

/-- `A297923(∑[n+1]+2)` -/
def P7743427818821208818.Spec : Prop :=
  ∀ n, P7743427818821208818.a n = A297917 (n + 1)

end A297917

/-! ## A297917.P18347485168457962603

`A298337(∑[n+1]+2)`
-/

namespace A297917.P18347485168457962603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298337 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297917.P18347485168457962603

namespace A297917

/-- `A298337(∑[n+1]+2)` -/
def P18347485168457962603.Spec : Prop :=
  ∀ n, P18347485168457962603.a n = A297917 (n + 1)

end A297917

/-! ## A297917.P14842848686136721451

`A298547(∑[n+1]+2)`
-/

namespace A297917.P14842848686136721451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298547 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297917.P14842848686136721451

namespace A297917

/-- `A298547(∑[n+1]+2)` -/
def P14842848686136721451.Spec : Prop :=
  ∀ n, P14842848686136721451.a n = A297917 (n + 1)

end A297917

/-!
# A297918: Number of nX3 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297918, there is no canonical definition to state claims against.
-/

/-! ## A297918.P11411913371836357814

`A297923(∑[n+2]+4)`
-/

namespace A297918.P11411913371836357814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297918.P11411913371836357814

/-! ## A297918.P10410542004127675721

`record[gcd(A247288(n), A297923(n+1))]`
-/

namespace A297918.P10410542004127675721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A247288 n) (A297923 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297918.P10410542004127675721

/-!
# A297919: Number of nX4 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297919, there is no canonical definition to state claims against.
-/

/-! ## A297919.P12028239624245324901

`A297923(A374004(n+1))`
-/

namespace A297919.P12028239624245324901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (A374004 (n + 1)).toNat

end

end A297919.P12028239624245324901

/-! ## A297919.P4064761705220193411

`A297923(A141214(n+1))`
-/

namespace A297919.P4064761705220193411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (A141214 (n + 1)).toNat

end

end A297919.P4064761705220193411

/-!
# A297920: Number of nX5 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297920, there is no canonical definition to state claims against.
-/

/-! ## A297920.P12937974794558366838

`A297923(A374005(n+1))`
-/

namespace A297920.P12937974794558366838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (A374005 (n + 1)).toNat

end

end A297920.P12937974794558366838

/-! ## A297920.P11780578081908234339

`A297923(Δ[A264443(n)])`
-/

namespace A297920.P11780578081908234339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (f1 (n + 1) - f1 n).toNat

end

end A297920.P11780578081908234339

/-!
# A297921: Number of nX6 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297921, there is no canonical definition to state claims against.
-/

/-! ## A297921.P14837854050011945132

`A297923(A374007(n+1))`
-/

namespace A297921.P14837854050011945132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (A374007 (n + 1)).toNat

end

end A297921.P14837854050011945132

/-!
# A297922: Number of nX7 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297922, there is no canonical definition to state claims against.
-/

/-! ## A297922.P15389624213944602927

`A297923(A374008(n+1))`
-/

namespace A297922.P15389624213944602927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297923 (A374008 (n + 1)).toNat

end

end A297922.P15389624213944602927

/-!
# A297923: T(n,k)=Number of nXk 0..1 arrays with every element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.

The programs for A297923, there is no canonical definition to state claims against.
-/

/-! ## A297923.P13748111615730931067

`A106612(A298547(n+1))`
-/

namespace A297923.P13748111615730931067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106612 (A298547 (n + 1)).toNat

end

end A297923.P13748111615730931067

/-! ## A297923.P197654503135810630

`A298547(A281873(n+1))`
-/

namespace A297923.P197654503135810630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298547 (A281873 (n + 1)).toNat

end

end A297923.P197654503135810630

/-! ## A297923.P16376445543597066678

`A023443(A298547(n+1)+1)`
-/

namespace A297923.P16376445543597066678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A298547 (n + 1) + 1).toNat

end

end A297923.P16376445543597066678

/-! ## A297923.P17047045898753961113

`A289207(A298547(n+1)+2)`
-/

namespace A297923.P17047045898753961113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A298547 (n + 1) + 2).toNat

end

end A297923.P17047045898753961113

/-!
# A297924: Number of set partitions of [2n] in which the size of the last block is n.

The programs for A297924, there is no canonical definition to state claims against.
-/

/-! ## A297924.P10001064686941645714

`A121207(C(2*n+1, 2)+n)`
-/

namespace A297924.P10001064686941645714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121207 (Nat.choose (2 * n + 1) 2 + n)

end

end A297924.P10001064686941645714

/-! ## A297924.P18369894060000863557

`A121207(∑[4*n])`
-/

namespace A297924.P18369894060000863557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121207 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A297924.P18369894060000863557

/-! ## A297924.P56985981386398777

`A186020(∑[4*n])`
-/

namespace A297924.P56985981386398777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A297924.P56985981386398777

/-! ## A297924.P6357601728061920593

`A124496(A004277(n²))`
-/

namespace A297924.P6357601728061920593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124496 (A004277 (n ^ 2)).toNat

end

end A297924.P6357601728061920593

/-!
# A297925: Even numbers k such that k - 5 is prime but k - 3 is not prime.

The programs for A297925, the canonical program `A297925.P18079423066294423131` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297925 has offset 1).

The definition of A297925 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A049591, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A297925.P18079423066294423131

`A049591(n+1)+5`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A297925

/-- `A049591(n+1)+5` -/
def P18079423066294423131.Spec : Prop :=
  ∀ n, P18079423066294423131.a n = A297925 (n + 1)

theorem P18079423066294423131.correct : P18079423066294423131.Spec := by
  intro n
  simp only [A297925, Nat.add_sub_cancel]

end A297925

/-! ## A297925.P14983439306402576675

`A107986(n+2)+3`
-/

namespace A297925.P14983439306402576675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107986 (n + 2) + 3

end

end A297925.P14983439306402576675

namespace A297925

/-- `A107986(n+2)+3` -/
def P14983439306402576675.Spec : Prop :=
  ∀ n, P14983439306402576675.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P3848949858348348459

`A107987(1+n)+3`
-/

namespace A297925.P3848949858348348459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107987 (1 + n) + 3

end

end A297925.P3848949858348348459

namespace A297925

/-- `A107987(1+n)+3` -/
def P3848949858348348459.Spec : Prop :=
  ∀ n, P3848949858348348459.a n = A297925 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3848949858348348459.correct : P3848949858348348459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297925] [A297925.P3848949858348348459.a, A297925.P18079423066294423131.a] [A049591, A049591.P2776477659953961474.f1, A049591.P2776477659953961474.f2, A049591.P2776477659953961474.a, A107987, A107987.P5415694799470960516.a, A001223, A001223.P5034056745985311719.a, A065091, A065091.P6971844946592549357.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A297925

/-! ## A297925.P12982207565153131561

`A136798(1+n)+4`
-/

namespace A297925.P12982207565153131561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136798 (1 + n) + 4

end

end A297925.P12982207565153131561

namespace A297925

/-- `A136798(1+n)+4` -/
def P12982207565153131561.Spec : Prop :=
  ∀ n, P12982207565153131561.a n = A297925 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12982207565153131561.correct : P12982207565153131561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297925] [A297925.P12982207565153131561.a, A297925.P18079423066294423131.a] [A049591, A049591.P2776477659953961474.f1, A049591.P2776477659953961474.f2, A049591.P2776477659953961474.a, A136798, A136798.P11682257404800107167.a, A001223, A001223.P5034056745985311719.a, A065091, A065091.P6971844946592549357.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A297925

/-! ## A297925.P15219429505689687992

`∑{p}[A297150(n+1), #]`
-/

namespace A297925.P15219429505689687992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297150 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A297925.P15219429505689687992

namespace A297925

/-- `∑{p}[A297150(n+1), #]` -/
def P15219429505689687992.Spec : Prop :=
  ∀ n, (P15219429505689687992.a n : ℤ) = A297925 (n + 1)

end A297925

/-! ## A297925.P3168096179056608707

`2*(A104280(n+1)+2)`
-/

namespace A297925.P3168096179056608707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A104280 (n + 1) + 2)

end

end A297925.P3168096179056608707

namespace A297925

/-- `2*(A104280(n+1)+2)` -/
def P3168096179056608707.Spec : Prop :=
  ∀ n, P3168096179056608707.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P10269198499469186758

`A067774(n+2)+5`
-/

namespace A297925.P10269198499469186758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067774 (n + 2) + 5

end

end A297925.P10269198499469186758

namespace A297925

/-- `A067774(n+2)+5` -/
def P10269198499469186758.Spec : Prop :=
  ∀ n, P10269198499469186758.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P10046072935119654929

`A141515(n+2)+6`
-/

namespace A297925.P10046072935119654929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141515 (n + 2) + 6

end

end A297925.P10046072935119654929

namespace A297925

/-- `A141515(n+2)+6` -/
def P10046072935119654929.Spec : Prop :=
  ∀ n, P10046072935119654929.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P1761879491033846459

`A175222(A049579(n+1))`
-/

namespace A297925.P1761879491033846459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175222 (A049579 (n + 1)).toNat

end

end A297925.P1761879491033846459

namespace A297925

/-- `A175222(A049579(n+1))` -/
def P1761879491033846459.Spec : Prop :=
  ∀ n, P1761879491033846459.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P9220075390482350116

`2*(A174047(2*(n+1))+2)`
-/

namespace A297925.P9220075390482350116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A174047 (2 * (n + 1)) + 2)

end

end A297925.P9220075390482350116

namespace A297925

/-- `2*(A174047(2*(n+1))+2)` -/
def P9220075390482350116.Spec : Prop :=
  ∀ n, P9220075390482350116.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P2473793608034742485

`A100317(2*(n+2))+4`
-/

namespace A297925.P2473793608034742485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100317 (2 * (n + 2)) + 4

end

end A297925.P2473793608034742485

namespace A297925

/-- `A100317(2*(n+2))+4` -/
def P2473793608034742485.Spec : Prop :=
  ∀ n, P2473793608034742485.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P4558512701761085574

`2*(eq[5, A020481(n+2)]+2)`
-/

namespace A297925.P4558512701761085574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020481 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2)

end

end A297925.P4558512701761085574

namespace A297925

/-- `2*(eq[5, A020481(n+2)]+2)` -/
def P4558512701761085574.Spec : Prop :=
  ∀ n, (P4558512701761085574.a n : ℤ) = A297925 (n + 1)

end A297925

/-! ## A297925.P5489895226123150775

`p?[A018252(n+3)-2]+5`
-/

namespace A297925.P5489895226123150775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 3) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 5

end

end A297925.P5489895226123150775

namespace A297925

/-- `p?[A018252(n+3)-2]+5` -/
def P5489895226123150775.Spec : Prop :=
  ∀ n, P5489895226123150775.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P4425738582675568066

`2*(eq[4, A049716(n+1)]+2)`
-/

namespace A297925.P4425738582675568066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049716 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2)

end

end A297925.P4425738582675568066

namespace A297925

/-- `2*(eq[4, A049716(n+1)]+2)` -/
def P4425738582675568066.Spec : Prop :=
  ∀ n, (P4425738582675568066.a n : ℤ) = A297925 (n + 1)

end A297925

/-! ## A297925.P2549892209096030234

`A001414(A297150(n+1))`
-/

namespace A297925.P2549892209096030234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A297150 (n + 1)).toNat

end

end A297925.P2549892209096030234

namespace A297925

/-- `A001414(A297150(n+1))` -/
def P2549892209096030234.Spec : Prop :=
  ∀ n, P2549892209096030234.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P7826723563217122655

`A005408(eq[2, A276417(n)])+1`
-/

namespace A297925.P7826723563217122655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276417 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1

end

end A297925.P7826723563217122655

namespace A297925

/-- `A005408(eq[2, A276417(n)])+1` -/
def P7826723563217122655.Spec : Prop :=
  ∀ n, P7826723563217122655.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P11506663042306876592

`A008472(A297150(2*n+1-n))`
-/

namespace A297925.P11506663042306876592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A297150 (2 * n + 1 - n)).toNat

end

end A297925.P11506663042306876592

namespace A297925

/-- `A008472(A297150(2*n+1-n))` -/
def P11506663042306876592.Spec : Prop :=
  ∀ n, P11506663042306876592.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P3276316297191261347

`A119257(A136799(n+1)-2)+2`
-/

namespace A297925.P3276316297191261347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119257 (A136799 (n + 1) - 2).toNat + 2

end

end A297925.P3276316297191261347

namespace A297925

/-- `A119257(A136799(n+1)-2)+2` -/
def P3276316297191261347.Spec : Prop :=
  ∀ n, P3276316297191261347.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P16527142156354965362

`A005843(A174047(2*(n+1))+2)`
-/

namespace A297925.P16527142156354965362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A174047 (2 * (n + 1)) + 2).toNat

end

end A297925.P16527142156354965362

namespace A297925

/-- `A005843(A174047(2*(n+1))+2)` -/
def P16527142156354965362.Spec : Prop :=
  ∀ n, P16527142156354965362.a n = A297925 (n + 1)

end A297925

/-! ## A297925.P3760956045757556443

`record[-A118877(n+1)]`
-/

namespace A297925.P3760956045757556443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A118877 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297925.P3760956045757556443

namespace A297925

/-- `record[-A118877(n+1)]` -/
def P3760956045757556443.Spec : Prop :=
  ∀ n, P3760956045757556443.a n = A297925 (n + 1)

end A297925

/-!
# A297926: Number of set partitions of [2n] in which the size of the first block is n.

The programs for A297926, the canonical program `A297926.P17632905109933647726` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297926 has offset 0).

The definition of A297926 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056860, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A297926.P17632905109933647726

`A056860(C(2*n, 2)+n+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A297926

/-- `A056860(C(2*n, 2)+n+1)` -/
def P17632905109933647726.Spec : Prop :=
  ∀ n, P17632905109933647726.a n = A297926 n

theorem P17632905109933647726.correct : P17632905109933647726.Spec := by
  intro n
  simp only [A297926]

end A297926

/-! ## A297926.P12113076924889839425

`ceil(A124102(n)/2)`
-/

namespace A297926.P12113076924889839425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A124102 n : ℚ) / 2⌉

end

end A297926.P12113076924889839425

namespace A297926

/-- `ceil(A124102(n)/2)` -/
def P12113076924889839425.Spec : Prop :=
  ∀ n, P12113076924889839425.a n = A297926 n

end A297926

/-! ## A297926.P16011696650222449627

`A124102(floor(acot(n)+n))/2`
-/

namespace A297926.P16011696650222449627
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124102 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat : ℚ) / 2

end

end A297926.P16011696650222449627

namespace A297926

/-- `A124102(floor(acot(n)+n))/2` -/
def P16011696650222449627.Spec : Prop :=
  ∀ n, P16011696650222449627.a n = (A297926 n : ℚ)

end A297926

/-! ## A297926.P10036203102485025676

`A124102(xor(n, floor(acot(n))))/2`
-/

namespace A297926.P10036203102485025676
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124102 (Int.xor (n : ℤ) ⌊SequenceMachineLib.acot (n : ℝ)⌋).toNat : ℚ) / 2

end

end A297926.P10036203102485025676

namespace A297926

/-- `A124102(xor(n, floor(acot(n))))/2` -/
def P10036203102485025676.Spec : Prop :=
  ∀ n, P10036203102485025676.a n = (A297926 n : ℚ)

end A297926

/-! ## A297926.P17573999562216104308

`ceil(C(2*n, n)*A000110(n)/2)`
-/

namespace A297926.P17573999562216104308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose (2 * n) n : ℤ) * A000110 n : ℚ) / 2⌉

end

end A297926.P17573999562216104308

namespace A297926

/-- `ceil(C(2*n, n)*A000110(n)/2)` -/
def P17573999562216104308.Spec : Prop :=
  ∀ n, P17573999562216104308.a n = A297926 n

end A297926

/-! ## A297926.P7665342418730646226

`A000110(n)*A088218(n)`
-/

namespace A297926.P7665342418730646226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n * A088218 n

end

end A297926.P7665342418730646226

namespace A297926

/-- `A000110(n)*A088218(n)` -/
def P7665342418730646226.Spec : Prop :=
  ∀ n, P7665342418730646226.a n = A297926 n

end A297926

/-! ## A297926.P13640954481479035814

`A110556(n)*A292935(n)`
-/

namespace A297926.P13640954481479035814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110556 n * A292935 n

end

end A297926.P13640954481479035814

namespace A297926

/-- `A110556(n)*A292935(n)` -/
def P13640954481479035814.Spec : Prop :=
  ∀ n, P13640954481479035814.a n = A297926 n

end A297926

/-! ## A297926.P18373486793598279720

`abs(A000110(n)*A110556(n))`
-/

namespace A297926.P18373486793598279720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000110 n * A110556 n|

end

end A297926.P18373486793598279720

namespace A297926

/-- `abs(A000110(n)*A110556(n))` -/
def P18373486793598279720.Spec : Prop :=
  ∀ n, P18373486793598279720.a n = A297926 n

end A297926

/-! ## A297926.P1926550301839647191

`Δ[A005001(n)]*A088218(n)`
-/

namespace A297926.P1926550301839647191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005001 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A088218 n

end

end A297926.P1926550301839647191

namespace A297926

/-- `Δ[A005001(n)]*A088218(n)` -/
def P1926550301839647191.Spec : Prop :=
  ∀ n, P1926550301839647191.a n = A297926 n

end A297926

/-! ## A297926.P17068585521499928856

`(A260878(n)-1)*A000110(n)`
-/

namespace A297926.P17068585521499928856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A260878 n - 1) * A000110 n

end

end A297926.P17068585521499928856

namespace A297926

/-- `(A260878(n)-1)*A000110(n)` -/
def P17068585521499928856.Spec : Prop :=
  ∀ n, P17068585521499928856.a n = A297926 n

end A297926

/-!
# A297928: a(n) = 2*4^n + 3*2^n - 1.

The programs for A297928, the canonical program `A297928.P1249601276775811243` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297928 has offset 0).

The definition of A297928 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*4^n+3*2^n-1` (program `A297928.P1249601276775811243`, by `A297928.P1249601276775811243.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A297928.P11582302565383106932

`ogf((4-15x+8x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A297928.P11582302565383106932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -15, 8] [1, -7, 14, -8] n

end

end A297928.P11582302565383106932

namespace A297928

/-- `ogf((4-15x+8x^2)/(1-7x+14x^2-8x^3))` -/
def P11582302565383106932.Spec : Prop :=
  ∀ n, P11582302565383106932.a n = A297928 n

/-- Found by the tactic `generating_function`. -/
theorem P11582302565383106932.correct : P11582302565383106932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A297928, Nat.add_sub_cancel, A297928.P11582302565383106932.a, A297928.P1249601276775811243.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A297928

/-! ## A297928.P1249601276775811243

`2*4^n+3*2^n-1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297928

/-- `2*4^n+3*2^n-1` -/
def P1249601276775811243.Spec : Prop :=
  ∀ n, P1249601276775811243.a n = A297928 n

theorem P1249601276775811243.correct : P1249601276775811243.Spec := by
  intro n
  simp only [A297928]

end A297928

/-! ## A297928.P1572878667937665044

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=4, a(1)=13, a(2)=43`
-/

namespace A297928.P1572878667937665044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 13, 43] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A297928.P1572878667937665044

namespace A297928

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P1572878667937665044.Spec : Prop :=
  ∀ n, P1572878667937665044.a n = A297928 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1572878667937665044.correct : P1572878667937665044.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A297928, Nat.add_sub_cancel, A297928.P1572878667937665044.a, A297928.P1249601276775811243.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A297928, Nat.add_sub_cancel, A297928.P1572878667937665044.a, A297928.P1249601276775811243.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A297928

/-! ## A297928.P1740648605994517953

`Δ[∑[A257273(n)]-n]`
-/

namespace A297928.P1740648605994517953
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257273 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A297928.P1740648605994517953

namespace A297928

/-- `Δ[∑[A257273(n)]-n]` -/
def P1740648605994517953.Spec : Prop :=
  ∀ n, P1740648605994517953.a n = A297928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1740648605994517953.correct : P1740648605994517953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P1740648605994517953.f2, A297928.P1740648605994517953.f1, A297928.P1740648605994517953.a, A297928.P1249601276775811243.a] [A257273, A257273.P18251651217494615650.a]

end A297928

/-! ## A297928.P10681326258814451592

`abs(2-A028401(n+3))`
-/

namespace A297928.P10681326258814451592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A028401 (n + 3)|

end

end A297928.P10681326258814451592

namespace A297928

/-- `abs(2-A028401(n+3))` -/
def P10681326258814451592.Spec : Prop :=
  ∀ n, P10681326258814451592.a n = A297928 n

end A297928

/-! ## A297928.P4033933810059328138

`Δ[A346295(n)-2*n]`
-/

namespace A297928.P4033933810059328138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346295 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A297928.P4033933810059328138

namespace A297928

/-- `Δ[A346295(n)-2*n]` -/
def P4033933810059328138.Spec : Prop :=
  ∀ n, P4033933810059328138.a n = A297928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4033933810059328138.correct : P4033933810059328138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P4033933810059328138.f1, A297928.P4033933810059328138.a, A297928.P1249601276775811243.a] [A346295, A346295.P13458203131879232567.a]

end A297928

/-! ## A297928.P12393932819526218156

`A183977(2*(n+1))/2`
-/

namespace A297928.P12393932819526218156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183977 (2 * (n + 1)) : ℚ) / 2

end

end A297928.P12393932819526218156

namespace A297928

/-- `A183977(2*(n+1))/2` -/
def P12393932819526218156.Spec : Prop :=
  ∀ n, P12393932819526218156.a n = (A297928 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12393932819526218156.correct : P12393932819526218156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P12393932819526218156.a, A297928.P1249601276775811243.a] [A183977, A183977.P8491069499870203952.a]

end A297928

/-! ## A297928.P6370461152588641783

`Δ[∑[3*A076024(n)]+n]`
-/

namespace A297928.P6370461152588641783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A076024 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A297928.P6370461152588641783

namespace A297928

/-- `Δ[∑[3*A076024(n)]+n]` -/
def P6370461152588641783.Spec : Prop :=
  ∀ n, P6370461152588641783.a n = A297928 n

end A297928

/-! ## A297928.P4876070777545794766

`xor(∑[floor(2^(n-1))], A028403(n+1))`
-/

namespace A297928.P4876070777545794766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) (A028403 (n + 1))

end

end A297928.P4876070777545794766

namespace A297928

/-- `xor(∑[floor(2^(n-1))], A028403(n+1))` -/
def P4876070777545794766.Spec : Prop :=
  ∀ n, P4876070777545794766.a n = A297928 n

end A297928

/-! ## A297928.P931725864813230499

`∑[A000051(n)*A042950(n)]`
-/

namespace A297928.P931725864813230499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A042950 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A297928.P931725864813230499

namespace A297928

/-- `∑[A000051(n)*A042950(n)]` -/
def P931725864813230499.Spec : Prop :=
  ∀ n, P931725864813230499.a n = A297928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P931725864813230499.correct : P931725864813230499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P931725864813230499.f1, A297928.P931725864813230499.a, A297928.P1249601276775811243.a] [A000051, A000051.P14067217022188782580.a, A042950, A042950.P4347672096873643109.a]

end A297928

/-! ## A297928.P3140390189567410232

`or(A000225(n), A028403(n+1))`
-/

namespace A297928.P3140390189567410232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000225 n) (A028403 (n + 1))

end

end A297928.P3140390189567410232

namespace A297928

/-- `or(A000225(n), A028403(n+1))` -/
def P3140390189567410232.Spec : Prop :=
  ∀ n, P3140390189567410232.a n = A297928 n

end A297928

/-! ## A297928.P239813287131943738

`Δ[A079583(n)+∑[A081294(n)]]`
-/

namespace A297928.P239813287131943738
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081294 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079583 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A297928.P239813287131943738

namespace A297928

/-- `Δ[A079583(n)+∑[A081294(n)]]` -/
def P239813287131943738.Spec : Prop :=
  ∀ n, P239813287131943738.a n = A297928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P239813287131943738.correct : P239813287131943738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P239813287131943738.f2, A297928.P239813287131943738.f1, A297928.P239813287131943738.a, A297928.P1249601276775811243.a] [A079583, A079583.P17690850374586656008.a, A081294, A081294.P14054507065107062197.a]

end A297928

/-! ## A297928.P1262840598866232328

`∑[A032125(n+1)+A000007(n)]`
-/

namespace A297928.P1262840598866232328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032125 (n + 1) + A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A297928.P1262840598866232328

namespace A297928

/-- `∑[A032125(n+1)+A000007(n)]` -/
def P1262840598866232328.Spec : Prop :=
  ∀ n, P1262840598866232328.a n = A297928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1262840598866232328.correct : P1262840598866232328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P1262840598866232328.f1, A297928.P1262840598866232328.a, A297928.P1249601276775811243.a] [A000007, A000007.P6599383543502402472.a, A032125, A032125.P17237799082748427411.a]

end A297928

/-! ## A297928.P2150350234621470465

`∑[A042950(2*n)+A042950(n)]`
-/

namespace A297928.P2150350234621470465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 (2 * n) + A042950 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A297928.P2150350234621470465

namespace A297928

/-- `∑[A042950(2*n)+A042950(n)]` -/
def P2150350234621470465.Spec : Prop :=
  ∀ n, P2150350234621470465.a n = A297928 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2150350234621470465.correct : P2150350234621470465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P2150350234621470465.f1, A297928.P2150350234621470465.a, A297928.P1249601276775811243.a] [A042950, A042950.P4347672096873643109.a]

end A297928

/-! ## A297928.P14852520426939150358

`(A126646(n)+A093069(n+1))/2`
-/

namespace A297928.P14852520426939150358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126646 n + A093069 (n + 1) : ℚ) / 2

end

end A297928.P14852520426939150358

namespace A297928

/-- `(A126646(n)+A093069(n+1))/2` -/
def P14852520426939150358.Spec : Prop :=
  ∀ n, P14852520426939150358.a n = (A297928 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14852520426939150358.correct : P14852520426939150358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P14852520426939150358.a, A297928.P1249601276775811243.a] [A093069, A093069.P8433086382736987600.a, A126646, A126646.P3746310572697910447.a]

end A297928

/-! ## A297928.P2856670230563432306

`abs(2-A000051(n+1)*A000051(n))`
-/

namespace A297928.P2856670230563432306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A000051 (n + 1) * A000051 n|

end

end A297928.P2856670230563432306

namespace A297928

/-- `abs(2-A000051(n+1)*A000051(n))` -/
def P2856670230563432306.Spec : Prop :=
  ∀ n, P2856670230563432306.a n = A297928 n

end A297928

/-! ## A297928.P6032176851582296492

`Δ[A128209(2*n+1)+A079583(n)]`
-/

namespace A297928.P6032176851582296492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128209 (2 * n + 1) + A079583 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A297928.P6032176851582296492

namespace A297928

/-- `Δ[A128209(2*n+1)+A079583(n)]` -/
def P6032176851582296492.Spec : Prop :=
  ∀ n, P6032176851582296492.a n = A297928 n

end A297928

/-! ## A297928.P11707596930718970598

`∑[A000051(n)*A036561(A000124(n))]`
-/

namespace A297928.P11707596930718970598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A036561 (A000124 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A297928.P11707596930718970598

namespace A297928

/-- `∑[A000051(n)*A036561(A000124(n))]` -/
def P11707596930718970598.Spec : Prop :=
  ∀ n, P11707596930718970598.a n = A297928 n

end A297928

/-! ## A297928.P13535850422377569144

`∑[A032125(n+1)+A000035(A008458(n))]`
-/

namespace A297928.P13535850422377569144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032125 (n + 1) + A000035 (A008458 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A297928.P13535850422377569144

namespace A297928

/-- `∑[A032125(n+1)+A000035(A008458(n))]` -/
def P13535850422377569144.Spec : Prop :=
  ∀ n, P13535850422377569144.a n = A297928 n

end A297928

/-! ## A297928.P13778840952190077910

`A375256(n+2)/3`
-/

namespace A297928.P13778840952190077910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A375256 (n + 2) : ℚ) / 3

end

end A297928.P13778840952190077910

namespace A297928

/-- `A375256(n+2)/3` -/
def P13778840952190077910.Spec : Prop :=
  ∀ n, P13778840952190077910.a n = (A297928 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13778840952190077910.correct : P13778840952190077910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297928] [A297928.P13778840952190077910.a, A297928.P1249601276775811243.a] [A375256, A375256.P1300235165337861687.a]

end A297928

/-!
# A297929: Lexicographically earliest sequence of distinct prime numbers such that for any n > 1, a(n) is at Hamming distance one from some previous term.

The programs for A297929, there is no canonical definition to state claims against.
-/

/-! ## A297929.P7011447280927387934

`p?[xor(2, A130352(A089856(n)))]`
-/

namespace A297929.P7011447280927387934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A130352 (A089856 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A297929.P7011447280927387934

/-! ## A297929.P12825573580243126425

`p?[A162344(xor(2, n))]`
-/

namespace A297929.P12825573580243126425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162344 (Nat.xor 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A297929.P12825573580243126425

/-! ## A297929.P13597887720047765525

`p?[A182113(A090964(n))]`
-/

namespace A297929.P13597887720047765525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182113 (A090964 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A297929.P13597887720047765525

/-! ## A297929.P852703282537733500

`p?[A182113(A133137(n+1))]`
-/

namespace A297929.P852703282537733500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182113 (A133137 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A297929.P852703282537733500

/-! ## A297929.P5216421291796108504

`A065769(A073653(n+1)%A081356(2*n+3))`
-/

namespace A297929.P5216421291796108504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065769 (Int.tmod (A073653 (n + 1)) (A081356 (2 * n + 3))).toNat

end

end A297929.P5216421291796108504

/-!
# A297932: Rectangular array, by antidiagonals: row n gives the numbers whose base-2 digits d(m), d(m-1),...,d(0) having n as maximal run-length of 0's.

The programs for A297932, there is no canonical definition to state claims against.
-/

/-! ## A297932.P9122565432968872555

`A388855(A061147(n+1))`
-/

namespace A297932.P9122565432968872555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388855 (A061147 (n + 1)).toNat

end

end A297932.P9122565432968872555

/-!
# A297934: Triangular array T(n, k), read by rows: least common prime factor of n and k, or 0 if n and k are coprime.

The programs for A297934, there is no canonical definition to state claims against.
-/

/-! ## A297934.P12509040062449622413

`val(A005286(A025620(n+1)), 7)`
-/

namespace A297934.P12509040062449622413
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A005286 (A025620 (n + 1)).toNat).toNat 7

end

end A297934.P12509040062449622413

/-! ## A297934.P7486332308781524596

`A141700(A241187(n+1))`
-/

namespace A297934.P7486332308781524596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141700 (A241187 (n + 1)).toNat

end

end A297934.P7486332308781524596

/-! ## A297934.P9485970156256784808

`A046660(A018252(Δ[A195088(n+1)]²))`
-/

namespace A297934.P9485970156256784808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A018252 ((f1 (n + 1) - f1 n) ^ 2).toNat).toNat

end

end A297934.P9485970156256784808

/-! ## A297934.P6304446599484279797

`and(A062830(A124458(n+1)), A265799(n+1))`
-/

namespace A297934.P6304446599484279797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A062830 (A124458 (n + 1)).toNat) (A265799 (n + 1))

end

end A297934.P6304446599484279797

/-!
# A297935: Least prime k such that n concatenations of n+1 consecutive primes in base 2, starting from k, generate another prime in base 10.

The programs for A297935, there is no canonical definition to state claims against.
-/

/-! ## A297935.P2458693118027441882

`∑{p}[A202305(A273953(n)), #]`
-/

namespace A297935.P2458693118027441882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202305 (A273953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A297935.P2458693118027441882

/-! ## A297935.P14406927299627915692

`A037126(A130321(n)+A052689(n))`
-/

namespace A297935.P14406927299627915692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037126 (A130321 n + A052689 n).toNat

end

end A297935.P14406927299627915692

/-!
# A297936: Number of n X n 0..1 arrays with every element equal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297936, there is no canonical definition to state claims against.
-/

/-! ## A297936.P10108242883330596703

`A297943(∑[4*n]+1)`
-/

namespace A297936.P10108242883330596703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297943 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297936.P10108242883330596703

/-!
# A297937: Number of nX2 0..1 arrays with every element equal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297937, the canonical program `A297937.P16781275991554241127` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297937 has offset 1).

The definition of A297937 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297937.P1008193994223780241

`a(n-1)+3*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=5, a(2)=7, a(3)=18, a(4)=31`
-/

namespace A297937.P1008193994223780241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 7, 18, 31] fun n a =>
  a (n - 1) + 3 * a (n - 2) - 4 * a (n - 4)

end

end A297937.P1008193994223780241

namespace A297937

/-- `a(n-1)+3*a(n-2)-4*a(n-4)` -/
def P1008193994223780241.Spec : Prop :=
  ∀ n, P1008193994223780241.a n = A297937 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1008193994223780241.correct : P1008193994223780241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297937] [A297937.P1008193994223780241.a, A297937.P16781275991554241127.f1, A297937.P16781275991554241127.a] [A057427, A057427.P17645173493419391152.a, A297870, A297870.P7382743245505233311.a]

end A297937

/-! ## A297937.P6790717106111308253

`∑[A297870(2+n)+char[1]]`
-/

namespace A297937.P6790717106111308253
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297870 (2 + n) + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A297937.P6790717106111308253

namespace A297937

/-- `∑[A297870(2+n)+char[1]]` -/
def P6790717106111308253.Spec : Prop :=
  ∀ n, P6790717106111308253.a n = A297937 (n + 1)

end A297937

/-! ## A297937.P16781275991554241127

`A057427(n)+∑[A297870(n+2)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A297937

/-- `A057427(n)+∑[A297870(n+2)]` -/
def P16781275991554241127.Spec : Prop :=
  ∀ n, P16781275991554241127.a n = A297937 (n + 1)

theorem P16781275991554241127.correct : P16781275991554241127.Spec := by
  intro n
  simp only [A297937, Nat.add_sub_cancel]

end A297937

/-! ## A297937.P9979330816005881818

`A019428(2*n)+∑[A297870(n+2)]`
-/

namespace A297937.P9979330816005881818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297870 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A297937.P9979330816005881818

namespace A297937

/-- `A019428(2*n)+∑[A297870(n+2)]` -/
def P9979330816005881818.Spec : Prop :=
  ∀ n, P9979330816005881818.a n = A297937 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9979330816005881818.correct : P9979330816005881818.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297937] [A297937.P9979330816005881818.f1, A297937.P9979330816005881818.a, A297937.P16781275991554241127.f1, A297937.P16781275991554241127.a] [A019428, A019428.P1633961522026332630.a, A057427, A057427.P17645173493419391152.a, A297870, A297870.P7382743245505233311.a]

end A297937

/-! ## A297937.P8306193307514576443

`∑[A297870(n+2)]+A061400(n+1)%2`
-/

namespace A297937.P8306193307514576443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297870 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Int.tmod (A061400 (n + 1)) 2

end

end A297937.P8306193307514576443

namespace A297937

/-- `∑[A297870(n+2)]+A061400(n+1)%2` -/
def P8306193307514576443.Spec : Prop :=
  ∀ n, P8306193307514576443.a n = A297937 (n + 1)

end A297937

/-! ## A297937.P18174167320540568891

`∑[A297870(n+2)]+A001222(A105560(n+1))`
-/

namespace A297937.P18174167320540568891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297870 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A001222 (A105560 (n + 1)).toNat

end

end A297937.P18174167320540568891

namespace A297937

/-- `∑[A297870(n+2)]+A001222(A105560(n+1))` -/
def P18174167320540568891.Spec : Prop :=
  ∀ n, P18174167320540568891.a n = A297937 (n + 1)

end A297937

/-!
# A297938: Number of nX3 0..1 arrays with every element equal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297938, there is no canonical definition to state claims against.
-/

/-! ## A297938.P5512340863826247645

`A297943(∑[2+n]+4)`
-/

namespace A297938.P5512340863826247645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297943 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297938.P5512340863826247645

/-!
# A297939: Number of nX4 0..1 arrays with every element equal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297939, there is no canonical definition to state claims against.
-/

/-! ## A297939.P13477840338403458117

`A297943(∑[n+3]+7)`
-/

namespace A297939.P13477840338403458117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297943 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A297939.P13477840338403458117

/-!
# A297940: Number of nX5 0..1 arrays with every element equal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297940, there is no canonical definition to state claims against.
-/

/-! ## A297940.P13706696421552392491

`A297943(A374005(n+1))`
-/

namespace A297940.P13706696421552392491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297943 (A374005 (n + 1)).toNat

end

end A297940.P13706696421552392491

/-!
# A297941: Number of nX6 0..1 arrays with every element equal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297941, there is no canonical definition to state claims against.
-/

/-! ## A297941.P12316916885242777384

`A297943(A374007(n+1))`
-/

namespace A297941.P12316916885242777384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297943 (A374007 (n + 1)).toNat

end

end A297941.P12316916885242777384

/-!
# A297942: Number of nX7 0..1 arrays with every element equal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297942, there is no canonical definition to state claims against.
-/

/-! ## A297942.P3877139796587932589

`A297943(C(n+7, 2)+7)`
-/

namespace A297942.P3877139796587932589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297943 (Nat.choose (n + 7) 2 + 7)

end

end A297942.P3877139796587932589

/-!
# A297943: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297943, there is no canonical definition to state claims against.
-/

/-! ## A297943.P18325768359030714647

`A298554(n+1)-A340988(A026758(n))`
-/

namespace A297943.P18325768359030714647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298554 (n + 1) - A340988 ((A026758 n).toNat + 91)

end

end A297943.P18325768359030714647

/-!
# A297944: Number of n X n 0..1 arrays with every element equal to 1, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297944, there is no canonical definition to state claims against.
-/

/-! ## A297944.P9357441683689731881

`A297951(∑[4*n]+1)`
-/

namespace A297944.P9357441683689731881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297944.P9357441683689731881

/-! ## A297944.P14931452796982453765

`record[A297951(Δ[A235355(n)])]`
-/

namespace A297944.P14931452796982453765
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297944.P14931452796982453765

/-! ## A297944.P12841847885072022041

`record[A297951(A330613(n+1))]`
-/

namespace A297944.P12841847885072022041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297944.P12841847885072022041

/-! ## A297944.P845745784262070004

`record[A003982(n)*A297951(n+1)]`
-/

namespace A297944.P845745784262070004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A297951 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297944.P845745784262070004

/-!
# A297945: Number of n X 2 0..1 arrays with every element equal to 1, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297945, the canonical program `A297945.P11061032151987964088` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297945 has offset 1).

The definition of A297945 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 188 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297945.P11061032151987964088

`ogf((1+4x^2-14x^3+4x^5)/(1-4x+2x^2-2x^3+6x^4+4x^5))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297945

/-- `ogf((1+4x^2-14x^3+4x^5)/(1-4x+2x^2-2x^3+6x^4+4x^5))` -/
def P11061032151987964088.Spec : Prop :=
  ∀ n, P11061032151987964088.a n = A297945 (n + 1)

theorem P11061032151987964088.correct : P11061032151987964088.Spec := by
  intro n
  simp only [A297945, Nat.add_sub_cancel]

end A297945

/-! ## A297945.P16730898355957187254

`A297951(∑[n+1]+2)`
-/

namespace A297945.P16730898355957187254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297945.P16730898355957187254

namespace A297945

/-- `A297951(∑[n+1]+2)` -/
def P16730898355957187254.Spec : Prop :=
  ∀ n, P16730898355957187254.a n = A297945 (n + 1)

end A297945

/-! ## A297945.P2598078382621481401

`A298389(∑[n+1]+2)`
-/

namespace A297945.P2598078382621481401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298389 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297945.P2598078382621481401

namespace A297945

/-- `A298389(∑[n+1]+2)` -/
def P2598078382621481401.Spec : Prop :=
  ∀ n, P2598078382621481401.a n = A297945 (n + 1)

end A297945

/-! ## A297945.P15887750445100774666

`A298560(2+∑[n+1])`
-/

namespace A297945.P15887750445100774666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298560 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A297945.P15887750445100774666

namespace A297945

/-- `A298560(2+∑[n+1])` -/
def P15887750445100774666.Spec : Prop :=
  ∀ n, P15887750445100774666.a n = A297945 (n + 1)

end A297945

/-! ## A297945.P6697178984351432104

`A298770(∑[n+1]+2)`
-/

namespace A297945.P6697178984351432104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298770 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297945.P6697178984351432104

namespace A297945

/-- `A298770(∑[n+1]+2)` -/
def P6697178984351432104.Spec : Prop :=
  ∀ n, P6697178984351432104.a n = A297945 (n + 1)

end A297945

/-!
# A297946: Number of nX3 0..1 arrays with every element equal to 1, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297946, there is no canonical definition to state claims against.
-/

/-! ## A297946.P10237625200801660613

`A297951(∑[n+2]+4)`
-/

namespace A297946.P10237625200801660613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297946.P10237625200801660613

/-! ## A297946.P15403296868404897083

`A298560(∑[n+2]+4)`
-/

namespace A297946.P15403296868404897083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298560 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297946.P15403296868404897083

/-! ## A297946.P6224765445962940543

`record[gcd(A297951(n+1), A303913(n))]`
-/

namespace A297946.P6224765445962940543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A297951 (n + 1)) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297946.P6224765445962940543

/-! ## A297946.P3904988399662883851

`record[gcd(A092921(n), A298560(n+4))]`
-/

namespace A297946.P3904988399662883851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A092921 n) (A298560 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297946.P3904988399662883851

/-!
# A297947: Number of nX4 0..1 arrays with every element equal to 1, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297947, there is no canonical definition to state claims against.
-/

/-! ## A297947.P2350173563505725088

`A297951(∑[n+3]+7)`
-/

namespace A297947.P2350173563505725088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A297947.P2350173563505725088

/-! ## A297947.P14408725219346280455

`A297951(eq[8, A050227(n+1)])+char[16]`
-/

namespace A297947.P14408725219346280455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050227 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

end

end A297947.P14408725219346280455

/-! ## A297947.P8373350525518605752

`A297951(eq[8, A050227(n+1)])%A017503(n)`
-/

namespace A297947.P8373350525518605752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A297951 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A017503 n)

end

end A297947.P8373350525518605752

/-!
# A297948: Number of nX5 0..1 arrays with every element equal to 1, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297948, there is no canonical definition to state claims against.
-/

/-! ## A297948.P11462365404862348478

`A297951(A374005(n+1))`
-/

namespace A297948.P11462365404862348478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (A374005 (n + 1)).toNat

end

end A297948.P11462365404862348478

/-!
# A297949: Number of nX6 0..1 arrays with every element equal to 1, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297949, there is no canonical definition to state claims against.
-/

/-! ## A297949.P9264310746765965096

`A297951(A374007(n+1))`
-/

namespace A297949.P9264310746765965096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (A374007 (n + 1)).toNat

end

end A297949.P9264310746765965096

/-!
# A297950: Number of n X 7 0..1 arrays with every element equal to 1, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297950, there is no canonical definition to state claims against.
-/

/-! ## A297950.P11751740569129782626

`A297951(A374008(n+1))`
-/

namespace A297950.P11751740569129782626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297951 (A374008 (n + 1)).toNat

end

end A297950.P11751740569129782626

/-!
# A297951: T(n,k)=Number of nXk 0..1 arrays with every element equal to 1, 2, 3 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297951, there is no canonical definition to state claims against.
-/

/-! ## A297951.P13715838433490317660

`A051724(12*A298560(n+1))`
-/

namespace A297951.P13715838433490317660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051724 (12 * A298560 (n + 1)).toNat

end

end A297951.P13715838433490317660

/-! ## A297951.P15275293693169254343

`A298560(n+1)%A061931(n+1)`
-/

namespace A297951.P15275293693169254343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A298560 (n + 1)) (A061931 (n + 1))

end

end A297951.P15275293693169254343

/-! ## A297951.P12683075047641715437

`A298560(n+1)/A307478(n+1)%2`
-/

namespace A297951.P12683075047641715437
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A298560 (n + 1) : ℚ) / (Int.tmod (A307478 (n + 1)) 2 : ℚ)

end

end A297951.P12683075047641715437

/-! ## A297951.P8797461881117944809

`A298560(n+1)+A010051(A061561(n))`
-/

namespace A297951.P8797461881117944809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298560 (n + 1) + A010051 (A061561 n).toNat

end

end A297951.P8797461881117944809

/-! ## A297951.P10763385367776261977

`A298560(n+1)+A000007(A204856(n))`
-/

namespace A297951.P10763385367776261977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298560 (n + 1) + A000007 (A204856 n).toNat

end

end A297951.P10763385367776261977

/-!
# A297952: Number of n X n 0..1 arrays with every element equal to 1, 2, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297952, there is no canonical definition to state claims against.
-/

/-! ## A297952.P10348762031525250885

`A297959(∑[4*n]+1)`
-/

namespace A297952.P10348762031525250885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297952.P10348762031525250885

/-! ## A297952.P17998017095477608118

`record[record[A297959(2*n+3)*n%2]*n%2]`
-/

namespace A297952.P17998017095477608118
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (2 * n + 3) * ((n % 2 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297952.P17998017095477608118

/-! ## A297952.P3514255742475174560

`record[A297959(A152271(n²))]`
-/

namespace A297952.P3514255742475174560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (A152271 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297952.P3514255742475174560

/-! ## A297952.P1487252696115293362

`record[A297959(A272267(n+1))]`
-/

namespace A297952.P1487252696115293362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (A272267 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297952.P1487252696115293362

/-! ## A297952.P4403549627347812538

`record[A297959(A330613(n+1))]`
-/

namespace A297952.P4403549627347812538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297952.P4403549627347812538

/-!
# A297953: Number of n X 2 0..1 arrays with every element equal to 1, 2, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297953, the canonical program `A297953.P2299825177623377696` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297953 has offset 1).

The definition of A297953 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297953.P1076652783577350233

`ogf((1+x+2x^2-2x^3-4x^4)/(1-2x+x^2-4x^3+4x^4))`
-/

namespace A297953.P1076652783577350233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, -2, -4] [1, -2, 1, -4, 4] n

end

end A297953.P1076652783577350233

namespace A297953

/-- `ogf((1+x+2x^2-2x^3-4x^4)/(1-2x+x^2-4x^3+4x^4))` -/
def P1076652783577350233.Spec : Prop :=
  ∀ n, P1076652783577350233.a n = A297953 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1076652783577350233.correct : P1076652783577350233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A297953, Nat.add_sub_cancel, A297953.P1076652783577350233.a, A297953.P2299825177623377696.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A297953

/-! ## A297953.P2299825177623377696

`2*a(n-1)-a(n-2)+4*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=13, a(4)=23`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297953

/-- `2*a(n-1)-a(n-2)+4*a(n-3)-4*a(n-4)` -/
def P2299825177623377696.Spec : Prop :=
  ∀ n, P2299825177623377696.a n = A297953 (n + 1)

theorem P2299825177623377696.correct : P2299825177623377696.Spec := by
  intro n
  simp only [A297953, Nat.add_sub_cancel]

end A297953

/-! ## A297953.P13710784151144079926

`A083318(n)+∑[A122946(n)]`
-/

namespace A297953.P13710784151144079926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A297953.P13710784151144079926

namespace A297953

/-- `A083318(n)+∑[A122946(n)]` -/
def P13710784151144079926.Spec : Prop :=
  ∀ n, P13710784151144079926.a n = A297953 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13710784151144079926.correct : P13710784151144079926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297953] [A297953.P13710784151144079926.f1, A297953.P13710784151144079926.a, A297953.P2299825177623377696.a] [A083318, A083318.P12261063635234226654.a, A122946, A122946.P4360769733323283658.a]

end A297953

/-! ## A297953.P13516204241170585235

`A151821(n+1)-floor(A097334(n)/2)`
-/

namespace A297953.P13516204241170585235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151821 (n + 1) - ⌊(A097334 n : ℚ) / 2⌋

end

end A297953.P13516204241170585235

namespace A297953

/-- `A151821(n+1)-floor(A097334(n)/2)` -/
def P13516204241170585235.Spec : Prop :=
  ∀ n, P13516204241170585235.a n = A297953 (n + 1)

end A297953

/-! ## A297953.P929935253994332868

`ceil(A151821(1+n)-A097334(n)/2)`
-/

namespace A297953.P929935253994332868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A151821 (1 + n) : ℚ) - (A097334 n : ℚ) / 2⌉

end

end A297953.P929935253994332868

namespace A297953

/-- `ceil(A151821(1+n)-A097334(n)/2)` -/
def P929935253994332868.Spec : Prop :=
  ∀ n, P929935253994332868.a n = A297953 (n + 1)

end A297953

/-! ## A297953.P8782055539496533481

`A131572(2*n)+(A089977(n+1)+1)*sqrt(1/4)`
-/

namespace A297953.P8782055539496533481
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A131572 (2 * n) : ℝ) + (A089977 (n + 1) + 1 : ℝ) * Real.sqrt ((1 : ℚ) / 4 : ℝ)

end

end A297953.P8782055539496533481

namespace A297953

/-- `A131572(2*n)+(A089977(n+1)+1)*sqrt(1/4)` -/
def P8782055539496533481.Spec : Prop :=
  ∀ n, P8782055539496533481.a n = (A297953 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8782055539496533481.correct : P8782055539496533481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297953] [A297953.P8782055539496533481.a, A297953.P2299825177623377696.a] [A089977, A089977.P8813238022205222858.a, A131572, A131572.P9577111679709135137.a]

end A297953

/-!
# A297954: Number of n X 3 0..1 arrays with every element equal to 1, 2, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297954, the canonical program `A297954.P15686510773509766519` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297954 has offset 1).

The definition of A297954 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 273 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297954.P15686510773509766519

`ogf((1+5x-x^2-20x^3-32x^4+8x^5+44x^6+32x^7+7x^8+9x^9+11x^10+12x^11+4x^12)/(1-2x-2x^2-x^3+8x^4+2x^5+2x^6-2x^7+x^8-2x^9-3x^11-2x^12))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297954

/-- `ogf((1+5x-x^2-20x^3-32x^4+8x^5+44x^6+32x^7+7x^8+9x^9+11x^10+12x^11+4x^12)/(1-2x-2x^2-x^3+8x^4+2x^5+2x^6-2x^7+x^8-2x^9-3x^11-2x^12))` -/
def P15686510773509766519.Spec : Prop :=
  ∀ n, P15686510773509766519.a n = A297954 (n + 1)

theorem P15686510773509766519.correct : P15686510773509766519.Spec := by
  intro n
  simp only [A297954, Nat.add_sub_cancel]

end A297954

/-! ## A297954.P12355804514596226064

`A297959(∑[n+2]+4)`
-/

namespace A297954.P12355804514596226064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297954.P12355804514596226064

namespace A297954

/-- `A297959(∑[n+2]+4)` -/
def P12355804514596226064.Spec : Prop :=
  ∀ n, P12355804514596226064.a n = A297954 (n + 1)

end A297954

/-! ## A297954.P15684011079075346215

`A298775(∑[n+2]+4)`
-/

namespace A297954.P15684011079075346215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298775 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297954.P15684011079075346215

namespace A297954

/-- `A298775(∑[n+2]+4)` -/
def P15684011079075346215.Spec : Prop :=
  ∀ n, P15684011079075346215.a n = A297954 (n + 1)

end A297954

/-!
# A297955: Number of nX4 0..1 arrays with every element equal to 1, 2, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297955, there is no canonical definition to state claims against.
-/

/-! ## A297955.P6204425596604486160

`A297959(∑[n+3]+7)`
-/

namespace A297955.P6204425596604486160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A297955.P6204425596604486160

/-! ## A297955.P11297400994477472368

`A298775(∑[n+3]+7)`
-/

namespace A297955.P11297400994477472368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298775 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A297955.P11297400994477472368

/-!
# A297956: Number of nX5 0..1 arrays with every element equal to 1, 2, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297956, there is no canonical definition to state claims against.
-/

/-! ## A297956.P15786335355606505533

`A297959(A374005(n+1))`
-/

namespace A297956.P15786335355606505533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (A374005 (n + 1)).toNat

end

end A297956.P15786335355606505533

/-!
# A297957: Number of nX6 0..1 arrays with every element equal to 1, 2, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297957, there is no canonical definition to state claims against.
-/

/-! ## A297957.P14825722034505448771

`A297959(A374007(n+1))`
-/

namespace A297957.P14825722034505448771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (A374007 (n + 1)).toNat

end

end A297957.P14825722034505448771

/-!
# A297958: Number of nX7 0..1 arrays with every element equal to 1, 2, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297958, there is no canonical definition to state claims against.
-/

/-! ## A297958.P12003754572300518068

`A297959(A374008(n+1))`
-/

namespace A297958.P12003754572300518068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297959 (A374008 (n + 1)).toNat

end

end A297958.P12003754572300518068

/-!
# A297959: T(n,k)=Number of nXk 0..1 arrays with every element equal to 1, 2, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297959, there is no canonical definition to state claims against.
-/

/-! ## A297959.P7842428517565275814

`A298775(n+1)-A025469(A080510(n+1))`
-/

namespace A297959.P7842428517565275814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298775 (n + 1) - A025469 (A080510 (n + 1)).toNat

end

end A297959.P7842428517565275814

/-! ## A297959.P8440699918386602693

`A298775(n+1)-A054899(A010894(n))`
-/

namespace A297959.P8440699918386602693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298775 (n + 1) - A054899 (A010894 (n + 21)).toNat

end

end A297959.P8440699918386602693

/-! ## A297959.P802145064118256330

`A298775(n+1)-A011732(A010894(n)²)`
-/

namespace A297959.P802145064118256330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298775 (n + 1) - A011732 (A010894 (n + 21) ^ 2).toNat

end

end A297959.P802145064118256330

/-! ## A297959.P10162305115136008905

`A298775(n+1)-A011732(2*A010894(n))`
-/

namespace A297959.P10162305115136008905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298775 (n + 1) - A011732 (2 * A010894 (n + 21)).toNat

end

end A297959.P10162305115136008905

/-! ## A297959.P5868784820701500562

`A298775(n+1)-A185284(A064989(n+1))`
-/

namespace A297959.P5868784820701500562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298775 (n + 1) - A185284 (A064989 (n + 1)).toNat

end

end A297959.P5868784820701500562

/-!
# A297963: The smallest position with nim-value n in subtract-a-square game.

The programs for A297963, there is no canonical definition to state claims against.
-/

/-! ## A297963.P13669026601922457760

`fo[A014586(n)]`
-/

namespace A297963.P13669026601922457760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014586 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A297963.P13669026601922457760

/-!
# A297964: a(n) = A296220(n) - 4n.

The programs for A297964, there is no canonical definition to state claims against.
-/

/-! ## A297964.P14971555441970590637

`A296220(n)-4*n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A297964.P14971555441970590637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296220 n - (4 * n : ℤ)

end

end A297964.P14971555441970590637

/-! ## A297964.P826493171401858610

`A296220(n)+1-A016813(n)`
-/

namespace A297964.P826493171401858610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296220 n + 1 - A016813 n

end

end A297964.P826493171401858610

/-! ## A297964.P14280644077274218441

`A296220(n)+2-A016825(n)`
-/

namespace A297964.P14280644077274218441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296220 n + 2 - A016825 n

end

end A297964.P14280644077274218441

/-! ## A297964.P9566329268471922885

`A296220(n)-A005843(n)-A005843(n)`
-/

namespace A297964.P9566329268471922885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296220 n - A005843 n - A005843 n

end

end A297964.P9566329268471922885

/-! ## A297964.P57094559082918050

`A296220(n)+4-A008586(n+1)`
-/

namespace A297964.P57094559082918050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296220 n + 4 - A008586 (n + 1)

end

end A297964.P57094559082918050

/-! ## A297964.P1813165971437901161

`A028310(A296220(n))-A008586(n)`
-/

namespace A297964.P1813165971437901161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A296220 n).toNat - A008586 n

end

end A297964.P1813165971437901161

/-!
# A297965: a(n) = Fibonacci(binomial(n+3, 3)).

The programs for A297965, the canonical program `A297965.P18425207488395800533` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297965 has offset 0).

The definition of A297965 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(C(n+3, 3))` (program `A297965.P18425207488395800533`, by `A297965.P18425207488395800533.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A297965.P18425207488395800533

`A000045(C(n+3, 3))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A297965

/-- `A000045(C(n+3, 3))` -/
def P18425207488395800533.Spec : Prop :=
  ∀ n, P18425207488395800533.a n = A297965 n

theorem P18425207488395800533.correct : P18425207488395800533.Spec := by
  intro n
  simp only [A297965]

end A297965

/-! ## A297965.P12802016922407153068

`A000071(∑[∑[n+1]])+1`
-/

namespace A297965.P12802016922407153068
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A297965.P12802016922407153068

namespace A297965

/-- `A000071(∑[∑[n+1]])+1` -/
def P12802016922407153068.Spec : Prop :=
  ∀ n, P12802016922407153068.a n = A297965 n

end A297965

/-! ## A297965.P2735891529184827279

`A212804(∑[∑[1+n]]+1)`
-/

namespace A297965.P2735891529184827279
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297965.P2735891529184827279

namespace A297965

/-- `A212804(∑[∑[1+n]]+1)` -/
def P2735891529184827279.Spec : Prop :=
  ∀ n, P2735891529184827279.a n = A297965 n

end A297965

/-! ## A297965.P17661422240035334555

`record[A000045(A213500(n+1))]`
-/

namespace A297965.P17661422240035334555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A213500 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297965.P17661422240035334555

namespace A297965

/-- `record[A000045(A213500(n+1))]` -/
def P17661422240035334555.Spec : Prop :=
  ∀ n, P17661422240035334555.a n = A297965 n

end A297965

/-!
# A297966: a(n) = 3^n mod prime(n).

The programs for A297966, the canonical program `A297966.P17815373166594511634` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297966 has offset 1).

The definition of A297966 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3^(n+1))%A000040(n+1)` (program `A297966.P17815373166594511634`, by `A297966.P17815373166594511634.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A297966.P17815373166594511634

`(3^(n+1))%A000040(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A297966

/-- `(3^(n+1))%A000040(n+1)` -/
def P17815373166594511634.Spec : Prop :=
  ∀ n, P17815373166594511634.a n = A297966 (n + 1)

theorem P17815373166594511634.correct : P17815373166594511634.Spec := by
  intro n
  simp only [A297966, Nat.add_sub_cancel]

end A297966

/-! ## A297966.P9773527325572329722

`(3^(n+1))%Δ[A007504(n)]`
-/

namespace A297966.P9773527325572329722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (3 ^ (n + 1) : ℤ) (f1 (n + 1) - f1 n)

end

end A297966.P9773527325572329722

namespace A297966

/-- `(3^(n+1))%Δ[A007504(n)]` -/
def P9773527325572329722.Spec : Prop :=
  ∀ n, P9773527325572329722.a n = A297966 (n + 1)

end A297966

/-! ## A297966.P8378833979694954020

`or(1, 3^(n+1))%A008578(n+2)`
-/

namespace A297966.P8378833979694954020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.lor 1 (3 ^ (n + 1)) : ℤ) (A008578 (n + 2))

end

end A297966.P8378833979694954020

namespace A297966

/-- `or(1, 3^(n+1))%A008578(n+2)` -/
def P8378833979694954020.Spec : Prop :=
  ∀ n, P8378833979694954020.a n = A297966 (n + 1)

end A297966

/-! ## A297966.P12773156904043932744

`A133494(n+2)%record[A006530(n+2)]`
-/

namespace A297966.P12773156904043932744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133494 (n + 2)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A297966.P12773156904043932744

namespace A297966

/-- `A133494(n+2)%record[A006530(n+2)]` -/
def P12773156904043932744.Spec : Prop :=
  ∀ n, P12773156904043932744.a n = A297966 (n + 1)

end A297966

/-! ## A297966.P15986055857564712251

`Δ[A003462(n+1)]%record[A014963(n+2)]`
-/

namespace A297966.P15986055857564712251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A297966.P15986055857564712251

namespace A297966

/-- `Δ[A003462(n+1)]%record[A014963(n+2)]` -/
def P15986055857564712251.Spec : Prop :=
  ∀ n, P15986055857564712251.a n = A297966 (n + 1)

end A297966

/-! ## A297966.P4230224765247890479

`Δ[A029858(n+1)]%record[A020639(n+2)]`
-/

namespace A297966.P4230224765247890479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029858 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A297966.P4230224765247890479

namespace A297966

/-- `Δ[A029858(n+1)]%record[A020639(n+2)]` -/
def P4230224765247890479.Spec : Prop :=
  ∀ n, P4230224765247890479.a n = A297966 (n + 1)

end A297966

/-! ## A297966.P5823716414679252262

`A038754(2*(n+1))%record[A014963(n+2)]`
-/

namespace A297966.P5823716414679252262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038754 (2 * (n + 1))) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A297966.P5823716414679252262

namespace A297966

/-- `A038754(2*(n+1))%record[A014963(n+2)]` -/
def P5823716414679252262.Spec : Prop :=
  ∀ n, P5823716414679252262.a n = A297966 (n + 1)

end A297966

/-! ## A297966.P1608252977941265898

`A108411(2*(n+1))%record[A020639(n+2)]`
-/

namespace A297966.P1608252977941265898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108411 (2 * (n + 1))) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A297966.P1608252977941265898

namespace A297966

/-- `A108411(2*(n+1))%record[A020639(n+2)]` -/
def P1608252977941265898.Spec : Prop :=
  ∀ n, P1608252977941265898.a n = A297966 (n + 1)

end A297966

/-! ## A297966.P7781872439916832987

`(3*sqrt(A001019(n)))%record[A051664(n+1)]`
-/

namespace A297966.P7781872439916832987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051664 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (3 * Real.sqrt (A001019 n : ℝ))) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A297966.P7781872439916832987

namespace A297966

/-- `(3*sqrt(A001019(n)))%record[A051664(n+1)]` -/
def P7781872439916832987.Spec : Prop :=
  ∀ n, P7781872439916832987.a n = A297966 (n + 1)

end A297966

/-! ## A297966.P11316391792142760590

`sqrt(A001019(n+1))%record[A051664(n+1)]`
-/

namespace A297966.P11316391792142760590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051664 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A001019 (n + 1) : ℝ))) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A297966.P11316391792142760590

namespace A297966

/-- `sqrt(A001019(n+1))%record[A051664(n+1)]` -/
def P11316391792142760590.Spec : Prop :=
  ∀ n, P11316391792142760590.a n = A297966 (n + 1)

end A297966

/-!
# A297967: a(n) = 5^n mod prime(n).

The programs for A297967, the canonical program `A297967.P1346066263123891918` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297967 has offset 1).

The definition of A297967 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5^(n+1))%A000040(n+1)` (program `A297967.P1346066263123891918`, by `A297967.P1346066263123891918.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A297967.P1346066263123891918

`(5^(n+1))%A000040(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A297967

/-- `(5^(n+1))%A000040(n+1)` -/
def P1346066263123891918.Spec : Prop :=
  ∀ n, P1346066263123891918.a n = A297967 (n + 1)

theorem P1346066263123891918.correct : P1346066263123891918.Spec := by
  intro n
  simp only [A297967, Nat.add_sub_cancel]

end A297967

/-! ## A297967.P16660311681024513270

`(5^(n+1))%Δ[A007504(n)]`
-/

namespace A297967.P16660311681024513270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (5 ^ (n + 1) : ℤ) (f1 (n + 1) - f1 n)

end

end A297967.P16660311681024513270

namespace A297967

/-- `(5^(n+1))%Δ[A007504(n)]` -/
def P16660311681024513270.Spec : Prop :=
  ∀ n, P16660311681024513270.a n = A297967 (n + 1)

end A297967

/-! ## A297967.P18044253948256432650

`(5^(Δ[n²]-n))%record[A014963(n+2)]`
-/

namespace A297967.P18044253948256432650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((5 : ℚ) ^ ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ) : ℤ))) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A297967.P18044253948256432650

namespace A297967

/-- `(5^(Δ[n²]-n))%record[A014963(n+2)]` -/
def P18044253948256432650.Spec : Prop :=
  ∀ n, P18044253948256432650.a n = A297967 (n + 1)

end A297967

/-! ## A297967.P1604821042262208685

`A000351(n+1)%A273960(n+1)`
-/

namespace A297967.P1604821042262208685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000351 (n + 1)) (A273960 (n + 1))

end

end A297967.P1604821042262208685

namespace A297967

/-- `A000351(n+1)%A273960(n+1)` -/
def P1604821042262208685.Spec : Prop :=
  ∀ n, P1604821042262208685.a n = A297967 (n + 1)

end A297967

/-! ## A297967.P18381130181829103118

`A056487(2*n+2)%A014963(Δ[A007504(n)])`
-/

namespace A297967.P18381130181829103118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056487 (2 * n + 2)) (A014963 (f1 (n + 1) - f1 n).toNat)

end

end A297967.P18381130181829103118

namespace A297967

/-- `A056487(2*n+2)%A014963(Δ[A007504(n)])` -/
def P18381130181829103118.Spec : Prop :=
  ∀ n, P18381130181829103118.a n = A297967 (n + 1)

end A297967

/-!
# A297968: Number of solutions to x*y*(x+y)=n in coprime integers.

The programs for A297968, there is no canonical definition to state claims against.
-/

/-! ## A297968.P1747844529263173825

`A168674(A056730(2*n+5)%A325789(n+2))`
-/

namespace A297968.P1747844529263173825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 (Int.tmod (A056730 (2 * n + 5)) (A325789 (n + 2))).toNat

end

end A297968.P1747844529263173825

/-!
# A297971: Number of n X n 0..1 arrays with every element equal to 2, 3, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297971, there is no canonical definition to state claims against.
-/

/-! ## A297971.P32572735758251402

`A297978(∑[4*n]+1)`
-/

namespace A297971.P32572735758251402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297978 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297971.P32572735758251402

/-!
# A297972: Number of n X 2 0..1 arrays with every element equal to 2, 3, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297972, the canonical program `A297972.P14894459709931054591` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297972 has offset 1).

The definition of A297972 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 251 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297972.P14387933184684250113

`ogf((x+2x^2)/(1-x-3x^2-2x^3))`
-/

namespace A297972.P14387933184684250113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2] [1, -1, -3, -2] n

end

end A297972.P14387933184684250113

namespace A297972

/-- `ogf((x+2x^2)/(1-x-3x^2-2x^3))` -/
def P14387933184684250113.Spec : Prop :=
  ∀ n, P14387933184684250113.a n = A297972 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14387933184684250113.correct : P14387933184684250113.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A297972, Nat.add_sub_cancel, A297972.P14387933184684250113.a, A297972.P14894459709931054591.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A297972

/-! ## A297972.P14894459709931054591

`a(n-1)+3*a(n-2)+2*a(n-3)` with `a(0)=0, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297972

/-- `a(n-1)+3*a(n-2)+2*a(n-3)` -/
def P14894459709931054591.Spec : Prop :=
  ∀ n, (P14894459709931054591.a n : ℤ) = A297972 (n + 1)

theorem P14894459709931054591.correct : P14894459709931054591.Spec := by
  intro n
  simp only [A297972, Nat.add_sub_cancel]

end A297972

/-! ## A297972.P16059216259532575420

`record[A303727(n+1)]-A057728(A152950(n+1))`
-/

namespace A297972.P16059216259532575420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A057728 (A152950 (n + 1)).toNat

end

end A297972.P16059216259532575420

namespace A297972

/-- `record[A303727(n+1)]-A057728(A152950(n+1))` -/
def P16059216259532575420.Spec : Prop :=
  ∀ n, P16059216259532575420.a n = A297972 (n + 1)

end A297972

/-! ## A297972.P10260299032514889360

`A300175(∑[n+1]+2)`
-/

namespace A297972.P10260299032514889360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300175 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297972.P10260299032514889360

namespace A297972

/-- `A300175(∑[n+1]+2)` -/
def P10260299032514889360.Spec : Prop :=
  ∀ n, P10260299032514889360.a n = A297972 (n + 1)

end A297972

/-! ## A297972.P5131718493292986736

`record[A300175(n+1)/A183610(n)]`
-/

namespace A297972.P5131718493292986736
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300175 (n + 1) : ℚ) / (A183610 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297972.P5131718493292986736

namespace A297972

/-- `record[A300175(n+1)/A183610(n)]` -/
def P5131718493292986736.Spec : Prop :=
  ∀ n, P5131718493292986736.a n = (A297972 (n + 1) : ℚ)

end A297972

/-!
# A297973: Number of nX3 0..1 arrays with every element equal to 2, 3, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297973, there is no canonical definition to state claims against.
-/

/-! ## A297973.P13934922064963067861

`A297978(∑[n+2]+4)`
-/

namespace A297973.P13934922064963067861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297978 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297973.P13934922064963067861

/-!
# A297974: Number of n X 4 0..1 arrays with every element equal to 2, 3, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297974, there is no canonical definition to state claims against.
-/

/-! ## A297974.P12416624594871844479

`A297978(A374004(n+1))`
-/

namespace A297974.P12416624594871844479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297978 (A374004 (n + 1)).toNat

end

end A297974.P12416624594871844479

/-! ## A297974.P10647318531779622785

`A297978(A141214(n+1))`
-/

namespace A297974.P10647318531779622785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297978 (A141214 (n + 1)).toNat

end

end A297974.P10647318531779622785

/-!
# A297975: Number of nX5 0..1 arrays with every element equal to 2, 3, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297975, there is no canonical definition to state claims against.
-/

/-! ## A297975.P2977454124129246044

`A297978(A374005(n+1))`
-/

namespace A297975.P2977454124129246044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297978 (A374005 (n + 1)).toNat

end

end A297975.P2977454124129246044

/-! ## A297975.P9356408236942476771

`A297978(Δ[A264443(n)])`
-/

namespace A297975.P9356408236942476771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297978 (f1 (n + 1) - f1 n).toNat

end

end A297975.P9356408236942476771

/-!
# A297976: Number of nX6 0..1 arrays with every element equal to 2, 3, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297976, there is no canonical definition to state claims against.
-/

/-! ## A297976.P13108040396750426933

`A297978(A374007(n+1))`
-/

namespace A297976.P13108040396750426933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297978 (A374007 (n + 1)).toNat

end

end A297976.P13108040396750426933

/-!
# A297977: Number of nX7 0..1 arrays with every element equal to 2, 3, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297977, there is no canonical definition to state claims against.
-/

/-! ## A297977.P4908511659273863519

`A297978(A374008(n+1))`
-/

namespace A297977.P4908511659273863519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297978 (A374008 (n + 1)).toNat

end

end A297977.P4908511659273863519

/-!
# A297978: T(n,k)=Number of nXk 0..1 arrays with every element equal to 2, 3, 4 or 5 king-move adjacent elements, with upper left element zero.

The programs for A297978, there is no canonical definition to state claims against.
-/

/-! ## A297978.P18226547720303328856

`A299602(n+1)-A285097(A317525(n+1))`
-/

namespace A297978.P18226547720303328856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299602 (n + 1) - A285097 (A317525 (n + 1)).toNat

end

end A297978.P18226547720303328856

/-! ## A297978.P2033276531414254338

`and(A127288(A298841(n+1)), A298461(n+1))`
-/

namespace A297978.P2033276531414254338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127288 (A298841 (n + 1)).toNat) (A298461 (n + 1))

end

end A297978.P2033276531414254338

/-! ## A297978.P1725545748591005288

`and(A127288(A298629(n+1)), A298841(n+1))`
-/

namespace A297978.P1725545748591005288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127288 (A298629 (n + 1)).toNat) (A298841 (n + 1))

end

end A297978.P1725545748591005288

/-! ## A297978.P4192038060685192200

`A298461(n+1)-A185255(A298461(n+1))`
-/

namespace A297978.P4192038060685192200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298461 (n + 1) - A185255 (A298461 (n + 1)).toNat

end

end A297978.P4192038060685192200

/-! ## A297978.P15770568748861558666

`A132203(A174669(n))`
-/

namespace A297978.P15770568748861558666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132203 (A174669 n).toNat

end

end A297978.P15770568748861558666

/-!
# A297979: Number of n X n 0..1 arrays with every element equal to 0, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297979, there is no canonical definition to state claims against.
-/

/-! ## A297979.P10053001978410837620

`A297986(∑[4*n]+1)`
-/

namespace A297979.P10053001978410837620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297979.P10053001978410837620

/-!
# A297980: Number of n X 2 0..1 arrays with every element equal to 0, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297980, the canonical program `A297980.P1204491505141638529` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297980 has offset 1).

The definition of A297980 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 367 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297980.P5827525937496459687

`ogf((1+5x+3x^2-2x^4)/(1-3x^2-2x^3+2x^4))`
-/

namespace A297980.P5827525937496459687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 3, 0, -2] [1, 0, -3, -2, 2] n

end

end A297980.P5827525937496459687

namespace A297980

/-- `ogf((1+5x+3x^2-2x^4)/(1-3x^2-2x^3+2x^4))` -/
def P5827525937496459687.Spec : Prop :=
  ∀ n, P5827525937496459687.a n = A297980 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5827525937496459687.correct : P5827525937496459687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A297980, Nat.add_sub_cancel, A297980.P5827525937496459687.a, A297980.P1204491505141638529.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A297980

/-! ## A297980.P1204491505141638529

`3*a(n-2)+2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=5, a(2)=6, a(3)=17, a(4)=24`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297980

/-- `3*a(n-2)+2*a(n-3)-2*a(n-4)` -/
def P1204491505141638529.Spec : Prop :=
  ∀ n, P1204491505141638529.a n = A297980 (n + 1)

theorem P1204491505141638529.correct : P1204491505141638529.Spec := by
  intro n
  simp only [A297980, Nat.add_sub_cancel]

end A297980

/-! ## A297980.P4457915862645302626

`record[ratio[A297986(n+1)]]`
-/

namespace A297980.P4457915862645302626
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297980.P4457915862645302626

namespace A297980

/-- `record[ratio[A297986(n+1)]]` -/
def P4457915862645302626.Spec : Prop :=
  ∀ n, P4457915862645302626.a n = (A297980 (n + 1) : ℚ)

end A297980

/-! ## A297980.P10232990899641296584

`A297986(∑[n+1]+2)`
-/

namespace A297980.P10232990899641296584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A297980.P10232990899641296584

namespace A297980

/-- `A297986(∑[n+1]+2)` -/
def P10232990899641296584.Spec : Prop :=
  ∀ n, P10232990899641296584.a n = A297980 (n + 1)

end A297980

/-! ## A297980.P16627040459594135645

`record[A297986(A278512(n+1))]`
-/

namespace A297980.P16627040459594135645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (A278512 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297980.P16627040459594135645

namespace A297980

/-- `record[A297986(A278512(n+1))]` -/
def P16627040459594135645.Spec : Prop :=
  ∀ n, P16627040459594135645.a n = A297980 (n + 1)

end A297980

/-!
# A297981: Number of n X 3 0..1 arrays with every element equal to 0, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297981, the canonical program `A297981.P8699248062650338977` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297981 has offset 1).

The definition of A297981 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 370 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A297981.P8699248062650338977

`ogf((1+5x-6x^2-10x^3-7x^4+x^5-6x^6+22x^7+38x^8+14x^9-14x^10-16x^11-4x^12)/(1-x-2x^2-x^3+x^4+4x^6+8x^7+2x^8-4x^9-6x^10-2x^11))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297981

/-- `ogf((1+5x-6x^2-10x^3-7x^4+x^5-6x^6+22x^7+38x^8+14x^9-14x^10-16x^11-4x^12)/(1-x-2x^2-x^3+x^4+4x^6+8x^7+2x^8-4x^9-6x^10-2x^11))` -/
def P8699248062650338977.Spec : Prop :=
  ∀ n, P8699248062650338977.a n = A297981 (n + 1)

theorem P8699248062650338977.correct : P8699248062650338977.Spec := by
  intro n
  simp only [A297981, Nat.add_sub_cancel]

end A297981

/-! ## A297981.P5925884897929492185

`A297986(∑[n+2]+4)`
-/

namespace A297981.P5925884897929492185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297981.P5925884897929492185

namespace A297981

/-- `A297986(∑[n+2]+4)` -/
def P5925884897929492185.Spec : Prop :=
  ∀ n, P5925884897929492185.a n = A297981 (n + 1)

end A297981

/-! ## A297981.P16546767893326607402

`A298635(A167614(n+1))`
-/

namespace A297981.P16546767893326607402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298635 (A167614 (n + 1)).toNat

end

end A297981.P16546767893326607402

namespace A297981

/-- `A298635(A167614(n+1))` -/
def P16546767893326607402.Spec : Prop :=
  ∀ n, P16546767893326607402.a n = A297981 (n + 1)

end A297981

/-!
# A297982: Number of n X 4 0..1 arrays with every element equal to 0, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297982, there is no canonical definition to state claims against.
-/

/-! ## A297982.P10929453546501891430

`A298631(1+n)-2%A285943(n)`
-/

namespace A297982.P10929453546501891430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298631 (1 + n) - Int.tmod 2 (A285943 n)

end

end A297982.P10929453546501891430

/-! ## A297982.P15355966337830704949

`A297986(∑[n+3]+7)`
-/

namespace A297982.P15355966337830704949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A297982.P15355966337830704949

/-!
# A297983: Number of nX5 0..1 arrays with every element equal to 0, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297983, there is no canonical definition to state claims against.
-/

/-! ## A297983.P2374647355741272559

`A297986(∑[n+4]+11)`
-/

namespace A297983.P2374647355741272559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A297983.P2374647355741272559

/-!
# A297984: Number of nX6 0..1 arrays with every element equal to 0, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297984, there is no canonical definition to state claims against.
-/

/-! ## A297984.P12810767264485320749

`A297986(C(n+6, 2)+6)`
-/

namespace A297984.P12810767264485320749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (Nat.choose (n + 6) 2 + 6)

end

end A297984.P12810767264485320749

/-!
# A297985: Number of nX7 0..1 arrays with every element equal to 0, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297985, there is no canonical definition to state claims against.
-/

/-! ## A297985.P5919405540280060709

`A297986(A167487(n+5))`
-/

namespace A297985.P5919405540280060709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (A167487 (n + 5)).toNat

end

end A297985.P5919405540280060709

/-! ## A297985.P16256654158204293866

`A297986(A374008(n+1))`
-/

namespace A297985.P16256654158204293866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297986 (A374008 (n + 1)).toNat

end

end A297985.P16256654158204293866

/-!
# A297986: T(n,k)=Number of nXk 0..1 arrays with every element equal to 0, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297986, there is no canonical definition to state claims against.
-/

/-! ## A297986.P12264639679035050023

`A298635(n+1)^Δ[A055645(n)]`
-/

namespace A297986.P12264639679035050023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055645 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A298635 (n + 1) : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A297986.P12264639679035050023

/-! ## A297986.P15994553420029463439

`A298635(n+1)%A268126(n+1)`
-/

namespace A297986.P15994553420029463439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A298635 (n + 1)) (A268126 (n + 1))

end

end A297986.P15994553420029463439

/-! ## A297986.P4969546476840619906

`A298635(and(1, A086839(n+1))+n)`
-/

namespace A297986.P4969546476840619906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298635 (Int.land 1 (A086839 (n + 1)) + (n : ℤ)).toNat

end

end A297986.P4969546476840619906

/-! ## A297986.P7375429777556190284

`A298635(n+1)^A118395(2^∑{e}[n+1, val(#!, 2)])`
-/

namespace A297986.P7375429777556190284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A298635 (n + 1) : ℚ) ^ (A118395 (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f1 n) p)) 2)) : ℤ)

end

end A297986.P7375429777556190284

/-!
# A297987: Number of n X n 0..1 arrays with every element equal to 1, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297987, there is no canonical definition to state claims against.
-/

/-! ## A297987.P9051794029008731344

`A297993(∑[4*n]+1)`
-/

namespace A297987.P9051794029008731344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297993 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A297987.P9051794029008731344

/-! ## A297987.P8106094466728341284

`record[A003982(n)*A297993(n+1)]`
-/

namespace A297987.P8106094466728341284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A297993 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297987.P8106094466728341284

/-!
# A297988: Number of nX3 0..1 arrays with every element equal to 1, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297988, there is no canonical definition to state claims against.
-/

/-! ## A297988.P7093998041241371572

`A297993(∑[n+2]+4)`
-/

namespace A297988.P7093998041241371572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297993 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A297988.P7093998041241371572

/-! ## A297988.P5359660218887145924

`A298846(A373663(n+1))`
-/

namespace A297988.P5359660218887145924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298846 (A373663 (n + 1)).toNat

end

end A297988.P5359660218887145924

/-! ## A297988.P8102278459639850880

`A298653(A167614(n+1))`
-/

namespace A297988.P8102278459639850880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298653 (A167614 (n + 1)).toNat

end

end A297988.P8102278459639850880

/-! ## A297988.P5712477915482709476

`A299607(A034856(n+2))`
-/

namespace A297988.P5712477915482709476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299607 (A034856 (n + 2)).toNat

end

end A297988.P5712477915482709476

/-!
# A297989: Number of nX4 0..1 arrays with every element equal to 1, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297989, there is no canonical definition to state claims against.
-/

/-! ## A297989.P15179277461871704934

`A297993(A374004(n+1))`
-/

namespace A297989.P15179277461871704934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297993 (A374004 (n + 1)).toNat

end

end A297989.P15179277461871704934

/-! ## A297989.P3268126544002792989

`A297993(A141214(n+1))`
-/

namespace A297989.P3268126544002792989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297993 (A141214 (n + 1)).toNat

end

end A297989.P3268126544002792989

/-!
# A297990: Number of nX5 0..1 arrays with every element equal to 1, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297990, there is no canonical definition to state claims against.
-/

/-! ## A297990.P7130214706664022563

`A297993(A374005(n+1))`
-/

namespace A297990.P7130214706664022563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297993 (A374005 (n + 1)).toNat

end

end A297990.P7130214706664022563

/-!
# A297991: Number of nX6 0..1 arrays with every element equal to 1, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297991, there is no canonical definition to state claims against.
-/

/-! ## A297991.P3869053248960350970

`A297993(A374007(n+1))`
-/

namespace A297991.P3869053248960350970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297993 (A374007 (n + 1)).toNat

end

end A297991.P3869053248960350970

/-!
# A297992: Number of nX7 0..1 arrays with every element equal to 1, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297992, there is no canonical definition to state claims against.
-/

/-! ## A297992.P6731854084739109072

`A297993(A374008(n+1))`
-/

namespace A297992.P6731854084739109072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297993 (A374008 (n + 1)).toNat

end

end A297992.P6731854084739109072

/-!
# A297993: T(n,k)=Number of nXk 0..1 arrays with every element equal to 1, 2, 3 or 6 king-move adjacent elements, with upper left element zero.

The programs for A297993, there is no canonical definition to state claims against.
-/

/-! ## A297993.P6526896904443258754

`A298846(n+1)-A235145(A177944(n))`
-/

namespace A297993.P6526896904443258754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298846 (n + 1) - A235145 (A177944 n).toNat

end

end A297993.P6526896904443258754

/-! ## A297993.P1884286467270740146

`A298846(n+1)-A055641(A220054(n))`
-/

namespace A297993.P1884286467270740146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298846 (n + 1) - A055641 (A220054 n).toNat

end

end A297993.P1884286467270740146

/-! ## A297993.P13380545297864466888

`A298846(n+1)-A025469(A138381(n+1))`
-/

namespace A297993.P13380545297864466888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298846 (n + 1) - A025469 (A138381 (n + 1)).toNat

end

end A297993.P13380545297864466888

/-! ## A297993.P5303547778433863551

`A298846(n+1)-A010054(A238705(2*(n+1)))`
-/

namespace A297993.P5303547778433863551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298846 (n + 1) - A010054 (A238705 (2 * (n + 1))).toNat

end

end A297993.P5303547778433863551

/-!
# A297994: Primes such that the decimal digits in the first half of the number are a nontrivial permutation of the digits in the second half.

The programs for A297994, there is no canonical definition to state claims against.
-/

/-! ## A297994.P14894321879300030502

`p?[A272655(n+2)]`
-/

namespace A297994.P14894321879300030502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272655 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A297994.P14894321879300030502

/-!
# A297996: a(1)=2, a(2)=3, a(3)=5 and a(n) = (a(1) + a(2) + a(3) + ... + a(n-1))/a(n-1).

The programs for A297996, the canonical program `A297996.P16575959188100683387` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A297996 has offset 1).

The definition of A297996 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A297996.P7132365665074227543

`ogf((2+x-4x^3+2x^4)/(1-x-x^2+x^3))`
-/

namespace A297996.P7132365665074227543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, 0, -4, 2] [1, -1, -1, 1] n

end

end A297996.P7132365665074227543

namespace A297996

/-- `ogf((2+x-4x^3+2x^4)/(1-x-x^2+x^3))` -/
def P7132365665074227543.Spec : Prop :=
  ∀ n, P7132365665074227543.a n = A297996 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7132365665074227543.correct : P7132365665074227543.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A297996, Nat.add_sub_cancel, A297996.P7132365665074227543.a, A297996.P16575959188100683387.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A297996

/-! ## A297996.P16575959188100683387

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=2, a(1)=3, a(2)=5, a(3)=2, a(4)=6`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A297996

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P16575959188100683387.Spec : Prop :=
  ∀ n, P16575959188100683387.a n = A297996 (n + 1)

theorem P16575959188100683387.correct : P16575959188100683387.Spec := by
  intro n
  simp only [A297996, Nat.add_sub_cancel]

end A297996

/-! ## A297996.P9995358488052336871

`1+a(n-2)` with `a(0)=2, a(1)=3, a(2)=5, a(3)=2`
-/

namespace A297996.P9995358488052336871
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 5, 2] fun n a =>
  1 + a (n - 2)

end

end A297996.P9995358488052336871

namespace A297996

/-- `1+a(n-2)` -/
def P9995358488052336871.Spec : Prop :=
  ∀ n, (P9995358488052336871.a n : ℤ) = A297996 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9995358488052336871.correct : P9995358488052336871.Spec := by
  sequence_tactic Tactics.keepers_merged [A297996] [A297996.P9995358488052336871.a, A297996.P16575959188100683387.a] []

end A297996

/-! ## A297996.P16364020657148604339

`4-(a(n-1)-n)` with `a(0)=2, a(1)=3, a(2)=5`
-/

namespace A297996.P16364020657148604339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 5] fun n a =>
  4 - (a (n - 1) - (n : ℤ))

end

end A297996.P16364020657148604339

namespace A297996

/-- `4-(a(n-1)-n)` -/
def P16364020657148604339.Spec : Prop :=
  ∀ n, P16364020657148604339.a n = A297996 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16364020657148604339.correct : P16364020657148604339.Spec := by
  sequence_tactic Tactics.keepers_merged [A297996] [A297996.P16364020657148604339.a, A297996.P16575959188100683387.a] []

end A297996

/-! ## A297996.P16250194361965655017

`A020725(a(n-2))` with `a(0)=2, a(1)=3, a(2)=5, a(3)=2`
-/

namespace A297996.P16250194361965655017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 5, 2] fun n a =>
  A020725 (a (n - 2)).toNat

end

end A297996.P16250194361965655017

namespace A297996

/-- `A020725(a(n-2))` -/
def P16250194361965655017.Spec : Prop :=
  ∀ n, P16250194361965655017.a n = A297996 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16250194361965655017.correct : P16250194361965655017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A297996] [A297996.P16250194361965655017.a, A297996.P16575959188100683387.a] [A020725, A020725.P9662279067013051637.a]

end A297996

/-! ## A297996.P12195401256087587355

`A114112(n+1)+A008619(A114112(n+1))-n`
-/

namespace A297996.P12195401256087587355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114112 (n + 1) + (A008619 (A114112 (n + 1)).toNat - (n : ℤ))

end

end A297996.P12195401256087587355

namespace A297996

/-- `A114112(n+1)+A008619(A114112(n+1))-n` -/
def P12195401256087587355.Spec : Prop :=
  ∀ n, P12195401256087587355.a n = A297996 (n + 1)

end A297996

/-! ## A297996.P7533922342148020519

`A008619(n)+Δ[A030123(n)]%4`
-/

namespace A297996.P7533922342148020519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n + Int.tmod (f1 (n + 1) - f1 n) 4

end

end A297996.P7533922342148020519

namespace A297996

/-- `A008619(n)+Δ[A030123(n)]%4` -/
def P7533922342148020519.Spec : Prop :=
  ∀ n, P7533922342148020519.a n = A297996 (n + 1)

end A297996

/-! ## A297996.P1803709747449657722

`A004526(A040019(n-char[1])+n+1)`
-/

namespace A297996.P1803709747449657722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A040019 (n - (if ∃ j, f1 j = n then 1 else 0)) + (n + 1 : ℤ)).toNat

end

end A297996.P1803709747449657722

namespace A297996

/-- `A004526(A040019(n-char[1])+n+1)` -/
def P1803709747449657722.Spec : Prop :=
  ∀ n, P1803709747449657722.a n = A297996 (n + 1)

end A297996

/-! ## A297996.P225752177728614891

`val(A029745(n+1), 2)+2`
-/

namespace A297996.P225752177728614891
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A029745 (n + 1)).toNat 2 + 2

end

end A297996.P225752177728614891

namespace A297996

/-- `val(A029745(n+1), 2)+2` -/
def P225752177728614891.Spec : Prop :=
  ∀ n, (P225752177728614891.a n : ℤ) = A297996 (n + 1)

end A297996

/-! ## A297996.P8206772497534337633

`A209279(∑[n+1]+4)+1`
-/

namespace A297996.P8206772497534337633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209279 (∑ j ∈ Finset.range (n + 1), f1 j + 4) + 1

end

end A297996.P8206772497534337633

namespace A297996

/-- `A209279(∑[n+1]+4)+1` -/
def P8206772497534337633.Spec : Prop :=
  ∀ n, P8206772497534337633.a n = A297996 (n + 1)

end A297996

/-! ## A297996.P487466813391010761

`A088226(n²+5+n)+2`
-/

namespace A297996.P487466813391010761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088226 (n ^ 2 + 5 + n) + 2

end

end A297996.P487466813391010761

namespace A297996

/-- `A088226(n²+5+n)+2` -/
def P487466813391010761.Spec : Prop :=
  ∀ n, P487466813391010761.a n = A297996 (n + 1)

end A297996

/-!
# A297997: Solution (b(n)) of the near-complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + n, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, and (b(n)) is the increasing sequence of positive integers not in (a(n)). See Comments.

The programs for A297997, there is no canonical definition to state claims against.
-/

/-! ## A297997.P9712605666168139264

`comp[A297826(n)-1]+1`
-/

namespace A297997.P9712605666168139264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A297997.P9712605666168139264

/-! ## A297997.P4338718327354981014

`A297828(n)+a(n-1)` with `a(0)=3`
-/

namespace A297997.P4338718327354981014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A297828 n + a (n - 1)

end

end A297997.P4338718327354981014

/-! ## A297997.P6049570063358079950

`A298110(1+n)-1`
-/

namespace A297997.P6049570063358079950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298110 (1 + n) - 1

end

end A297997.P6049570063358079950

/-! ## A297997.P5048037128590334451

`Δ[∑[A298110(n)]-n]`
-/

namespace A297997.P5048037128590334451
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298110 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A297997.P5048037128590334451

/-! ## A297997.P7528460431579618355

`Δ[A024000(n)+∑[A298110(n)]]`
-/

namespace A297997.P7528460431579618355
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298110 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A297997.P7528460431579618355

/-! ## A297997.P7013022800949954636

`A023443(A298110(n+1))`
-/

namespace A297997.P7013022800949954636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A298110 (n + 1)).toNat

end

end A297997.P7013022800949954636

/-! ## A297997.P15838446900658161198

`eq[char[A297826(n)], A000007(n)]`
-/

namespace A297997.P15838446900658161198
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A297997.P15838446900658161198

/-! ## A297997.P374161874161368839

`record[A298110(A008611(n))-1]`
-/

namespace A297997.P374161874161368839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298110 (A008611 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297997.P374161874161368839

/-! ## A297997.P9171880019003766692

`record[A298110(A008624(n))-1]`
-/

namespace A297997.P9171880019003766692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298110 (A008624 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A297997.P9171880019003766692

/-!
# A297998: Solution of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + floor(5*n/2), where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, and (b(n)) is the increasing sequence of positive integers not in (a(n)). See Comments.

The programs for A297998, there is no canonical definition to state claims against.
-/

/-! ## A297998.P5122653498451874869

`A297835(n)+A004216(A000108(n))`
-/

namespace A297998.P5122653498451874869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297835 n + A004216 (A000108 n).toNat

end

end A297998.P5122653498451874869

/-! ## A297998.P3929016426291864015

`A297835(n)+A004216(A045723(n))`
-/

namespace A297998.P3929016426291864015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297835 n + A004216 (A045723 n).toNat

end

end A297998.P3929016426291864015

/-! ## A297998.P18122622312860758823

`A356522(n+1)+A113473(A000110(n))`
-/

namespace A297998.P18122622312860758823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356522 (n + 1) + A113473 (A000110 n).toNat

end

end A297998.P18122622312860758823

/-!
# A297999: Solution (a(n)) of the near-complementary equation a(n) = a(1)*b(n) - a(0)*b(n-1) + n, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, , b(2) = 5, and (b(n)) is the increasing sequence of positive integers not in (a(n)). See Comments.

The programs for A297999, there is no canonical definition to state claims against.
-/

/-! ## A297999.P14972306201034266463

`A297827(n)+a(n-1)` with `a(0)=1, a(1)=2, a(2)=8`
-/

namespace A297999.P14972306201034266463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 8] fun n a =>
  A297827 n + a (n - 1)

end

end A297999.P14972306201034266463

/-! ## A297999.P12010504670110586025

`A297826(n)+A157928(n)`
-/

namespace A297999.P12010504670110586025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + A157928 n

end

end A297999.P12010504670110586025

/-! ## A297999.P3742712550602534613

`A297826(n)+A091247(2*n)`
-/

namespace A297999.P3742712550602534613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + A091247 (2 * n)

end

end A297999.P3742712550602534613

/-! ## A297999.P9834876770955655940

`C(A297826(n), A141044(n))+1`
-/

namespace A297999.P9834876770955655940
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A297826 n).toNat (A141044 n).toNat + 1

end

end A297999.P9834876770955655940

/-! ## A297999.P17266446825548963028

`A297826(n)+1-A019590(n+1)`
-/

namespace A297999.P17266446825548963028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + (1 - A019590 (n + 1))

end

end A297999.P17266446825548963028

/-! ## A297999.P2599528886200739337

`A297826(n)+char[A351040(2*n+3)]`
-/

namespace A297999.P2599528886200739337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351040 (2 * n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A297999.P2599528886200739337

/-! ## A297999.P2320672528170263834

`A297826(n)+A298000(n)-A297830(n)`
-/

namespace A297999.P2320672528170263834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + (A298000 n - A297830 n)

end

end A297999.P2320672528170263834

/-! ## A297999.P18435270696876812056

`A297826(n)+A298001(n)-A297836(n)`
-/

namespace A297999.P18435270696876812056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + (A298001 n - A297836 n)

end

end A297999.P18435270696876812056

/-! ## A297999.P449393693784827220

`A297826(n)+A298002(n)-A297837(n)`
-/

namespace A297999.P449393693784827220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + (A298002 n - A297837 n)

end

end A297999.P449393693784827220

/-! ## A297999.P12292218941210891955

`A326178(A297826(n)-n)+n`
-/

namespace A297999.P12292218941210891955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (A297826 n - (n : ℤ)).toNat + (n : ℤ)

end

end A297999.P12292218941210891955

/-! ## A297999.P2816823923280334806

`A326178(A297826(n))`
-/

namespace A297999.P2816823923280334806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (A297826 n).toNat

end

end A297999.P2816823923280334806

/-! ## A297999.P16694267654307458503

`A297826(n)+A185117(3*n+2)`
-/

namespace A297999.P16694267654307458503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + A185117 (3 * n + 2)

end

end A297999.P16694267654307458503

/-! ## A297999.P12143590029016486768

`A297826(n)+A115360(A040976(n+1)+3)`
-/

namespace A297999.P12143590029016486768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297826 n + A115360 (A040976 (n + 1) + 3).toNat

end

end A297999.P12143590029016486768

