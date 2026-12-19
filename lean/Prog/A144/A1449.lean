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
import Seq.B000.C016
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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C051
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
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A144900: Expansion of x/((1-x-x^3)*(1-x)^6).

The programs for A144900, the canonical program `A144900.P11823230468701143234` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144900 has offset 0).

The definition of A144900 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x/(1-7x+21x^2-36x^3+41x^4-36x^5+27x^6-16x^7+6x^8-x^9))` (program `A144900.P11823230468701143234`, by `A144900.P11823230468701143234.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A144900.P11823230468701143234

`ogf(x/(1-7x+21x^2-36x^3+41x^4-36x^5+27x^6-16x^7+6x^8-x^9))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144900

/-- `ogf(x/(1-7x+21x^2-36x^3+41x^4-36x^5+27x^6-16x^7+6x^8-x^9))` -/
def P11823230468701143234.Spec : Prop :=
  ∀ n, P11823230468701143234.a n = A144900 n

theorem P11823230468701143234.correct : P11823230468701143234.Spec := by
  intro n
  simp only [A144900]

end A144900

/-! ## A144900.P8819417657097263679

`∑{#}[floor((n+5)/3), C(n-2*#+5, #+6)]`
-/

namespace A144900.P8819417657097263679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 5 : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (2 * k : ℤ) + 5).toNat (k + 6)

end

end A144900.P8819417657097263679

namespace A144900

/-- `∑{#}[floor((n+5)/3), C(n-2*#+5, #+6)]` -/
def P8819417657097263679.Spec : Prop :=
  ∀ n, (P8819417657097263679.a n : ℤ) = A144900 n

end A144900

/-! ## A144900.P11055252008312554031

`∑[∑[∑[∑[a(n-1)+a(n-3)+n]]]]` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A144900.P11055252008312554031
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n f4 =>
  f4 (n - 1) + (f4 (n - 3) + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144900.P11055252008312554031

namespace A144900

/-- `∑[∑[∑[∑[a(n-1)+a(n-3)+n]]]]` -/
def P11055252008312554031.Spec : Prop :=
  ∀ n, (P11055252008312554031.a n : ℤ) = A144900 n

end A144900

/-! ## A144900.P5148531913159911628

`∑[A144899(n)]`
-/

namespace A144900.P5148531913159911628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144899 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144900.P5148531913159911628

namespace A144900

/-- `∑[A144899(n)]` -/
def P5148531913159911628.Spec : Prop :=
  ∀ n, P5148531913159911628.a n = A144900 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5148531913159911628.correct : P5148531913159911628.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144900, Nat.add_sub_cancel, A144900.P5148531913159911628.f1, A144900.P5148531913159911628.a, A144900.P11823230468701143234.a, A144899, A144899.P14618242848504533038.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1] [1, -7, 21, -36, 41, -36, 27, -16, 6, -1] [1] [1, -7, 21, -36, 41, -36, 27, -16, 6, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1] [1, -6, 15, -21, 20, -16, 11, -5, 1] [1] [1, -6, 15, -21, 20, -16, 11, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A144900

/-! ## A144900.P545717999040701834

`∑[∑[A144898(n)]]`
-/

namespace A144900.P545717999040701834
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144898 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144900.P545717999040701834

namespace A144900

/-- `∑[∑[A144898(n)]]` -/
def P545717999040701834.Spec : Prop :=
  ∀ n, P545717999040701834.a n = A144900 n

end A144900

/-! ## A144900.P12451810228425865239

`∑[∑[∑[A226405(n)]]]`
-/

namespace A144900.P12451810228425865239
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226405 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144900.P12451810228425865239

namespace A144900

/-- `∑[∑[∑[A226405(n)]]]` -/
def P12451810228425865239.Spec : Prop :=
  ∀ n, P12451810228425865239.a n = A144900 n

end A144900

/-! ## A144900.P18124911716788786335

`Δ[A144901(n-char[A038722(n+1)])]`
-/

namespace A144900.P18124911716788786335
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144901 (n - (if ∃ j, f2 j = (n : ℤ) then 1 else 0))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144900.P18124911716788786335

namespace A144900

/-- `Δ[A144901(n-char[A038722(n+1)])]` -/
def P18124911716788786335.Spec : Prop :=
  ∀ n, P18124911716788786335.a n = A144900 n

end A144900

/-! ## A144900.P4871019196295143887

`A144901(n+1)-(A144901(n)+A144899(n+1))`
-/

namespace A144900.P4871019196295143887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144901 (n + 1) - (A144901 n + A144899 (n + 1))

end

end A144900.P4871019196295143887

namespace A144900

/-- `A144901(n+1)-(A144901(n)+A144899(n+1))` -/
def P4871019196295143887.Spec : Prop :=
  ∀ n, P4871019196295143887.a n = A144900 n

end A144900

/-!
# A144901: Expansion of x/((1-x-x^3)*(1-x)^7).

The programs for A144901, the canonical program `A144901.P5232981015246790614` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144901 has offset 0).

The definition of A144901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x/(1-8x+28x^2-57x^3+77x^4-77x^5+63x^6-43x^7+22x^8-7x^9+x^10))` (program `A144901.P5232981015246790614`, by `A144901.P5232981015246790614.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A144901.P5232981015246790614

`ogf(x/(1-8x+28x^2-57x^3+77x^4-77x^5+63x^6-43x^7+22x^8-7x^9+x^10))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144901

/-- `ogf(x/(1-8x+28x^2-57x^3+77x^4-77x^5+63x^6-43x^7+22x^8-7x^9+x^10))` -/
def P5232981015246790614.Spec : Prop :=
  ∀ n, P5232981015246790614.a n = A144901 n

theorem P5232981015246790614.correct : P5232981015246790614.Spec := by
  intro n
  simp only [A144901]

end A144901

/-! ## A144901.P7061463402084518199

`∑{#}[floor((n+6)/3), C(n-2*#+6, #+7)]`
-/

namespace A144901.P7061463402084518199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 6 : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (2 * k : ℤ) + 6).toNat (k + 7)

end

end A144901.P7061463402084518199

namespace A144901

/-- `∑{#}[floor((n+6)/3), C(n-2*#+6, #+7)]` -/
def P7061463402084518199.Spec : Prop :=
  ∀ n, (P7061463402084518199.a n : ℤ) = A144901 n

end A144901

/-! ## A144901.P207161123667045027

`∑[A144900(n)]`
-/

namespace A144901.P207161123667045027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144900 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144901.P207161123667045027

namespace A144901

/-- `∑[A144900(n)]` -/
def P207161123667045027.Spec : Prop :=
  ∀ n, P207161123667045027.a n = A144901 n

/-- Found by the tactic `common_recurrence`. -/
theorem P207161123667045027.correct : P207161123667045027.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144901, Nat.add_sub_cancel, A144901.P207161123667045027.f1, A144901.P207161123667045027.a, A144901.P5232981015246790614.a, A144900, A144900.P11823230468701143234.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 1] [1, -8, 28, -57, 77, -77, 63, -43, 22, -7, 1] [1] [1, -8, 28, -57, 77, -77, 63, -43, 22, -7, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 1] [1, -7, 21, -36, 41, -36, 27, -16, 6, -1] [1] [1, -7, 21, -36, 41, -36, 27, -16, 6, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A144901

/-! ## A144901.P16760047334677958507

`∑[∑[A144899(n)]]`
-/

namespace A144901.P16760047334677958507
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144899 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144901.P16760047334677958507

namespace A144901

/-- `∑[∑[A144899(n)]]` -/
def P16760047334677958507.Spec : Prop :=
  ∀ n, P16760047334677958507.a n = A144901 n

end A144901

/-! ## A144901.P6374454083591645264

`∑[∑[∑[A144898(n)]]]`
-/

namespace A144901.P6374454083591645264
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144898 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144901.P6374454083591645264

namespace A144901

/-- `∑[∑[∑[A144898(n)]]]` -/
def P6374454083591645264.Spec : Prop :=
  ∀ n, P6374454083591645264.a n = A144901 n

end A144901

/-! ## A144901.P17853786454044232842

`∑[∑[∑[∑[A226405(n)]]]]`
-/

namespace A144901.P17853786454044232842
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226405 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144901.P17853786454044232842

namespace A144901

/-- `∑[∑[∑[∑[A226405(n)]]]]` -/
def P17853786454044232842.Spec : Prop :=
  ∀ n, P17853786454044232842.a n = A144901 n

end A144901

/-! ## A144901.P1795201738763989315

`Δ[A144902(n-and(1, A003817(n)))]`
-/

namespace A144901.P1795201738763989315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144902 ((n : ℤ) - Int.land 1 (A003817 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144901.P1795201738763989315

namespace A144901

/-- `Δ[A144902(n-and(1, A003817(n)))]` -/
def P1795201738763989315.Spec : Prop :=
  ∀ n, P1795201738763989315.a n = A144901 n

end A144901

/-! ## A144901.P7184633927932642519

`Δ[A144902(A008486(n)-(2*n+1))]`
-/

namespace A144901.P7184633927932642519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144902 (A008486 n - (2 * n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144901.P7184633927932642519

namespace A144901

/-- `Δ[A144902(A008486(n)-(2*n+1))]` -/
def P7184633927932642519.Spec : Prop :=
  ∀ n, P7184633927932642519.a n = A144901 n

end A144901

/-! ## A144901.P3205527270928166640

`A144902(n+1)-(A144902(n)+A144900(n+1))`
-/

namespace A144901.P3205527270928166640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144902 (n + 1) - (A144902 n + A144900 (n + 1))

end

end A144901.P3205527270928166640

namespace A144901

/-- `A144902(n+1)-(A144902(n)+A144900(n+1))` -/
def P3205527270928166640.Spec : Prop :=
  ∀ n, P3205527270928166640.a n = A144901 n

end A144901

/-!
# A144902: Expansion of x/((1-x-x^3)*(1-x)^8).

The programs for A144902, the canonical program `A144902.P14586155023183081952` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144902 has offset 0).

The definition of A144902 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x/(1-9x+36x^2-85x^3+134x^4-154x^5+140x^6-106x^7+65x^8-29x^9+8x^10-x^11))` (program `A144902.P14586155023183081952`, by `A144902.P14586155023183081952.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A144902.P14586155023183081952

`ogf(x/(1-9x+36x^2-85x^3+134x^4-154x^5+140x^6-106x^7+65x^8-29x^9+8x^10-x^11))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144902

/-- `ogf(x/(1-9x+36x^2-85x^3+134x^4-154x^5+140x^6-106x^7+65x^8-29x^9+8x^10-x^11))` -/
def P14586155023183081952.Spec : Prop :=
  ∀ n, P14586155023183081952.a n = A144902 n

theorem P14586155023183081952.correct : P14586155023183081952.Spec := by
  intro n
  simp only [A144902]

end A144902

/-! ## A144902.P11175303008350569767

`∑{#}[floor((n+7)/3), C(n-2*#+7, #+8)]`
-/

namespace A144902.P11175303008350569767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 7 : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (2 * k : ℤ) + 7).toNat (k + 8)

end

end A144902.P11175303008350569767

namespace A144902

/-- `∑{#}[floor((n+7)/3), C(n-2*#+7, #+8)]` -/
def P11175303008350569767.Spec : Prop :=
  ∀ n, (P11175303008350569767.a n : ℤ) = A144902 n

end A144902

/-! ## A144902.P12756376953467273990

`∑[A144901(n)]`
-/

namespace A144902.P12756376953467273990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144901 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144902.P12756376953467273990

namespace A144902

/-- `∑[A144901(n)]` -/
def P12756376953467273990.Spec : Prop :=
  ∀ n, P12756376953467273990.a n = A144902 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12756376953467273990.correct : P12756376953467273990.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144902, Nat.add_sub_cancel, A144902.P12756376953467273990.f1, A144902.P12756376953467273990.a, A144902.P14586155023183081952.a, A144901, A144901.P5232981015246790614.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 1] [1, -9, 36, -85, 134, -154, 140, -106, 65, -29, 8, -1] [1] [1, -9, 36, -85, 134, -154, 140, -106, 65, -29, 8, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 1] [1, -8, 28, -57, 77, -77, 63, -43, 22, -7, 1] [1] [1, -8, 28, -57, 77, -77, 63, -43, 22, -7, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A144902

/-! ## A144902.P16787882016674288077

`∑[∑[A144900(n)]]`
-/

namespace A144902.P16787882016674288077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144900 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144902.P16787882016674288077

namespace A144902

/-- `∑[∑[A144900(n)]]` -/
def P16787882016674288077.Spec : Prop :=
  ∀ n, P16787882016674288077.a n = A144902 n

end A144902

/-! ## A144902.P14417171416285901717

`∑[∑[∑[A144899(n)]]]`
-/

namespace A144902.P14417171416285901717
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144899 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144902.P14417171416285901717

namespace A144902

/-- `∑[∑[∑[A144899(n)]]]` -/
def P14417171416285901717.Spec : Prop :=
  ∀ n, P14417171416285901717.a n = A144902 n

end A144902

/-! ## A144902.P647022194065109540

`∑[∑[∑[∑[∑[A226405(n)]]]]]`
-/

namespace A144902.P647022194065109540
noncomputable section

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226405 n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144902.P647022194065109540

namespace A144902

/-- `∑[∑[∑[∑[∑[A226405(n)]]]]]` -/
def P647022194065109540.Spec : Prop :=
  ∀ n, P647022194065109540.a n = A144902 n

end A144902

/-! ## A144902.P1737171236986532992

`A144903(A000217(n+10)-10)`
-/

namespace A144902.P1737171236986532992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144903 (A000217 (n + 10) - 10).toNat

end

end A144902.P1737171236986532992

namespace A144902

/-- `A144903(A000217(n+10)-10)` -/
def P1737171236986532992.Spec : Prop :=
  ∀ n, P1737171236986532992.a n = A144902 n

end A144902

/-!
# A144903: Square array A(n,k), n>=0, k>=0, read by antidiagonals, where column k is the expansion of x/((1-x-x^3)*(1-x)^(k-1)).

The programs for A144903, there is no canonical definition to state claims against.
-/

/-! ## A144903.P2862629023693006621

`A145153(n)+A048994(A348221(n))`
-/

namespace A144903.P2862629023693006621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145153 n + A048994 (A348221 n).toNat

end

end A144903.P2862629023693006621

/-! ## A144903.P3293545068514008457

`A025459(A151949(n))+A025459(A295390(n)+4)`
-/

namespace A144903.P3293545068514008457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 (A151949 n).toNat + A025459 (A295390 n + 4).toNat

end

end A144903.P3293545068514008457

/-! ## A144903.P516869240301175003

`A025459(A295390(n)+4)+A025459(A348221(n))`
-/

namespace A144903.P516869240301175003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 (A295390 n + 4).toNat + A025459 (A348221 n).toNat

end

end A144903.P516869240301175003

/-! ## A144903.P17497733781521742583

`A025459(A245093(n+1))+A025459(A295390(n)+4)`
-/

namespace A144903.P17497733781521742583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 (A245093 (n + 1)).toNat + A025459 (A295390 n + 4).toNat

end

end A144903.P17497733781521742583

/-!
# A144904: Coefficient of x^n in expansion of x/((1-x-x^3)*(1-x)^(n-1)), also diagonal of A144903.

The programs for A144904, the canonical program `A144904.P5386162520927271620` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144904 has offset 0).

The definition of A144904 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144904.P5386162520927271620

`∑{#}[floor((n-1)/3), C(2*n-2*#-2, n+#-1)]`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144904

/-- `∑{#}[floor((n-1)/3), C(2*n-2*#-2, n+#-1)]` -/
def P5386162520927271620.Spec : Prop :=
  ∀ n, (P5386162520927271620.a n : ℤ) = A144904 n

theorem P5386162520927271620.correct : P5386162520927271620.Spec := by
  intro n
  simp only [A144904]

end A144904

/-! ## A144904.P10489824568192934287

`A144903(∑[4*n])`
-/

namespace A144904.P10489824568192934287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144903 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A144904.P10489824568192934287

namespace A144904

/-- `A144903(∑[4*n])` -/
def P10489824568192934287.Spec : Prop :=
  ∀ n, P10489824568192934287.a n = A144904 n

end A144904

/-! ## A144904.P11244455196875818325

`record[A144903(n*A328399(n))]`
-/

namespace A144904.P11244455196875818325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144903 ((n : ℤ) * A328399 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144904.P11244455196875818325

namespace A144904

/-- `record[A144903(n*A328399(n))]` -/
def P11244455196875818325.Spec : Prop :=
  ∀ n, P11244455196875818325.a n = A144904 n

end A144904

/-! ## A144904.P5582539398190345903

`record[A144903(n*A157271(n+1))]`
-/

namespace A144904.P5582539398190345903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144903 ((n : ℤ) * A157271 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144904.P5582539398190345903

namespace A144904

/-- `record[A144903(n*A157271(n+1))]` -/
def P5582539398190345903.Spec : Prop :=
  ∀ n, P5582539398190345903.a n = A144904 n

end A144904

/-!
# A144905: a(0) = 1; thereafter a(n) = A105749(n)/n.

The programs for A144905, there is no canonical definition to state claims against.
-/

/-! ## A144905.P6019780771698775591

`abs(1-n)!*A001515(n)`
-/

namespace A144905.P6019780771698775591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial |1 - (n : ℤ)|.toNat : ℤ) * A001515 n

end

end A144905.P6019780771698775591

/-! ## A144905.P15043010184852285776

`A105749(n)/A028310(n)`
-/

namespace A144905.P15043010184852285776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105749 n : ℚ) / (A028310 n : ℚ)

end

end A144905.P15043010184852285776

/-! ## A144905.P9597665848092317376

`A105749(n)/(A000007(n)+n)`
-/

namespace A144905.P9597665848092317376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105749 n : ℚ) / (A000007 n + (n : ℤ) : ℚ)

end

end A144905.P9597665848092317376

/-! ## A144905.P10641178728406368414

`A105749(n)/A000005(A011782(n))`
-/

namespace A144905.P10641178728406368414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105749 n : ℚ) / (A000005 (A011782 n).toNat : ℚ)

end

end A144905.P10641178728406368414

/-! ## A144905.P13015767823636036232

`A105749(n)/A134478(A000217(n))`
-/

namespace A144905.P13015767823636036232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105749 n : ℚ) / (A134478 (A000217 n).toNat : ℚ)

end

end A144905.P13015767823636036232

/-!
# A144906: a(0) = 1; thereafter a(n) = A144422(n)/n.

The programs for A144906, there is no canonical definition to state claims against.
-/

/-! ## A144906.P3496853865602885909

`A144422(n)/C(n, floor(atan(n)))`
-/

namespace A144906.P3496853865602885909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144422 n : ℚ) / (Nat.choose n ⌊Real.arctan (n : ℝ)⌋.toNat : ℚ)

end

end A144906.P3496853865602885909

/-! ## A144906.P10035087912000009813

`A144422(n)/A028310(n)`
-/

namespace A144906.P10035087912000009813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144422 n : ℚ) / (A028310 n : ℚ)

end

end A144906.P10035087912000009813

/-! ## A144906.P15538688033262535301

`A144422(n)/A123108(2*n)`
-/

namespace A144906.P15538688033262535301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144422 n : ℚ) / (A123108 (2 * n) : ℚ)

end

end A144906.P15538688033262535301

/-! ## A144906.P10896400958290124605

`A144422(n)/(A000007(n)+n)`
-/

namespace A144906.P10896400958290124605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144422 n : ℚ) / (A000007 n + (n : ℤ) : ℚ)

end

end A144906.P10896400958290124605

/-!
# A144907: a(n) = 1 if n is prime, 2 * rad(n) if four divides n and rad(n) otherwise.

The programs for A144907, the canonical program `A144907.P1234744446401686961` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144907 has offset 1).

The definition of A144907 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A144907.P12688209149669622566

`Δ[n+floor((n+4)/4)]*∏{p}[∏{p}[n+1, #%n], #]`
-/

namespace A144907.P12688209149669622566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ⌊(n + 4 : ℚ) / 4⌋

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p % n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ)

end

end A144907.P12688209149669622566

namespace A144907

/-- `Δ[n+floor((n+4)/4)]*∏{p}[∏{p}[n+1, #%n], #]` -/
def P12688209149669622566.Spec : Prop :=
  ∀ n, P12688209149669622566.a n = A144907 (n + 1)

end A144907

/-! ## A144907.P1610265951982987676

`∏{p}[∏{p}[n+1, #%n], #]*A333749(2^val(n+1, 2))`
-/

namespace A144907.P1610265951982987676
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p % n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) * A333749 (2 ^ SequenceMachineLib.valuation (n + 1) 2)

end

end A144907.P1610265951982987676

namespace A144907

/-- `∏{p}[∏{p}[n+1, #%n], #]*A333749(2^val(n+1, 2))` -/
def P1610265951982987676.Spec : Prop :=
  ∀ n, P1610265951982987676.a n = A144907 (n + 1)

end A144907

/-! ## A144907.P1234744446401686961

`A177704(n)*A334085(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A144907

/-- `A177704(n)*A334085(n+1)` -/
def P1234744446401686961.Spec : Prop :=
  ∀ n, P1234744446401686961.a n = A144907 (n + 1)

theorem P1234744446401686961.correct : P1234744446401686961.Spec := by
  intro n
  simp only [A144907, Nat.add_sub_cancel]

end A144907

/-! ## A144907.P17617821755369701341

`gcd(2*A144845(n), A005451(n+1))`
-/

namespace A144907.P17617821755369701341
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A144845 n) (A005451 (n + 1))

end

end A144907.P17617821755369701341

namespace A144907

/-- `gcd(2*A144845(n), A005451(n+1))` -/
def P17617821755369701341.Spec : Prop :=
  ∀ n, (P17617821755369701341.a n : ℤ) = A144907 (n + 1)

end A144907

/-! ## A144907.P10211381755377455535

`gcd(2, A160953(n+1))*A334085(n+1)`
-/

namespace A144907.P10211381755377455535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A160953 (n + 1)) : ℤ) * A334085 (n + 1)

end

end A144907.P10211381755377455535

namespace A144907

/-- `gcd(2, A160953(n+1))*A334085(n+1)` -/
def P10211381755377455535.Spec : Prop :=
  ∀ n, P10211381755377455535.a n = A144907 (n + 1)

end A144907

/-! ## A144907.P12474942328593244331

`(Δ[A008621(n)]+1)*A334085(n+1)`
-/

namespace A144907.P12474942328593244331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1) * A334085 (n + 1)

end

end A144907.P12474942328593244331

namespace A144907

/-- `(Δ[A008621(n)]+1)*A334085(n+1)` -/
def P12474942328593244331.Spec : Prop :=
  ∀ n, P12474942328593244331.a n = A144907 (n + 1)

end A144907

/-! ## A144907.P2957221159702921418

`A000925(Δ[A008621(n)])*A334085(n+1)`
-/

namespace A144907.P2957221159702921418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (f1 (n + 1) - f1 n).toNat * A334085 (n + 1)

end

end A144907.P2957221159702921418

namespace A144907

/-- `A000925(Δ[A008621(n)])*A334085(n+1)` -/
def P2957221159702921418.Spec : Prop :=
  ∀ n, P2957221159702921418.a n = A144907 (n + 1)

end A144907

/-! ## A144907.P10620125026625787081

`A149868(Δ[A008621(n)])*A334085(n+1)`
-/

namespace A144907.P10620125026625787081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A149868 (f1 (n + 1) - f1 n).toNat * A334085 (n + 1)

end

end A144907.P10620125026625787081

namespace A144907

/-- `A149868(Δ[A008621(n)])*A334085(n+1)` -/
def P10620125026625787081.Spec : Prop :=
  ∀ n, P10620125026625787081.a n = A144907 (n + 1)

end A144907

/-! ## A144907.P153441925975423688

`gcd(n+1, A034386(n+1)+A034386(n))`
-/

namespace A144907.P153441925975423688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A034386 (n + 1) + A034386 n)

end

end A144907.P153441925975423688

namespace A144907

/-- `gcd(n+1, A034386(n+1)+A034386(n))` -/
def P153441925975423688.Spec : Prop :=
  ∀ n, (P153441925975423688.a n : ℤ) = A144907 (n + 1)

end A144907

/-!
# A144908: Composite numbers n such that sqrt(n) > A144907(n) and absolute normalized digital mean |dm(b, n) * 2 / (b - 1)| decreases for b in [2, k] for some k > 2.

The programs for A144908, there is no canonical definition to state claims against.
-/

/-! ## A144908.P4711437325664097965

`∩[A144862(n+1), A166935(n+1)]`
-/

namespace A144908.P4711437325664097965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144862 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166935 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144908.P4711437325664097965

/-!
# A144911: Triangle read by rows: rad(n) along left edge (n, 1) and core(n) along right edge (n, n), with (n, k) = core((n - 1, k - 1) + (n - 1, k)) for 1 < k < n when n > 2.

The programs for A144911, there is no canonical definition to state claims against.
-/

/-! ## A144911.P9399317621892676776

`gcd(A072000(A111820(n)), A144909(n+1))`
-/

namespace A144911.P9399317621892676776
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072000 (A111820 n).toNat) (A144909 (n + 1))

end

end A144911.P9399317621892676776

/-! ## A144911.P3308802568175668154

`gcd(A087458(n+1), A313289(A001045(n)))`
-/

namespace A144911.P3308802568175668154
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A087458 (n + 1)) (A313289 (A001045 n).toNat)

end

end A144911.P3308802568175668154

/-! ## A144911.P2035418545739438069

`A374757(A327906(3*n+1)+A065120(n))`
-/

namespace A144911.P2035418545739438069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374757 (A327906 (3 * n + 1) + A065120 n).toNat

end

end A144911.P2035418545739438069

/-! ## A144911.P11808165832807643123

`gcd(A085578(n+1), A141214(A026410(n+1)))`
-/

namespace A144911.P11808165832807643123
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A085578 (n + 1)) (A141214 (A026410 (n + 1)).toNat)

end

end A144911.P11808165832807643123

/-!
# A144913: Integers which are the product of even powers of primes up to 13.

The programs for A144913, there is no canonical definition to state claims against.
-/

/-! ## A144913.P4264436806013493782

`A080197(n+2)²`
-/

namespace A144913.P4264436806013493782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 2) ^ 2

end

end A144913.P4264436806013493782

/-! ## A144913.P3421022638818370382

`A080197(2+n)^2`
-/

namespace A144913.P3421022638818370382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (2 + n) ^ 2

end

end A144913.P3421022638818370382

/-! ## A144913.P6750720300836501553

`(A080196(2+n)/13)²`
-/

namespace A144913.P6750720300836501553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A080196 (2 + n) : ℚ) / 13) ^ 2

end

end A144913.P6750720300836501553

/-! ## A144913.P16626990721513752124

`A080197(n+2)*A080197((n+1)%A000124(n+1)+1)`
-/

namespace A144913.P16626990721513752124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 2) * A080197 (Int.tmod (n + 1 : ℤ) (A000124 (n + 1)) + 1).toNat

end

end A144913.P16626990721513752124

/-! ## A144913.P16467014630959736705

`∩[A080681(n+2), A160543(n+2)]²`
-/

namespace A144913.P16467014630959736705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080681 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160543 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A144913.P16467014630959736705

/-! ## A144913.P9003108934231495087

`A000290(A080197(n+1)+Δ[A080197(n+1)])`
-/

namespace A144913.P9003108934231495087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A080197 (n + 1) + (f1 (n + 1) - f1 n)).toNat

end

end A144913.P9003108934231495087

/-! ## A144913.P17343362132656364225

`A052126(A080196(n+2))²`
-/

namespace A144913.P17343362132656364225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A080196 (n + 2)).toNat ^ 2

end

end A144913.P17343362132656364225

/-! ## A144913.P6368753529866059850

`filter[A080197(n+2), A010052(#)]`
-/

namespace A144913.P6368753529866059850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010052 (f1 j).toNat = 1) n)

end

end A144913.P6368753529866059850

/-! ## A144913.P12502312323337437762

`filter[A174670(n+2), A010052(#)]`
-/

namespace A144913.P12502312323337437762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174670 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010052 (f1 j).toNat = 1) n)

end

end A144913.P12502312323337437762

/-!
# A144915: Trajectory of 16 under iteration of the map k -> A087712(k).

The programs for A144915, there is no canonical definition to state claims against.
-/

/-! ## A144915.P8056369853357328518

`A087712(a(n-1))` with `a(0)=16`
-/

namespace A144915.P8056369853357328518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [16] fun n a =>
  A087712 (a (n - 1)).toNat

end

end A144915.P8056369853357328518

/-!
# A144916: Integers k for which |A144912| attains a new maximal odd value.

The programs for A144916, the canonical program `A144916.P11067115860153143396` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144916 has offset 1).

The definition of A144916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144916.P11067115860153143396

`ogf((4-5x+7x^2+5x^3-3x^4)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144916

/-- `ogf((4-5x+7x^2+5x^3-3x^4)/(1-3x+3x^2-x^3))` -/
def P11067115860153143396.Spec : Prop :=
  ∀ n, P11067115860153143396.a n = A144916 (n + 1)

theorem P11067115860153143396.correct : P11067115860153143396.Spec := by
  intro n
  simp only [A144916, Nat.add_sub_cancel]

end A144916

/-! ## A144916.P9772891007500955570

`(sqrt(a(n-1))+2)²` with `a(0)=4, a(1)=7, a(2)=16`
-/

namespace A144916.P9772891007500955570
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [4, 7, 16] fun n a =>
  (Real.sqrt (a (n - 1)) + 2) ^ 2

end

end A144916.P9772891007500955570

namespace A144916

/-- `(sqrt(a(n-1))+2)²` -/
def P9772891007500955570.Spec : Prop :=
  ∀ n, P9772891007500955570.a n = (A144916 (n + 1) : ℝ)

end A144916

/-! ## A144916.P5873968881910083904

`((2*n)%a(n-1))²` with `a(0)=4, a(1)=7`
-/

namespace A144916.P5873968881910083904
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n a =>
  (2 * n % a (n - 1)) ^ 2

end

end A144916.P5873968881910083904

namespace A144916

/-- `((2*n)%a(n-1))²` -/
def P5873968881910083904.Spec : Prop :=
  ∀ n, (P5873968881910083904.a n : ℤ) = A144916 (n + 1)

end A144916

/-! ## A144916.P15674288520419074943

`record[n^gcd(2, a(n-2))]` with `a(0)=4, a(1)=7`
-/

namespace A144916.P15674288520419074943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n f1 =>
  n ^ Nat.gcd 2 (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144916.P15674288520419074943

namespace A144916

/-- `record[n^gcd(2, a(n-2))]` -/
def P15674288520419074943.Spec : Prop :=
  ∀ n, (P15674288520419074943.a n : ℤ) = A144916 (n + 1)

end A144916

/-! ## A144916.P18075507560941590557

`(2*n)^(2%a(n-1))` with `a(0)=4, a(1)=7`
-/

namespace A144916.P18075507560941590557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n a =>
  (2 * n) ^ (2 % a (n - 1))

end

end A144916.P18075507560941590557

namespace A144916

/-- `(2*n)^(2%a(n-1))` -/
def P18075507560941590557.Spec : Prop :=
  ∀ n, (P18075507560941590557.a n : ℤ) = A144916 (n + 1)

end A144916

/-! ## A144916.P5688908828923725229

`4*n*n%a(n-1)` with `a(0)=4, a(1)=7`
-/

namespace A144916.P5688908828923725229
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n a =>
  4 * (n * (n % a (n - 1)))

end

end A144916.P5688908828923725229

namespace A144916

/-- `4*n*n%a(n-1)` -/
def P5688908828923725229.Spec : Prop :=
  ∀ n, (P5688908828923725229.a n : ℤ) = A144916 (n + 1)

end A144916

/-! ## A144916.P11063190118785969472

`record[((-1)^n*n+4)*n+4]`
-/

namespace A144916.P11063190118785969472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * (n : ℤ) + 4) * (n : ℤ) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144916.P11063190118785969472

namespace A144916

/-- `record[((-1)^n*n+4)*n+4]` -/
def P11063190118785969472.Spec : Prop :=
  ∀ n, P11063190118785969472.a n = A144916 (n + 1)

end A144916

/-! ## A144916.P3374473460233366986

`(2*n)²+(n+2)*C(2, n+1)`
-/

namespace A144916.P3374473460233366986
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2 + (n + 2) * Nat.choose 2 (n + 1)

end

end A144916.P3374473460233366986

namespace A144916

/-- `(2*n)²+(n+2)*C(2, n+1)` -/
def P3374473460233366986.Spec : Prop :=
  ∀ n, (P3374473460233366986.a n : ℤ) = A144916 (n + 1)

end A144916

/-! ## A144916.P17244930214737786479

`(2*n)²+(n+2)*floor(2/(n+1))`
-/

namespace A144916.P17244930214737786479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℤ) + (n + 2 : ℤ) * ⌊2 / (n + 1 : ℚ)⌋

end

end A144916.P17244930214737786479

namespace A144916

/-- `(2*n)²+(n+2)*floor(2/(n+1))` -/
def P17244930214737786479.Spec : Prop :=
  ∀ n, P17244930214737786479.a n = A144916 (n + 1)

end A144916

/-! ## A144916.P4477089014049521913

`A325657(A004278(n+2))`
-/

namespace A144916.P4477089014049521913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325657 (A004278 (n + 2)).toNat

end

end A144916.P4477089014049521913

namespace A144916

/-- `A325657(A004278(n+2))` -/
def P4477089014049521913.Spec : Prop :=
  ∀ n, P4477089014049521913.a n = A144916 (n + 1)

end A144916

/-! ## A144916.P10878296043113343981

`ceil((2*n-(n-2)/A000045(2*n+1))²)`
-/

namespace A144916.P10878296043113343981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 * n : ℚ) - ((n : ℤ) - 2 : ℚ) / (A000045 (2 * n + 1) : ℚ)) ^ 2⌉

end

end A144916.P10878296043113343981

namespace A144916

/-- `ceil((2*n-(n-2)/A000045(2*n+1))²)` -/
def P10878296043113343981.Spec : Prop :=
  ∀ n, P10878296043113343981.a n = A144916 (n + 1)

end A144916

/-! ## A144916.P10219154662142621923

`ceil((2*n-(n-2)/A000108(n+1))²)`
-/

namespace A144916.P10219154662142621923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 * n : ℚ) - ((n : ℤ) - 2 : ℚ) / (A000108 (n + 1) : ℚ)) ^ 2⌉

end

end A144916.P10219154662142621923

namespace A144916

/-- `ceil((2*n-(n-2)/A000108(n+1))²)` -/
def P10219154662142621923.Spec : Prop :=
  ∀ n, P10219154662142621923.a n = A144916 (n + 1)

end A144916

/-! ## A144916.P3499370879196066012

`(2*n)^A020639(A000010(a(n-2)))` with `a(0)=4, a(1)=7`
-/

namespace A144916.P3499370879196066012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4, 7] fun n a =>
  (2 * n : ℚ) ^ (A020639 (A000010 (SequenceMachineLib.roundAway (a (n - 2))).toNat).toNat : ℤ)

end

end A144916.P3499370879196066012

namespace A144916

/-- `(2*n)^A020639(A000010(a(n-2)))` -/
def P3499370879196066012.Spec : Prop :=
  ∀ n, P3499370879196066012.a n = (A144916 (n + 1) : ℚ)

end A144916

/-!
# A144917: a(n) is the maximal odd value attained by A144916(n).

The programs for A144917, there is no canonical definition to state claims against.
-/

/-! ## A144917.P14869526819427964822

`6+a(n-1)` with `a(0)=1, a(1)=3, a(2)=7`
-/

namespace A144917.P14869526819427964822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 7] fun n a =>
  6 + a (n - 1)

end

end A144917.P14869526819427964822

/-!
# A144922: Numbers k such that k*sigma_2(k)/sigma_1(k) is an integer.

The programs for A144922, the canonical program `A144922.P10627848105805684585` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144922 has offset 1).

The definition of A144922 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 570 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A144922.P10627848105805684585

`eq[0, (n+1)%A158275(n+1)]+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A144922

/-- `eq[0, (n+1)%A158275(n+1)]+1` -/
def P10627848105805684585.Spec : Prop :=
  ∀ n, (P10627848105805684585.a n : ℤ) = A144922 (n + 1)

theorem P10627848105805684585.correct : P10627848105805684585.Spec := by
  intro n
  simp only [A144922, Nat.add_sub_cancel]

end A144922

/-!
# A144925: Number of nontrivial divisors of the n-th composite number.

The programs for A144925, the canonical program `A144925.P4715798082617986794` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144925 has offset 1).

The definition of A144925 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A070824, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A144925.P8967556079967313261

`A000005(A002808(n+1))-2`
-/

namespace A144925.P8967556079967313261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A002808 (n + 1)).toNat - 2

end

end A144925.P8967556079967313261

namespace A144925

/-- `A000005(A002808(n+1))-2` -/
def P8967556079967313261.Spec : Prop :=
  ∀ n, P8967556079967313261.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P4715798082617986794

`A070824(A002808(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A144925

/-- `A070824(A002808(n+1))` -/
def P4715798082617986794.Spec : Prop :=
  ∀ n, P4715798082617986794.a n = A144925 (n + 1)

theorem P4715798082617986794.correct : P4715798082617986794.Spec := by
  intro n
  simp only [A144925, Nat.add_sub_cancel]

end A144925

/-! ## A144925.P12312653870762226963

`∏{e}[A002808(1+n), #+1]-2`
-/

namespace A144925.P12312653870762226963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1) : ℕ) : ℤ) - 2

end

end A144925.P12312653870762226963

namespace A144925

/-- `∏{e}[A002808(1+n), #+1]-2` -/
def P12312653870762226963.Spec : Prop :=
  ∀ n, P12312653870762226963.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P3528107817371912600

`∏{e}[A018252(n+2), #+1]-2`
-/

namespace A144925.P3528107817371912600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1) : ℕ) : ℤ) - 2

end

end A144925.P3528107817371912600

namespace A144925

/-- `∏{e}[A018252(n+2), #+1]-2` -/
def P3528107817371912600.Spec : Prop :=
  ∀ n, P3528107817371912600.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P17218000008394777730

`∏{e}[A072668(n+1)+1, #+1]-2`
-/

namespace A144925.P17218000008394777730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1) : ℕ) : ℤ) - 2

end

end A144925.P17218000008394777730

namespace A144925

/-- `∏{e}[A072668(n+1)+1, #+1]-2` -/
def P17218000008394777730.Spec : Prop :=
  ∀ n, P17218000008394777730.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P8643069395544956072

`∏{e}[comp[A008578(n+1)-1]+1, #+1]-2`
-/

namespace A144925.P8643069395544956072
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) - 2

end

end A144925.P8643069395544956072

namespace A144925

/-- `∏{e}[comp[A008578(n+1)-1]+1, #+1]-2` -/
def P8643069395544956072.Spec : Prop :=
  ∀ n, P8643069395544956072.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P3583665852339168035

`A000005(Δ[A053767(n)])-2`
-/

namespace A144925.P3583665852339168035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (f1 (n + 1) - f1 n).toNat - 2

end

end A144925.P3583665852339168035

namespace A144925

/-- `A000005(Δ[A053767(n)])-2` -/
def P3583665852339168035.Spec : Prop :=
  ∀ n, P3583665852339168035.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P11327283099334779270

`A000005(comp[A351078(n)])-2`
-/

namespace A144925.P11327283099334779270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351078 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) - 2

end

end A144925.P11327283099334779270

namespace A144925

/-- `A000005(comp[A351078(n)])-2` -/
def P11327283099334779270.Spec : Prop :=
  ∀ n, P11327283099334779270.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P18231636426214047542

`A000005(A018252(2+n))-2`
-/

namespace A144925.P18231636426214047542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A018252 (2 + n)).toNat - 2

end

end A144925.P18231636426214047542

namespace A144925

/-- `A000005(A018252(2+n))-2` -/
def P18231636426214047542.Spec : Prop :=
  ∀ n, P18231636426214047542.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P18346073694439981605

`A000005(A141468(n+3))-2`
-/

namespace A144925.P18346073694439981605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A141468 (n + 3)).toNat - 2

end

end A144925.P18346073694439981605

namespace A144925

/-- `A000005(A141468(n+3))-2` -/
def P18346073694439981605.Spec : Prop :=
  ∀ n, P18346073694439981605.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P786661896675528255

`A000005(lt[1, A107463(n)])-2`
-/

namespace A144925.P786661896675528255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - 2

end

end A144925.P786661896675528255

namespace A144925

/-- `A000005(lt[1, A107463(n)])-2` -/
def P786661896675528255.Spec : Prop :=
  ∀ n, P786661896675528255.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P18033917048537820251

`A000005(lt[1, A328847(n)])-2`
-/

namespace A144925.P18033917048537820251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328847 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - 2

end

end A144925.P18033917048537820251

namespace A144925

/-- `A000005(lt[1, A328847(n)])-2` -/
def P18033917048537820251.Spec : Prop :=
  ∀ n, P18033917048537820251.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P16826285557420248923

`A000005(A072668(n+1)+1)-2`
-/

namespace A144925.P16826285557420248923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A072668 (n + 1) + 1).toNat - 2

end

end A144925.P16826285557420248923

namespace A144925

/-- `A000005(A072668(n+1)+1)-2` -/
def P16826285557420248923.Spec : Prop :=
  ∀ n, P16826285557420248923.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P10571558662178010287

`A000005(A079696(n+1)-1)-2`
-/

namespace A144925.P10571558662178010287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A079696 (n + 1) - 1).toNat - 2

end

end A144925.P10571558662178010287

namespace A144925

/-- `A000005(A079696(n+1)-1)-2` -/
def P10571558662178010287.Spec : Prop :=
  ∀ n, P10571558662178010287.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P3318446321508750299

`A000005(lt[2, A103509(n+1)])-2`
-/

namespace A144925.P3318446321508750299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103509 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - 2

end

end A144925.P3318446321508750299

namespace A144925

/-- `A000005(lt[2, A103509(n+1)])-2` -/
def P3318446321508750299.Spec : Prop :=
  ∀ n, P3318446321508750299.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P2551299540983934388

`A163838(n+1)/A002808(n+1)`
-/

namespace A144925.P2551299540983934388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163838 (n + 1) : ℚ) / (A002808 (n + 1) : ℚ)

end

end A144925.P2551299540983934388

namespace A144925

/-- `A163838(n+1)/A002808(n+1)` -/
def P2551299540983934388.Spec : Prop :=
  ∀ n, P2551299540983934388.a n = (A144925 (n + 1) : ℚ)

end A144925

/-! ## A144925.P2084635463948390698

`A163838(n+1)/A141468(n+3)`
-/

namespace A144925.P2084635463948390698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163838 (n + 1) : ℚ) / (A141468 (n + 3) : ℚ)

end

end A144925.P2084635463948390698

namespace A144925

/-- `A163838(n+1)/A141468(n+3)` -/
def P2084635463948390698.Spec : Prop :=
  ∀ n, P2084635463948390698.a n = (A144925 (n + 1) : ℚ)

end A144925

/-! ## A144925.P10961217062514252564

`A163838(n+1)%A072668(n+1)`
-/

namespace A144925.P10961217062514252564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163838 (n + 1)) (A072668 (n + 1))

end

end A144925.P10961217062514252564

namespace A144925

/-- `A163838(n+1)%A072668(n+1)` -/
def P10961217062514252564.Spec : Prop :=
  ∀ n, P10961217062514252564.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P10745772226244111232

`A000005(comp[C(A006530(n+1), n)])-2`
-/

namespace A144925.P10745772226244111232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006530 (n + 1)).toNat n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - 2

end

end A144925.P10745772226244111232

namespace A144925

/-- `A000005(comp[C(A006530(n+1), n)])-2` -/
def P10745772226244111232.Spec : Prop :=
  ∀ n, P10745772226244111232.a n = A144925 (n + 1)

end A144925

/-! ## A144925.P4522575829571384724

`A000005(comp[C(A020639(n+1), n)])-2`
-/

namespace A144925.P4522575829571384724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A020639 (n + 1)).toNat n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - 2

end

end A144925.P4522575829571384724

namespace A144925

/-- `A000005(comp[C(A020639(n+1), n)])-2` -/
def P4522575829571384724.Spec : Prop :=
  ∀ n, P4522575829571384724.a n = A144925 (n + 1)

end A144925

/-!
# A144927: Numbers n such that there exists an integer k with (n+7)^3-n^3=k^2.

The programs for A144927, the canonical program `A144927.P9346811107420950621` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144927 has offset 1).

The definition of A144927 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144927.P4478194572067216080

`ogf((7+385x-14x^2)/(1-111x+111x^2-x^3))`
-/

namespace A144927.P4478194572067216080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 385, -14] [1, -111, 111, -1] n

end

end A144927.P4478194572067216080

namespace A144927

/-- `ogf((7+385x-14x^2)/(1-111x+111x^2-x^3))` -/
def P4478194572067216080.Spec : Prop :=
  ∀ n, P4478194572067216080.a n = A144927 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4478194572067216080.correct : P4478194572067216080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144927] [A144927.P4478194572067216080.a, A144927.P9346811107420950621.a] [A144929, A144929.P33319433428821393.a]

end A144927

/-! ## A144927.P9346811107420950621

`7*A144929(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A144927

/-- `7*A144929(n+1)` -/
def P9346811107420950621.Spec : Prop :=
  ∀ n, P9346811107420950621.a n = A144927 (n + 1)

theorem P9346811107420950621.correct : P9346811107420950621.Spec := by
  intro n
  simp only [A144927, Nat.add_sub_cancel]

end A144927

/-! ## A144927.P15933188705367162784

`A263944(3*n+1)/4`
-/

namespace A144927.P15933188705367162784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A263944 (3 * n + 1) : ℚ) / 4

end

end A144927.P15933188705367162784

namespace A144927

/-- `A263944(3*n+1)/4` -/
def P15933188705367162784.Spec : Prop :=
  ∀ n, P15933188705367162784.a n = (A144927 (n + 1) : ℚ)

end A144927

/-! ## A144927.P14593329367845066689

`7*floor(A350967(n+1)/6)`
-/

namespace A144927.P14593329367845066689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * ⌊(A350967 (n + 1) : ℚ) / 6⌋

end

end A144927.P14593329367845066689

namespace A144927

/-- `7*floor(A350967(n+1)/6)` -/
def P14593329367845066689.Spec : Prop :=
  ∀ n, P14593329367845066689.a n = A144927 (n + 1)

end A144927

/-! ## A144927.P9306016509681841039

`7*floor(A041148(2*n)/6)`
-/

namespace A144927.P9306016509681841039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * ⌊(A041148 (2 * n) : ℚ) / 6⌋

end

end A144927.P9306016509681841039

namespace A144927

/-- `7*floor(A041148(2*n)/6)` -/
def P9306016509681841039.Spec : Prop :=
  ∀ n, P9306016509681841039.a n = A144927 (n + 1)

end A144927

/-!
# A144928: Values of k arising in A144927.

The programs for A144928, the canonical program `A144928.P164211777811671899` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144928 has offset 1).

The definition of A144928 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144928.P164211777811671899

`ogf((49-49x)/(1-110x+x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144928

/-- `ogf((49-49x)/(1-110x+x^2))` -/
def P164211777811671899.Spec : Prop :=
  ∀ n, P164211777811671899.a n = A144928 (n + 1)

theorem P164211777811671899.correct : P164211777811671899.Spec := by
  intro n
  simp only [A144928, Nat.add_sub_cancel]

end A144928

/-! ## A144928.P13446094730280840263

`49*A144930(n+1)`
-/

namespace A144928.P13446094730280840263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  49 * A144930 (n + 1)

end

end A144928.P13446094730280840263

namespace A144928

/-- `49*A144930(n+1)` -/
def P13446094730280840263.Spec : Prop :=
  ∀ n, P13446094730280840263.a n = A144928 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13446094730280840263.correct : P13446094730280840263.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144928, Nat.add_sub_cancel, A144928.P13446094730280840263.a, A144928.P164211777811671899.a, A144930, A144930.P6669911157722702652.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [49, -49] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A144928

/-! ## A144928.P11119807557967040106

`49*A041635(2*n)`
-/

namespace A144928.P11119807557967040106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  49 * A041635 (2 * n)

end

end A144928.P11119807557967040106

namespace A144928

/-- `49*A041635(2*n)` -/
def P11119807557967040106.Spec : Prop :=
  ∀ n, P11119807557967040106.a n = A144928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11119807557967040106.correct : P11119807557967040106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144928] [A144928.P11119807557967040106.a, A144928.P164211777811671899.a] [A041635, A041635.P1327258254238999232.a]

end A144928

/-! ## A144928.P9898750584830197913

`49*A042457(2*n)`
-/

namespace A144928.P9898750584830197913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  49 * A042457 (2 * n)

end

end A144928.P9898750584830197913

namespace A144928

/-- `49*A042457(2*n)` -/
def P9898750584830197913.Spec : Prop :=
  ∀ n, P9898750584830197913.a n = A144928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9898750584830197913.correct : P9898750584830197913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144928] [A144928.P9898750584830197913.a, A144928.P164211777811671899.a] [A042457, A042457.P1080881093190212481.a]

end A144928

/-! ## A144928.P12079810618094946678

`7/2*A145693(n+1)`
-/

namespace A144928.P12079810618094946678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 : ℚ) / 2 * (A145693 (n + 1) : ℚ)

end

end A144928.P12079810618094946678

namespace A144928

/-- `7/2*A145693(n+1)` -/
def P12079810618094946678.Spec : Prop :=
  ∀ n, P12079810618094946678.a n = (A144928 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12079810618094946678.correct : P12079810618094946678.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144928, Nat.add_sub_cancel, A144928.P12079810618094946678.a, A144928.P164211777811671899.a, A145693, A145693.P5744675534253061983.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [49, -49] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [14, -14] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A144928

/-!
# A144929: Numbers n such that there exists an integer k with (n+1)^3 - n^3 = 7*k^2.

The programs for A144929, the canonical program `A144929.P33319433428821393` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144929 has offset 1).

The definition of A144929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144929.P3763607816149631131

`ogf((1+55x-2x^2)/(1-111x+111x^2-x^3))`
-/

namespace A144929.P3763607816149631131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 55, -2] [1, -111, 111, -1] n

end

end A144929.P3763607816149631131

namespace A144929

/-- `ogf((1+55x-2x^2)/(1-111x+111x^2-x^3))` -/
def P3763607816149631131.Spec : Prop :=
  ∀ n, P3763607816149631131.a n = A144929 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3763607816149631131.correct : P3763607816149631131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144929, Nat.add_sub_cancel, A144929.P3763607816149631131.a, A144929.P33319433428821393.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A144929

/-! ## A144929.P33319433428821393

`54+110*a(n-1)-a(n-2)` with `a(0)=1, a(1)=166`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144929

/-- `54+110*a(n-1)-a(n-2)` -/
def P33319433428821393.Spec : Prop :=
  ∀ n, P33319433428821393.a n = A144929 (n + 1)

theorem P33319433428821393.correct : P33319433428821393.Spec := by
  intro n
  simp only [A144929, Nat.add_sub_cancel]

end A144929

/-! ## A144929.P2855704662069777906

`(A350967(n+1)-3)/6`
-/

namespace A144929.P2855704662069777906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350967 (n + 1) - 3 : ℚ) / 6

end

end A144929.P2855704662069777906

namespace A144929

/-- `(A350967(n+1)-3)/6` -/
def P2855704662069777906.Spec : Prop :=
  ∀ n, P2855704662069777906.a n = (A144929 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2855704662069777906.correct : P2855704662069777906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144929] [A144929.P2855704662069777906.a, A144929.P33319433428821393.a] [A350967, A350967.P9758198226190832862.a, A298677, A298677.P15077443699067316739.a]

end A144929

/-! ## A144929.P5720883059225041473

`A144927(n+1)/7`
-/

namespace A144929.P5720883059225041473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144927 (n + 1) : ℚ) / 7

end

end A144929.P5720883059225041473

namespace A144929

/-- `A144927(n+1)/7` -/
def P5720883059225041473.Spec : Prop :=
  ∀ n, P5720883059225041473.a n = (A144929 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5720883059225041473.correct : P5720883059225041473.Spec := by
  intro n
  simp only [A144929, Nat.add_sub_cancel, A144929.P5720883059225041473.a, A144929.P33319433428821393.a, A144927, A144927.P9346811107420950621.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144929

/-! ## A144929.P9119672513424687413

`floor(A350968(n+1)/3)`
-/

namespace A144929.P9119672513424687413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A350968 (n + 1) : ℚ) / 3⌋

end

end A144929.P9119672513424687413

namespace A144929

/-- `floor(A350968(n+1)/3)` -/
def P9119672513424687413.Spec : Prop :=
  ∀ n, P9119672513424687413.a n = A144929 (n + 1)

end A144929

/-!
# A144930: Numbers k arising in A144929.

The programs for A144930, the canonical program `A144930.P6669911157722702652` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144930 has offset 1).

The definition of A144930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144930.P6669911157722702652

`ogf((1-x)/(1-110x+x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144930

/-- `ogf((1-x)/(1-110x+x^2))` -/
def P6669911157722702652.Spec : Prop :=
  ∀ n, P6669911157722702652.a n = A144930 (n + 1)

theorem P6669911157722702652.correct : P6669911157722702652.Spec := by
  intro n
  simp only [A144930, Nat.add_sub_cancel]

end A144930

/-! ## A144930.P14179886887176457581

`A041149(2*n)`
-/

namespace A144930.P14179886887176457581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041149 (2 * n)

end

end A144930.P14179886887176457581

namespace A144930

/-- `A041149(2*n)` -/
def P14179886887176457581.Spec : Prop :=
  ∀ n, P14179886887176457581.a n = A144930 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14179886887176457581.correct : P14179886887176457581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144930] [A144930.P14179886887176457581.a, A144930.P6669911157722702652.a] [A041149, A041149.P10538210814641834334.a]

end A144930

/-! ## A144930.P9916021179966154611

`A041635(2*n)`
-/

namespace A144930.P9916021179966154611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041635 (2 * n)

end

end A144930.P9916021179966154611

namespace A144930

/-- `A041635(2*n)` -/
def P9916021179966154611.Spec : Prop :=
  ∀ n, P9916021179966154611.a n = A144930 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9916021179966154611.correct : P9916021179966154611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144930] [A144930.P9916021179966154611.a, A144930.P6669911157722702652.a] [A041635, A041635.P1327258254238999232.a]

end A144930

/-! ## A144930.P69906580958100732

`A042457(2*n)`
-/

namespace A144930.P69906580958100732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042457 (2 * n)

end

end A144930.P69906580958100732

namespace A144930

/-- `A042457(2*n)` -/
def P69906580958100732.Spec : Prop :=
  ∀ n, P69906580958100732.a n = A144930 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P69906580958100732.correct : P69906580958100732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144930] [A144930.P69906580958100732.a, A144930.P6669911157722702652.a] [A042457, A042457.P1080881093190212481.a]

end A144930

/-! ## A144930.P15913110792768815311

`A145693(n+1)/14`
-/

namespace A144930.P15913110792768815311
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145693 (n + 1) : ℚ) / 14

end

end A144930.P15913110792768815311

namespace A144930

/-- `A145693(n+1)/14` -/
def P15913110792768815311.Spec : Prop :=
  ∀ n, P15913110792768815311.a n = (A144930 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15913110792768815311.correct : P15913110792768815311.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144930, Nat.add_sub_cancel, A144930.P15913110792768815311.a, A144930.P6669911157722702652.a, A145693, A145693.P5744675534253061983.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [14, -14] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A144930

/-!
# A144931: a(n) is the Mersenne number exponent for A144932(n).

The programs for A144931, there is no canonical definition to state claims against.
-/

/-! ## A144931.P2280979393090532530

`eq[1, ceil(4*sqrt(2^(n-1)))%2]+1`
-/

namespace A144931.P2280979393090532530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈4 * Real.sqrt ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) : ℝ)⌉ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A144931.P2280979393090532530

/-! ## A144931.P8009488274835707115

`lt[(2^n-floor(sqrt(2^n-1))²)², 2^n]`
-/

namespace A144931.P8009488274835707115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - Int.sqrt ((2 ^ n : ℤ) - 1) ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A144931.P8009488274835707115

/-! ## A144931.P6359334501558771065

`2*A320985(1+n)-1`
-/

namespace A144931.P6359334501558771065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A320985 (1 + n) - 1

end

end A144931.P6359334501558771065

/-! ## A144931.P11501473362753183250

`2*A246339(n+1)-3`
-/

namespace A144931.P11501473362753183250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A246339 (n + 1) - 3

end

end A144931.P11501473362753183250

/-! ## A144931.P3286050834965332432

`2*eq[0, A004539(n+1)]-1`
-/

namespace A144931.P3286050834965332432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A144931.P3286050834965332432

/-! ## A144931.P17546309611655980762

`2*(lt[A004539(n+2), 1]+2)-3`
-/

namespace A144931.P17546309611655980762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004539 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2) : ℤ) - 3

end

end A144931.P17546309611655980762

/-! ## A144931.P9849386254211012456

`A004273(A320985(n+1))`
-/

namespace A144931.P9849386254211012456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A320985 (n + 1)).toNat

end

end A144931.P9849386254211012456

/-! ## A144931.P745305011742402419

`A005408(A320985(n+1)-1)`
-/

namespace A144931.P745305011742402419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A320985 (n + 1) - 1).toNat

end

end A144931.P745305011742402419

/-!
# A144932: Integers n such that n^2 + k is a Mersenne number 2^m - 1 for some k < n and m odd.

The programs for A144932, there is no canonical definition to state claims against.
-/

/-! ## A144932.P2325542769457877421

`A017910(A144931(n+1))`
-/

namespace A144932.P2325542769457877421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017910 (A144931 (n + 1)).toNat

end

end A144932.P2325542769457877421

/-! ## A144932.P2085912067892754543

`A084188(lt[A238455(n), 1])`
-/

namespace A144932.P2085912067892754543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238455 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084188 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A144932.P2085912067892754543

/-! ## A144932.P1397135448207794822

`A057048(A144931(n+1)-1)`
-/

namespace A144932.P1397135448207794822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057048 (A144931 (n + 1) - 1).toNat

end

end A144932.P1397135448207794822

/-! ## A144932.P11765280033062439054

`A116601(A144931(n+1)+2)`
-/

namespace A144932.P11765280033062439054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116601 (A144931 (n + 1) + 2).toNat

end

end A144932.P11765280033062439054

/-! ## A144932.P15310867810657468308

`A018048(2*A144931(n+1))`
-/

namespace A144932.P15310867810657468308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018048 (2 * A144931 (n + 1)).toNat

end

end A144932.P15310867810657468308

/-!
# A144933: a(n) is the Mersenne number exponent for A144934(n).

The programs for A144933, there is no canonical definition to state claims against.
-/

/-! ## A144933.P11235449401739630465

`log2(Δ[A099972(n)]²)-1`
-/

namespace A144933.P11235449401739630465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099972 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((f1 (n + 1) - f1 n) ^ 2 : ℝ) - 1

end

end A144933.P11235449401739630465

/-! ## A144933.P17519967103741175104

`2*A092855(1+n)-1`
-/

namespace A144933.P17519967103741175104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A092855 (1 + n) - 1

end

end A144933.P17519967103741175104

/-! ## A144933.P6102924490977303616

`2*A004713(2+n)-3`
-/

namespace A144933.P6102924490977303616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004713 (2 + n) - 3

end

end A144933.P6102924490977303616

/-! ## A144933.P18416903757735678897

`2*eq[1, A004539(n+2)]+1`
-/

namespace A144933.P18416903757735678897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004539 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A144933.P18416903757735678897

/-! ## A144933.P17976769256630167965

`2*comp[A320985(n+1)-1]+1`
-/

namespace A144933.P17976769256630167965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320985 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A144933.P17976769256630167965

/-! ## A144933.P17121045275510957204

`record[(2*n+3)*A004539(n+3)]`
-/

namespace A144933.P17121045275510957204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℤ) * A004539 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144933.P17121045275510957204

/-! ## A144933.P14446102129003805831

`A004273(A092855(n+1))`
-/

namespace A144933.P14446102129003805831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A092855 (n + 1)).toNat

end

end A144933.P14446102129003805831

/-! ## A144933.P9598020977073031932

`A004274(A004713(n+2))`
-/

namespace A144933.P9598020977073031932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 (A004713 (n + 2)).toNat

end

end A144933.P9598020977073031932

/-! ## A144933.P6373530946656435547

`lt[A056008(n), A017910(n)]`
-/

namespace A144933.P6373530946656435547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056008 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017910 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A144933.P6373530946656435547

/-! ## A144933.P8508953799548785006

`lt[A056008(n), A056007(n)]`
-/

namespace A144933.P8508953799548785006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056008 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A144933.P8508953799548785006

/-!
# A144934: Integers n such that n^2 + k is a Mersenne number 2^m - 1 for some k such that n < k < 2 * n and m odd.

The programs for A144934, there is no canonical definition to state claims against.
-/

/-! ## A144934.P15488708105441687582

`floor(sqrt(2)^A144933(n+1))`
-/

namespace A144934.P15488708105441687582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) ^ (A144933 (n + 1) : ℤ)⌋

end

end A144934.P15488708105441687582

/-! ## A144934.P6590399454778696906

`A017910(A144933(n+1))`
-/

namespace A144934.P6590399454778696906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017910 (A144933 (n + 1)).toNat

end

end A144934.P6590399454778696906

/-! ## A144934.P1841596086896350465

`A084188(lt[0, A238455(n)])`
-/

namespace A144934.P1841596086896350465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238455 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084188 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A144934.P1841596086896350465

/-! ## A144934.P16922268003058672025

`A018048(2*A144933(n+1))`
-/

namespace A144934.P16922268003058672025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018048 (2 * A144933 (n + 1)).toNat

end

end A144934.P16922268003058672025

/-!
# A144935: Number of hyperforests with n labeled vertices when edges of size 1 are allowed (with no two equal edges), without isolated nodes nor isolated loops.

The programs for A144935, there is no canonical definition to state claims against.
-/

/-! ## A144935.P17034481901398402295

`A134956(n+1)-A144937(n+1)`
-/

namespace A144935.P17034481901398402295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134956 (n + 1) - A144937 (n + 1)

end

end A144935.P17034481901398402295

/-! ## A144935.P3470185362679151220

`A000079(n+1)*A304911(n+1)`
-/

namespace A144935.P3470185362679151220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A304911 (n + 1)

end

end A144935.P3470185362679151220

/-! ## A144935.P474927128360201888

`record[A048767(n+2)]*A304911(n+1)`
-/

namespace A144935.P474927128360201888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048767 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A304911 (n + 1)

end

end A144935.P474927128360201888

/-! ## A144935.P1409081438599861803

`A134956(n+1)/A134954(n+1)*A304911(n+1)`
-/

namespace A144935.P1409081438599861803
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134956 (n + 1) : ℚ) / (A134954 (n + 1) : ℚ) * (A304911 (n + 1) : ℚ)

end

end A144935.P1409081438599861803

/-! ## A144935.P9571776992649348750

`A077957(2*(n+1))*A304911(∑[A327401(3*n+2)])`
-/

namespace A144935.P9571776992649348750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327401 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 (2 * (n + 1)) * A304911 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A144935.P9571776992649348750

/-!
# A144937: Number of hyperforests with n labeled vertices when edges of size 1 are allowed (with no two equal edges), with at least one component of order 1.

The programs for A144937, there is no canonical definition to state claims against.
-/

/-! ## A144937.P17278058035800517132

`A134956(n+1)-A144935(n+1)`
-/

namespace A144937.P17278058035800517132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134956 (n + 1) - A144935 (n + 1)

end

end A144937.P17278058035800517132

/-! ## A144937.P461189402316788802

`A134956(n+1)-A000079(n+1)*A304911(n+1)`
-/

namespace A144937.P461189402316788802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134956 (n + 1) - A000079 (n + 1) * A304911 (n + 1)

end

end A144937.P461189402316788802

/-! ## A144937.P2669363331580162542

`A134956(n+1)-A134956(n+1)/A134954(n+1)*A304911(n+1)`
-/

namespace A144937.P2669363331580162542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134956 (n + 1) : ℚ) - (A134956 (n + 1) : ℚ) / (A134954 (n + 1) : ℚ) * (A304911 (n + 1) : ℚ)

end

end A144937.P2669363331580162542

/-!
# A144938: Squares k such that k - 2 and k + 2 are prime.

The programs for A144938, there is no canonical definition to state claims against.
-/

/-! ## A144938.P12497378155321249742

`A108701(1+n)²`
-/

namespace A144938.P12497378155321249742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108701 (1 + n) ^ 2

end

end A144938.P12497378155321249742

/-! ## A144938.P12639135970076682004

`A176130(1+n)+2`
-/

namespace A144938.P12639135970076682004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176130 (1 + n) + 2

end

end A144938.P12639135970076682004

/-! ## A144938.P15320851314814021311

`A108701(n+1)^2`
-/

namespace A144938.P15320851314814021311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108701 (n + 1) ^ 2

end

end A144938.P15320851314814021311

/-! ## A144938.P13857679165460588643

`A108701(1+n)*A108701(n+1)`
-/

namespace A144938.P13857679165460588643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108701 (1 + n) * A108701 (n + 1)

end

end A144938.P13857679165460588643

/-! ## A144938.P1941918813976122022

`∩[A067201(n+1), A090120(n+1)]²`
-/

namespace A144938.P1941918813976122022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090120 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A144938.P1941918813976122022

/-! ## A144938.P13413838482447924967

`∩[A067201(n+1), A075190(n+1)]²`
-/

namespace A144938.P13413838482447924967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A144938.P13413838482447924967

/-! ## A144938.P9565059613839845034

`∩[A075190(n+1), A090120(n+1)]²`
-/

namespace A144938.P9565059613839845034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090120 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A144938.P9565059613839845034

/-! ## A144938.P8932416149953991499

`∩[A201860(n+1), A242380(n+1)]+2`
-/

namespace A144938.P8932416149953991499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201860 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242380 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A144938.P8932416149953991499

/-! ## A144938.P15533734415462209498

`∩[A028870(n+1), A067201(n+1)]²`
-/

namespace A144938.P15533734415462209498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A144938.P15533734415462209498

/-! ## A144938.P16984555430723637405

`∩[A028870(n+1), A090120(n+1)]²`
-/

namespace A144938.P16984555430723637405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090120 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A144938.P16984555430723637405

/-! ## A144938.P3901381948052389742

`∩[A028871(n+1), A242380(n+1)]+2`
-/

namespace A144938.P3901381948052389742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028871 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242380 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A144938.P3901381948052389742

/-! ## A144938.P12011231802617397702

`∩[A028871(n+1), A225195(n+1)]+2`
-/

namespace A144938.P12011231802617397702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028871 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225195 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A144938.P12011231802617397702

/-! ## A144938.P3166709975995623440

`∩[A201860(n+1), A225195(n+1)]+2`
-/

namespace A144938.P3166709975995623440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201860 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225195 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A144938.P3166709975995623440

/-! ## A144938.P636966692479573952

`∩[A090120(n+1), A016945(n)]²`
-/

namespace A144938.P636966692479573952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090120 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A144938.P636966692479573952

/-! ## A144938.P14479912946564618099

`∩[A090120(n+1), A091361(n+1)]²`
-/

namespace A144938.P14479912946564618099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090120 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091361 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A144938.P14479912946564618099

/-! ## A144938.P5887971025302464585

`record[Δ[A106548(2*n+1)]]`
-/

namespace A144938.P5887971025302464585
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106548 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144938.P5887971025302464585

/-! ## A144938.P15415703927935196338

`A000290(A108701(n+1))`
-/

namespace A144938.P15415703927935196338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A108701 (n + 1)).toNat

end

end A144938.P15415703927935196338

/-!
# A144941: Numbers k such that 6*k-1 = A144796(k).

The programs for A144941, there is no canonical definition to state claims against.
-/

/-! ## A144941.P17327503004954649253

`ceil(A144796(1+n)/6)`
-/

namespace A144941.P17327503004954649253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A144796 (1 + n) : ℚ) / 6⌉

end

end A144941.P17327503004954649253

/-! ## A144941.P15726492517070795943

`ceil(A077242(n%2+4*n)/6)`
-/

namespace A144941.P15726492517070795943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A077242 (n % 2 + 4 * n) : ℚ) / 6⌉

end

end A144941.P15726492517070795943

/-! ## A144941.P15633896594630804875

`ceil(A077242(A047615(1+n))/6)`
-/

namespace A144941.P15633896594630804875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A077242 (A047615 (1 + n)).toNat : ℚ) / 6⌉

end

end A144941.P15633896594630804875

/-! ## A144941.P17055447868446127109

`(3*A251864(n+1))%A251863(n+1)`
-/

namespace A144941.P17055447868446127109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (3 * A251864 (n + 1)) (A251863 (n + 1))

end

end A144941.P17055447868446127109

/-!
# A144942: Expansion of x^2*(3*x^3+145*x^2-507*x-25) / ((x-1)*(x^2-34*x+1)*(x^2+34*x+1)).

The programs for A144942, there is no canonical definition to state claims against.
-/

/-! ## A144942.P5189752651727144583

`floor(A144941(1+n)/sqrt(2))`
-/

namespace A144942.P5189752651727144583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A144941 (1 + n) : ℝ) / Real.sqrt (2 : ℝ)⌋

end

end A144942.P5189752651727144583

/-! ## A144942.P2935298820608844443

`(3*A251863(n+1))%A251864(n+1)`
-/

namespace A144942.P2935298820608844443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (3 * A251863 (n + 1)) (A251864 (n + 1))

end

end A144942.P2935298820608844443

/-! ## A144942.P3408622570086632661

`floor(sqrt(A133301(n+1)/3))`
-/

namespace A144942.P3408622570086632661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((A133301 (n + 1) : ℚ) / 3 : ℝ)⌋

end

end A144942.P3408622570086632661

/-!
# A144943: a(n) = number of divisors of n^3 (excluding 1 and n^3).

The programs for A144943, the canonical program `A144943.P16704333350667807343` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144943 has offset 1).

The definition of A144943 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A144943.P16704333350667807343

`A294072(n+1)+A070824(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A144943

/-- `A294072(n+1)+A070824(n+1)` -/
def P16704333350667807343.Spec : Prop :=
  ∀ n, P16704333350667807343.a n = A144943 (n + 1)

theorem P16704333350667807343.correct : P16704333350667807343.Spec := by
  intro n
  simp only [A144943, Nat.add_sub_cancel]

end A144943

/-! ## A144943.P8488251205906758736

`A048785(1+n)+A000007(n)-2`
-/

namespace A144943.P8488251205906758736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (1 + n) + (A000007 n - 2)

end

end A144943.P8488251205906758736

namespace A144943

/-- `A048785(1+n)+A000007(n)-2` -/
def P8488251205906758736.Spec : Prop :=
  ∀ n, P8488251205906758736.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P2855043312566392822

`A048785(n+1)-A040001(2*n)`
-/

namespace A144943.P2855043312566392822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (n + 1) - A040001 (2 * n)

end

end A144943.P2855043312566392822

namespace A144943

/-- `A048785(n+1)-A040001(2*n)` -/
def P2855043312566392822.Spec : Prop :=
  ∀ n, P2855043312566392822.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P7234134657783007480

`A048785(n+1)-A040002(n)/2`
-/

namespace A144943.P7234134657783007480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048785 (n + 1) : ℚ) - (A040002 n : ℚ) / 2

end

end A144943.P7234134657783007480

namespace A144943

/-- `A048785(n+1)-A040002(n)/2` -/
def P7234134657783007480.Spec : Prop :=
  ∀ n, P7234134657783007480.a n = (A144943 (n + 1) : ℚ)

end A144943

/-! ## A144943.P14072746174011539546

`(A048785(n+1)-2)%A007310(n+1)`
-/

namespace A144943.P14072746174011539546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048785 (n + 1) - 2) (A007310 (n + 1))

end

end A144943.P14072746174011539546

namespace A144943

/-- `(A048785(n+1)-2)%A007310(n+1)` -/
def P14072746174011539546.Spec : Prop :=
  ∀ n, P14072746174011539546.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P15906465717035845003

`A048785(n+1)-gcd(2, A046523(n+1))`
-/

namespace A144943.P15906465717035845003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (n + 1) - (Int.gcd 2 (A046523 (n + 1)) : ℤ)

end

end A144943.P15906465717035845003

namespace A144943

/-- `A048785(n+1)-gcd(2, A046523(n+1))` -/
def P15906465717035845003.Spec : Prop :=
  ∀ n, P15906465717035845003.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P17659674509250610303

`A096500(2*n+1)+A048785(n+1)-2`
-/

namespace A144943.P17659674509250610303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096500 (2 * n + 1) + (A048785 (n + 1) - 2)

end

end A144943.P17659674509250610303

namespace A144943

/-- `A096500(2*n+1)+A048785(n+1)-2` -/
def P17659674509250610303.Spec : Prop :=
  ∀ n, P17659674509250610303.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P18436745341332301230

`A048785(n+1)-A020639(A004277(n))`
-/

namespace A144943.P18436745341332301230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (n + 1) - A020639 (A004277 n).toNat

end

end A144943.P18436745341332301230

namespace A144943

/-- `A048785(n+1)-A020639(A004277(n))` -/
def P18436745341332301230.Spec : Prop :=
  ∀ n, P18436745341332301230.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P24002718344500981

`A048785(n+1)-A034444(A034444(n+1))`
-/

namespace A144943.P24002718344500981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (n + 1) - A034444 (A034444 (n + 1)).toNat

end

end A144943.P24002718344500981

namespace A144943

/-- `A048785(n+1)-A034444(A034444(n+1))` -/
def P24002718344500981.Spec : Prop :=
  ∀ n, P24002718344500981.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P7281671600245169931

`A048785(n+1)-A016515(gcd(n, A106756(n+1))+1)`
-/

namespace A144943.P7281671600245169931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (n + 1) - A016515 (Int.gcd (n : ℤ) (A106756 (n + 1)) + 1)

end

end A144943.P7281671600245169931

namespace A144943

/-- `A048785(n+1)-A016515(gcd(n, A106756(n+1))+1)` -/
def P7281671600245169931.Spec : Prop :=
  ∀ n, P7281671600245169931.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P12947190595274934142

`A048785(n+1)-A006530(A048785(A006530(n+1)))`
-/

namespace A144943.P12947190595274934142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (n + 1) - A006530 (A048785 (A006530 (n + 1)).toNat).toNat

end

end A144943.P12947190595274934142

namespace A144943

/-- `A048785(n+1)-A006530(A048785(A006530(n+1)))` -/
def P12947190595274934142.Spec : Prop :=
  ∀ n, P12947190595274934142.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P2136308406402293341

`A004277(2*n)+A048785(n+1)-(4*n+2)`
-/

namespace A144943.P2136308406402293341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * n) + (A048785 (n + 1) - (4 * n + 2 : ℤ))

end

end A144943.P2136308406402293341

namespace A144943

/-- `A004277(2*n)+A048785(n+1)-(4*n+2)` -/
def P2136308406402293341.Spec : Prop :=
  ∀ n, P2136308406402293341.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P14113808339854908067

`A154282(2*n+1)+A048785(n+1)-2`
-/

namespace A144943.P14113808339854908067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154282 (2 * n + 1) + (A048785 (n + 1) - 2)

end

end A144943.P14113808339854908067

namespace A144943

/-- `A154282(2*n+1)+A048785(n+1)-2` -/
def P14113808339854908067.Spec : Prop :=
  ∀ n, P14113808339854908067.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P126012679838599187

`A048785(n+1)-A014963(A165825(2*n+1))`
-/

namespace A144943.P126012679838599187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (n + 1) - A014963 (A165825 (2 * n + 1)).toNat

end

end A144943.P126012679838599187

namespace A144943

/-- `A048785(n+1)-A014963(A165825(2*n+1))` -/
def P126012679838599187.Spec : Prop :=
  ∀ n, P126012679838599187.a n = A144943 (n + 1)

end A144943

/-! ## A144943.P9101922822464032306

`A048785(n+1)-A000122(n²)`
-/

namespace A144943.P9101922822464032306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (n + 1) - A000122 (n ^ 2)

end

end A144943.P9101922822464032306

namespace A144943

/-- `A048785(n+1)-A000122(n²)` -/
def P9101922822464032306.Spec : Prop :=
  ∀ n, P9101922822464032306.a n = A144943 (n + 1)

end A144943

/-!
# A144944: Super-Catalan triangle (read by rows) = triangular array associated with little Schroeder numbers (read by rows): T(0,0)=1, T(p,q) = T(p,q-1) if 0 < p = q, T(p,q) = T(p,q-1) + T(p-1,q) + T(p-1,q-1) if -1 < p < q and T(p,q) = 0 otherwise.

The programs for A144944, the canonical program `A144944.P9640827706144714788` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144944 has offset 0).

The definition of A144944 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A144944.P17328470247499155727

`A033877(1+n)-T(n,k-1)` with `a(0)=1`
-/

namespace A144944.P17328470247499155727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A033877 (1 + n) - SequenceMachineLib.triLeft a n

end

end A144944.P17328470247499155727

namespace A144944

/-- `A033877(1+n)-T(n,k-1)` -/
def P17328470247499155727.Spec : Prop :=
  ∀ n, P17328470247499155727.a n = A144944 n

end A144944

/-! ## A144944.P15310486390558739206

`A186826(row(n)*(row(n)+3)/2-col(n))`
-/

namespace A144944.P15310486390558739206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186826 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat

end

end A144944.P15310486390558739206

namespace A144944

/-- `A186826(row(n)*(row(n)+3)/2-col(n))` -/
def P15310486390558739206.Spec : Prop :=
  ∀ n, P15310486390558739206.a n = A144944 n

end A144944

/-! ## A144944.P9640827706144714788

`A033878(n)+a(n-2)%a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A144944

/-- `A033878(n)+a(n-2)%a(n-1)` -/
def P9640827706144714788.Spec : Prop :=
  ∀ n, P9640827706144714788.a n = A144944 n

theorem P9640827706144714788.correct : P9640827706144714788.Spec := by
  intro n
  simp only [A144944]

end A144944

/-! ## A144944.P15743530948302845258

`A285175(A036561(n))`
-/

namespace A144944.P15743530948302845258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285175 (A036561 n).toNat

end

end A144944.P15743530948302845258

namespace A144944

/-- `A285175(A036561(n))` -/
def P15743530948302845258.Spec : Prop :=
  ∀ n, P15743530948302845258.a n = A144944 n

end A144944

/-!
# A144945: Number of ways to place 2 queens on an n X n chessboard so that they attack each other.

The programs for A144945, the canonical program `A144945.P8746808505094753282` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144945 has offset 1).

The definition of A144945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144945.P13677527367613736204

`ogf((6x+4x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A144945.P13677527367613736204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 4] [1, -4, 6, -4, 1] n

end

end A144945.P13677527367613736204

namespace A144945

/-- `ogf((6x+4x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P13677527367613736204.Spec : Prop :=
  ∀ n, P13677527367613736204.a n = A144945 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13677527367613736204.correct : P13677527367613736204.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144945, Nat.add_sub_cancel, A144945.P13677527367613736204.a, A144945.P8746808505094753282.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A144945

/-! ## A144945.P3853507656251457612

`(n+1)*(5*(n+1)-1)*n/3`
-/

namespace A144945.P3853507656251457612
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((5 * (n + 1) : ℤ) - 1) * (n : ℤ) : ℚ) / 3

end

end A144945.P3853507656251457612

namespace A144945

/-- `(n+1)*(5*(n+1)-1)*n/3` -/
def P3853507656251457612.Spec : Prop :=
  ∀ n, P3853507656251457612.a n = (A144945 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3853507656251457612.correct : P3853507656251457612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A144945, Nat.add_sub_cancel, A144945.P3853507656251457612.a, A144945.P8746808505094753282.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A144945, Nat.add_sub_cancel, A144945.P3853507656251457612.a, A144945.P8746808505094753282.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A144945

/-! ## A144945.P8746808505094753282

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=6, a(2)=28, a(3)=76`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144945

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P8746808505094753282.Spec : Prop :=
  ∀ n, P8746808505094753282.a n = A144945 (n + 1)

theorem P8746808505094753282.correct : P8746808505094753282.Spec := by
  intro n
  simp only [A144945, Nat.add_sub_cancel]

end A144945

/-! ## A144945.P18379383955163984392

`a(n-1)+2*A005475(n)` with `a(0)=0`
-/

namespace A144945.P18379383955163984392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 2 * A005475 n

end

end A144945.P18379383955163984392

namespace A144945

/-- `a(n-1)+2*A005475(n)` -/
def P18379383955163984392.Spec : Prop :=
  ∀ n, P18379383955163984392.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18379383955163984392.correct : P18379383955163984392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144945] [A144945.P18379383955163984392.a, A144945.P8746808505094753282.a] [A005475, A005475.P15184904620928258333.a]

end A144945

/-! ## A144945.P16704039665850845620

`∑[lcm(5*n+1, n)]`
-/

namespace A144945.P16704039665850845620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (5 * n + 1) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P16704039665850845620

namespace A144945

/-- `∑[lcm(5*n+1, n)]` -/
def P16704039665850845620.Spec : Prop :=
  ∀ n, (P16704039665850845620.a n : ℤ) = A144945 (n + 1)

end A144945

/-! ## A144945.P9740234052461052

`Δ[Δ[C(n, 3)*∑[n]]]`
-/

namespace A144945.P9740234052461052
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3 * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144945.P9740234052461052

namespace A144945

/-- `Δ[Δ[C(n, 3)*∑[n]]]` -/
def P9740234052461052.Spec : Prop :=
  ∀ n, P9740234052461052.a n = A144945 (n + 1)

end A144945

/-! ## A144945.P13073358679163191818

`∑[∑[a(n-1)+10]]` with `a(0)=0, a(1)=6`
-/

namespace A144945.P13073358679163191818
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n f2 =>
  f2 (n - 1) + 10

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P13073358679163191818

namespace A144945

/-- `∑[∑[a(n-1)+10]]` -/
def P13073358679163191818.Spec : Prop :=
  ∀ n, (P13073358679163191818.a n : ℤ) = A144945 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13073358679163191818.correct : P13073358679163191818.Spec := by
  sequence_tactic Tactics.keepers_merged [A144945] [A144945.P13073358679163191818.f2, A144945.P13073358679163191818.f1, A144945.P13073358679163191818.a, A144945.P8746808505094753282.a] []

end A144945

/-! ## A144945.P16317403899707686225

`∑[∑[ogf((6x+4x^2)/(1-2x+x^2))]]`
-/

namespace A144945.P16317403899707686225
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 4] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P16317403899707686225

namespace A144945

/-- `∑[∑[ogf((6x+4x^2)/(1-2x+x^2))]]` -/
def P16317403899707686225.Spec : Prop :=
  ∀ n, P16317403899707686225.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16317403899707686225.correct : P16317403899707686225.Spec := by
  sequence_tactic Tactics.keepers_merged [A144945] [A144945.P16317403899707686225.f2, A144945.P16317403899707686225.f1, A144945.P16317403899707686225.a, A144945.P8746808505094753282.a] []

end A144945

/-! ## A144945.P10347718590537934834

`∑[4-∑[a(n-1)-10]]` with `a(0)=4`
-/

namespace A144945.P10347718590537934834
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  f2 (n - 1) - 10

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P10347718590537934834

namespace A144945

/-- `∑[4-∑[a(n-1)-10]]` -/
def P10347718590537934834.Spec : Prop :=
  ∀ n, P10347718590537934834.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10347718590537934834.correct : P10347718590537934834.Spec := by
  sequence_tactic Tactics.keepers_merged [A144945] [A144945.P10347718590537934834.f2, A144945.P10347718590537934834.f1, A144945.P10347718590537934834.a, A144945.P8746808505094753282.a] []

end A144945

/-! ## A144945.P16150881929221751364

`5*n²+a(n-1)+n` with `a(0)=0`
-/

namespace A144945.P16150881929221751364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  5 * n ^ 2 + (a (n - 1) + n)

end

end A144945.P16150881929221751364

namespace A144945

/-- `5*n²+a(n-1)+n` -/
def P16150881929221751364.Spec : Prop :=
  ∀ n, (P16150881929221751364.a n : ℤ) = A144945 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16150881929221751364.correct : P16150881929221751364.Spec := by
  sequence_tactic Tactics.keepers_merged [A144945] [A144945.P16150881929221751364.a, A144945.P8746808505094753282.a] []

end A144945

/-! ## A144945.P7219316590562294839

`a(n-1)+n*(5*n+1)` with `a(0)=0`
-/

namespace A144945.P7219316590562294839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + n * (5 * n + 1)

end

end A144945.P7219316590562294839

namespace A144945

/-- `a(n-1)+n*(5*n+1)` -/
def P7219316590562294839.Spec : Prop :=
  ∀ n, (P7219316590562294839.a n : ℤ) = A144945 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7219316590562294839.correct : P7219316590562294839.Spec := by
  sequence_tactic Tactics.keepers_merged [A144945] [A144945.P7219316590562294839.a, A144945.P8746808505094753282.a] []

end A144945

/-! ## A144945.P13384919322682652332

`C(n+1, 3)+6*n*(n+1)²/4`
-/

namespace A144945.P13384919322682652332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 3 : ℚ) + (6 * n : ℚ) * (((n + 1) ^ 2 : ℚ) / 4)

end

end A144945.P13384919322682652332

namespace A144945

/-- `C(n+1, 3)+6*n*(n+1)²/4` -/
def P13384919322682652332.Spec : Prop :=
  ∀ n, P13384919322682652332.a n = (A144945 (n + 1) : ℚ)

end A144945

/-! ## A144945.P16900019256194433129

`∑[C(2*n+1, 2)]+(2*n+1)*∑[n]`
-/

namespace A144945.P16900019256194433129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A144945.P16900019256194433129

namespace A144945

/-- `∑[C(2*n+1, 2)]+(2*n+1)*∑[n]` -/
def P16900019256194433129.Spec : Prop :=
  ∀ n, (P16900019256194433129.a n : ℤ) = A144945 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16900019256194433129.correct : P16900019256194433129.Spec := by
  sequence_tactic Tactics.offset_window_closers [A144945] [A144945.P16900019256194433129.f1, A144945.P16900019256194433129.f2, A144945.P16900019256194433129.a, A144945.P8746808505094753282.a] []

end A144945

/-! ## A144945.P9949847574423274345

`2*(n+2)*C(n+1, 2)+4*C(n+1, 3)`
-/

namespace A144945.P9949847574423274345
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2) * Nat.choose (n + 1) 2 + 4 * Nat.choose (n + 1) 3

end

end A144945.P9949847574423274345

namespace A144945

/-- `2*(n+2)*C(n+1, 2)+4*C(n+1, 3)` -/
def P9949847574423274345.Spec : Prop :=
  ∀ n, (P9949847574423274345.a n : ℤ) = A144945 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9949847574423274345.correct : P9949847574423274345.Spec := by
  sequence_tactic Tactics.offset_window_closers [A144945] [A144945.P9949847574423274345.a, A144945.P8746808505094753282.a] []

end A144945

/-! ## A144945.P4315760735958923870

`∑[A202803(n)]`
-/

namespace A144945.P4315760735958923870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P4315760735958923870

namespace A144945

/-- `∑[A202803(n)]` -/
def P4315760735958923870.Spec : Prop :=
  ∀ n, P4315760735958923870.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4315760735958923870.correct : P4315760735958923870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144945] [A144945.P4315760735958923870.f1, A144945.P4315760735958923870.a, A144945.P8746808505094753282.a] [A202803, A202803.P8642129568802212468.a]

end A144945

/-! ## A144945.P10217024865182916507

`2*A162147(n)`
-/

namespace A144945.P10217024865182916507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A162147 n

end

end A144945.P10217024865182916507

namespace A144945

/-- `2*A162147(n)` -/
def P10217024865182916507.Spec : Prop :=
  ∀ n, P10217024865182916507.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10217024865182916507.correct : P10217024865182916507.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144945] [A144945.P10217024865182916507.a, A144945.P8746808505094753282.a] [A162147, A162147.P15035152424134388892.a]

end A144945

/-! ## A144945.P12885747559398017467

`∑[2*A005475(n)]`
-/

namespace A144945.P12885747559398017467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005475 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P12885747559398017467

namespace A144945

/-- `∑[2*A005475(n)]` -/
def P12885747559398017467.Spec : Prop :=
  ∀ n, P12885747559398017467.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12885747559398017467.correct : P12885747559398017467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144945] [A144945.P12885747559398017467.f1, A144945.P12885747559398017467.a, A144945.P8746808505094753282.a] [A005475, A005475.P15184904620928258333.a]

end A144945

/-! ## A144945.P7439492494437342963

`∑[A033429(n)+n]`
-/

namespace A144945.P7439492494437342963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033429 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P7439492494437342963

namespace A144945

/-- `∑[A033429(n)+n]` -/
def P7439492494437342963.Spec : Prop :=
  ∀ n, P7439492494437342963.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7439492494437342963.correct : P7439492494437342963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144945] [A144945.P7439492494437342963.f1, A144945.P7439492494437342963.a, A144945.P8746808505094753282.a] [A033429, A033429.P6959806467874002675.a]

end A144945

/-! ## A144945.P13544662763566228940

`∑[A168668(n)-n]`
-/

namespace A144945.P13544662763566228940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168668 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P13544662763566228940

namespace A144945

/-- `∑[A168668(n)-n]` -/
def P13544662763566228940.Spec : Prop :=
  ∀ n, P13544662763566228940.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13544662763566228940.correct : P13544662763566228940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144945] [A144945.P13544662763566228940.f1, A144945.P13544662763566228940.a, A144945.P8746808505094753282.a] [A168668, A168668.P11025489875590215140.a]

end A144945

/-! ## A144945.P17641597951227631296

`∑[n*A016861(n)]`
-/

namespace A144945.P17641597951227631296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A016861 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144945.P17641597951227631296

namespace A144945

/-- `∑[n*A016861(n)]` -/
def P17641597951227631296.Spec : Prop :=
  ∀ n, P17641597951227631296.a n = A144945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17641597951227631296.correct : P17641597951227631296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144945] [A144945.P17641597951227631296.f1, A144945.P17641597951227631296.a, A144945.P8746808505094753282.a] [A016861, A016861.P12760207785627616280.a]

end A144945

/-!
# A144949: Consider numbers x,y,z such that UnitarySigma(x) = UnitarySigma(y) = UnitarySigma(z) = 4*(x*y*z)^(1/2)/( x^(1/2) + y^(1/2) + z^(1/2)), x<=y<=z . Sequence gives x .

The programs for A144949, there is no canonical definition to state claims against.
-/

/-! ## A144949.P7369900150770852718

`A144950(A030283(n)+1)`
-/

namespace A144949.P7369900150770852718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144950 (A030283 n + 1).toNat

end

end A144949.P7369900150770852718

/-!
# A144952: Total walk count of molecular graphs for linear alkanes with n carbon atoms.

The programs for A144952, there is no canonical definition to state claims against.
-/

/-! ## A144952.P12691529577947235144

`∑[A182555(n)-1]`
-/

namespace A144952.P12691529577947235144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182555 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144952.P12691529577947235144

/-! ## A144952.P5671272778656792702

`∑[2^n+A206603(n)-1]`
-/

namespace A144952.P5671272778656792702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + (A206603 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144952.P5671272778656792702

/-! ## A144952.P10581749078209795197

`∑[A206603(n)+A000225(n)]`
-/

namespace A144952.P10581749078209795197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206603 n + A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144952.P10581749078209795197

/-! ## A144952.P7735169586692897805

`∑[A047859(n)-A099325(n)]`
-/

namespace A144952.P7735169586692897805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047859 n - A099325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144952.P7735169586692897805

/-! ## A144952.P11284523299630145908

`∑[A206603(n)+∑[A131577(n)]]`
-/

namespace A144952.P11284523299630145908
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206603 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A144952.P11284523299630145908

/-!
# A144953: Primes of form n^3 + 2.

The programs for A144953, there is no canonical definition to state claims against.
-/

/-! ## A144953.P14967376807254007313

`A067200(n+1)^3+2`
-/

namespace A144953.P14967376807254007313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067200 (n + 1) ^ 3 + 2

end

end A144953.P14967376807254007313

/-! ## A144953.P155598619386293280

`A084380(A067200(1+n))`
-/

namespace A144953.P155598619386293280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084380 (A067200 (1 + n)).toNat

end

end A144953.P155598619386293280

/-! ## A144953.P449947840132191802

`p?[n^3+2]`
-/

namespace A144953.P449947840132191802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3 + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A144953.P449947840132191802

/-!
# A144954: a(n) = start of a sequence of at least n consecutive primes, p_1, p_2, ..., p_n (say), all == 1 mod 4, such that A(p_1) > A(p_2) > ... > A(p_n), where A(p) (see A145010) is the area of the Pythagorean triangle with hypotenuse p.

The programs for A144954, there is no canonical definition to state claims against.
-/

/-! ## A144954.P1737862496512974514

`A144960(∑[n]+1)`
-/

namespace A144954.P1737862496512974514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144960 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A144954.P1737862496512974514

/-!
# A144955: Binomial transform of a modified version of A026729.

The programs for A144955, there is no canonical definition to state claims against.
-/

/-! ## A144955.P3309823907902284086

`A165253(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A144955.P3309823907902284086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A165253 n + SequenceMachineLib.triUp a n

end

end A144955.P3309823907902284086

/-! ## A144955.P6312352251088110892

`A128908(n+1)+A010054(n)`
-/

namespace A144955.P6312352251088110892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128908 (n + 1) + A010054 n

end

end A144955.P6312352251088110892

/-! ## A144955.P16546463346905445053

`A128908(1+n)+A035214(n)-1`
-/

namespace A144955.P16546463346905445053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128908 (1 + n) + A035214 n - 1

end

end A144955.P16546463346905445053

/-! ## A144955.P7443491908350212727

`A324227(A323206(n))+A202064(n)`
-/

namespace A144955.P7443491908350212727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324227 (A323206 n).toNat + A202064 n

end

end A144955.P7443491908350212727

/-!
# A144958: Number of unlabeled acyclic graphs covering n vertices.

The programs for A144958, there is no canonical definition to state claims against.
-/

/-! ## A144958.P4137235541670536673

`A144978(n)-a(n-1)` with `a(0)=1`
-/

namespace A144958.P4137235541670536673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A144978 n - a (n - 1)

end

end A144958.P4137235541670536673

/-! ## A144958.P2005577723542378875

`A144978(n+1)+A005195(n)-A005195(n+1)`
-/

namespace A144958.P2005577723542378875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144978 (n + 1) + (A005195 n - A005195 (n + 1))

end

end A144958.P2005577723542378875

/-! ## A144958.P4091539289552332807

`A000196(A306005(n)*A306006(n))`
-/

namespace A144958.P4091539289552332807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A306005 n * A306006 n).toNat

end

end A144958.P4091539289552332807

/-! ## A144958.P1688490701046776210

`A121900(A151466(n))`
-/

namespace A144958.P1688490701046776210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 (A151466 n).toNat

end

end A144958.P1688490701046776210

/-! ## A144958.P2442280924348826193

`A072089(A337089(n+1))`
-/

namespace A144958.P2442280924348826193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072089 (A337089 (n + 1)).toNat

end

end A144958.P2442280924348826193

/-!
# A144959: a(n) = A134955(n) - A134955(n-1). Number of hyperforests spanning n unlabeled nodes without isolated vertices.

The programs for A144959, there is no canonical definition to state claims against.
-/

/-! ## A144959.P15302350274142491807

`A144977(n)-a(n-1)` with `a(0)=1`
-/

namespace A144959.P15302350274142491807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A144977 n - a (n - 1)

end

end A144959.P15302350274142491807

/-! ## A144959.P6784500490149191623

`A144977(n+1)-Δ[A134955(n)]`
-/

namespace A144959.P6784500490149191623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134955 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144977 (n + 1) - (f1 (n + 1) - f1 n)

end

end A144959.P6784500490149191623

/-! ## A144959.P9655146375785192042

`A144977(n+1)+A134955(n)-A134955(n+1)`
-/

namespace A144959.P9655146375785192042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144977 (n + 1) + (A134955 n - A134955 (n + 1))

end

end A144959.P9655146375785192042

/-! ## A144959.P7031478711852137445

`or(A055679(A148687(n)), A189233(n))`
-/

namespace A144959.P7031478711852137445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055679 (A148687 n).toNat) (A189233 n)

end

end A144959.P7031478711852137445

/-! ## A144959.P1497290730741957371

`or(A055679(A148687(n)), A262372(n))`
-/

namespace A144959.P1497290730741957371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055679 (A148687 n).toNat) (A262372 n)

end

end A144959.P1497290730741957371

/-!
# A144960: Triangle of primes described in A144954, read by rows.

The programs for A144960, there is no canonical definition to state claims against.
-/

/-! ## A144960.P3055194604828372694

`∩[A266966(n+1), A402143(n+1)]`
-/

namespace A144960.P3055194604828372694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144960.P3055194604828372694

/-! ## A144960.P1446069998580264252

`p?[A115035(n+4)%A114998(n+1)]`
-/

namespace A144960.P1446069998580264252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A115035 (n + 4)) (A114998 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A144960.P1446069998580264252

/-!
# A144961: Eigentriangle whose left border is the Padovan sequence, and whose right border and row sums are a modified Fibonacci sequence.

The programs for A144961, the canonical program `A144961.P6083735754943939822` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144961 has offset 0).

The definition of A144961 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144961.P6083735754943939822

`A000045(max(col(n)-1, 1))*A000931(row(n)-col(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A144961

/-- `A000045(max(col(n)-1, 1))*A000931(row(n)-col(n))` -/
def P6083735754943939822.Spec : Prop :=
  ∀ n, P6083735754943939822.a n = A144961 n

theorem P6083735754943939822.correct : P6083735754943939822.Spec := by
  intro n
  simp only [A144961]

end A144961

/-! ## A144961.P7879792955337501054

`A145765(n+1)^A145770(A128177(n+1))`
-/

namespace A144961.P7879792955337501054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145765 (n + 1) : ℚ) ^ (A145770 (A128177 (n + 1)).toNat : ℤ)

end

end A144961.P7879792955337501054

namespace A144961

/-- `A145765(n+1)^A145770(A128177(n+1))` -/
def P7879792955337501054.Spec : Prop :=
  ∀ n, P7879792955337501054.a n = (A144961 n : ℚ)

end A144961

/-! ## A144961.P11383903782179821184

`A185274(A320659(3*n+1))+A157424(n+1)`
-/

namespace A144961.P11383903782179821184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185274 (A320659 (3 * n + 1)).toNat + A157424 (n + 1)

end

end A144961.P11383903782179821184

namespace A144961

/-- `A185274(A320659(3*n+1))+A157424(n+1)` -/
def P11383903782179821184.Spec : Prop :=
  ∀ n, P11383903782179821184.a n = A144961 n

end A144961

/-! ## A144961.P10776370902628918534

`A145765(n*A046094(a(n-1)^a(n-1)+1)+1)` with `a(0)=1`
-/

namespace A144961.P10776370902628918534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A145765 ((n : ℤ) * A046094 (SequenceMachineLib.roundAway ((a (n - 1) : ℚ) ^ (a (n - 1) : ℤ) + 1)).toNat + 1).toNat

end

end A144961.P10776370902628918534

namespace A144961

/-- `A145765(n*A046094(a(n-1)^a(n-1)+1)+1)` -/
def P10776370902628918534.Spec : Prop :=
  ∀ n, P10776370902628918534.a n = A144961 n

end A144961

/-! ## A144961.P8303863491957694295

`A145765(n+1)+A102683(A262616(n))`
-/

namespace A144961.P8303863491957694295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145765 (n + 1) + A102683 (A262616 n).toNat

end

end A144961.P8303863491957694295

namespace A144961

/-- `A145765(n+1)+A102683(A262616(n))` -/
def P8303863491957694295.Spec : Prop :=
  ∀ n, P8303863491957694295.a n = A144961 n

end A144961

/-!
# A144962: Eigentriangle, row sums = A000084.

The programs for A144962, there is no canonical definition to state claims against.
-/

/-! ## A144962.P11592763205133548802

`A152736(n+1)-A007030(A106240(n+1))`
-/

namespace A144962.P11592763205133548802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152736 (n + 1) - A007030 (A106240 (n + 1)).toNat

end

end A144962.P11592763205133548802

/-! ## A144962.P4895939880956733366

`and(A152736(n+1), A152755(A152728(n+2)))`
-/

namespace A144962.P4895939880956733366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A152736 (n + 1)) (A152755 (A152728 (n + 2)).toNat)

end

end A144962.P4895939880956733366

/-! ## A144962.P16039595446237427160

`A073210(A152736(n+1)%A304677(2*(n+1)))`
-/

namespace A144962.P16039595446237427160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073210 (Int.tmod (A152736 (n + 1)) (A304677 (2 * (n + 1)))).toNat

end

end A144962.P16039595446237427160

/-!
# A144964: Number of groves of degree n.

The programs for A144964, the canonical program `A144964.P8698337924137114216` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144964 has offset 1).

The definition of A144964 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144964.P8698337924137114216

`2^A000108(n+1)-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A144964

/-- `2^A000108(n+1)-1` -/
def P8698337924137114216.Spec : Prop :=
  ∀ n, P8698337924137114216.a n = (A144964 (n + 1) : ℚ)

end A144964

/-!
# A144965: a(n) = 4*n*(4*n^2 + 1).

The programs for A144965, the canonical program `A144965.P16257968433978150562` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144965 has offset 0).

The definition of A144965 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*n*(4*n²+1)` (program `A144965.P16257968433978150562`, by `A144965.P16257968433978150562.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A144965.P16257968433978150562

`4*n*(4*n²+1)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144965

/-- `4*n*(4*n²+1)` -/
def P16257968433978150562.Spec : Prop :=
  ∀ n, (P16257968433978150562.a n : ℤ) = A144965 n

theorem P16257968433978150562.correct : P16257968433978150562.Spec := by
  intro n
  simp only [A144965]

end A144965

/-! ## A144965.P3418971996753975770

`ogf((20x+56x^2+20x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A144965.P3418971996753975770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 20, 56, 20] [1, -4, 6, -4, 1] n

end

end A144965.P3418971996753975770

namespace A144965

/-- `ogf((20x+56x^2+20x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3418971996753975770.Spec : Prop :=
  ∀ n, P3418971996753975770.a n = A144965 n

/-- Found by the tactic `generating_function`. -/
theorem P3418971996753975770.correct : P3418971996753975770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A144965, Nat.add_sub_cancel, A144965.P3418971996753975770.a, A144965.P16257968433978150562.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A144965

/-! ## A144965.P6301429586184700658

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=20, a(2)=136, a(3)=444`
-/

namespace A144965.P6301429586184700658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 20, 136, 444] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A144965.P6301429586184700658

namespace A144965

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P6301429586184700658.Spec : Prop :=
  ∀ n, P6301429586184700658.a n = A144965 n

/-- Found by the tactic `recursion_induction`. -/
theorem P6301429586184700658.correct : P6301429586184700658.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A144965, Nat.add_sub_cancel, A144965.P6301429586184700658.a, A144965.P16257968433978150562.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A144965, Nat.add_sub_cancel, A144965.P6301429586184700658.a, A144965.P16257968433978150562.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A144965

/-! ## A144965.P12488255755163909897

`or(4, (4*n)²)*n`
-/

namespace A144965.P12488255755163909897
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 4 ((4 * n) ^ 2) * n

end

end A144965.P12488255755163909897

namespace A144965

/-- `or(4, (4*n)²)*n` -/
def P12488255755163909897.Spec : Prop :=
  ∀ n, (P12488255755163909897.a n : ℤ) = A144965 n

end A144965

/-! ## A144965.P10944098324801855259

`xor(4, (4*n)²)*n`
-/

namespace A144965.P10944098324801855259
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 ((4 * n) ^ 2) * n

end

end A144965.P10944098324801855259

namespace A144965

/-- `xor(4, (4*n)²)*n` -/
def P10944098324801855259.Spec : Prop :=
  ∀ n, (P10944098324801855259.a n : ℤ) = A144965 n

end A144965

/-! ## A144965.P4994416650936420866

`floor(2/acot(2*n)^3)`
-/

namespace A144965.P4994416650936420866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (2 * n : ℝ) ^ 3⌋

end

end A144965.P4994416650936420866

namespace A144965

/-- `floor(2/acot(2*n)^3)` -/
def P4994416650936420866.Spec : Prop :=
  ∀ n, P4994416650936420866.a n = A144965 n

end A144965

/-! ## A144965.P8853969930718853839

`lcm(2, 2*((2*n)^3+2*n))`
-/

namespace A144965.P8853969930718853839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (2 * ((2 * n) ^ 3 + 2 * n))

end

end A144965.P8853969930718853839

namespace A144965

/-- `lcm(2, 2*((2*n)^3+2*n))` -/
def P8853969930718853839.Spec : Prop :=
  ∀ n, (P8853969930718853839.a n : ℤ) = A144965 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P8853969930718853839.correct : P8853969930718853839.Spec := by
  intro n
  simp only [A144965, Nat.add_sub_cancel, A144965.P8853969930718853839.a, A144965.P16257968433978150562.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A144965

/-! ## A144965.P6063168633463744736

`16*n*∑[a(n-1)+8]/4` with `a(0)=1, a(1)=4`
-/

namespace A144965.P6063168633463744736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((16 * (n * (∑ j ∈ Finset.range (n + 1), f1 j)) : ℕ) : ℚ) / 4

end

end A144965.P6063168633463744736

namespace A144965

/-- `16*n*∑[a(n-1)+8]/4` -/
def P6063168633463744736.Spec : Prop :=
  ∀ n, P6063168633463744736.a n = (A144965 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P6063168633463744736.correct : P6063168633463744736.Spec := by
  sequence_tactic Tactics.keepers_merged [A144965] [A144965.P6063168633463744736.f1, A144965.P6063168633463744736.a, A144965.P16257968433978150562.a] []

end A144965

/-! ## A144965.P4478100708546931769

`floor(A117216(n)/2)`
-/

namespace A144965.P4478100708546931769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A117216 n : ℚ) / 2⌋

end

end A144965.P4478100708546931769

namespace A144965

/-- `floor(A117216(n)/2)` -/
def P4478100708546931769.Spec : Prop :=
  ∀ n, P4478100708546931769.a n = A144965 n

end A144965

/-! ## A144965.P12251780358591147619

`A144138(n)+A008511(n)`
-/

namespace A144965.P12251780358591147619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144138 n + A008511 n

end

end A144965.P12251780358591147619

namespace A144965

/-- `A144138(n)+A008511(n)` -/
def P12251780358591147619.Spec : Prop :=
  ∀ n, P12251780358591147619.a n = A144965 n

/-- Found by the tactic `unfold_references`. -/
theorem P12251780358591147619.correct : P12251780358591147619.Spec := by
  intro n
  simp only [A144965, Nat.add_sub_cancel, A144965.P12251780358591147619.a, A144965.P16257968433978150562.a, A008511, A008511.P7740195990433937030.a, A144138, A144138.P7220908367457548337.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144965

/-! ## A144965.P11381659579546673467

`A007900(n)-A008574(n)`
-/

namespace A144965.P11381659579546673467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007900 n - A008574 n

end

end A144965.P11381659579546673467

namespace A144965

/-- `A007900(n)-A008574(n)` -/
def P11381659579546673467.Spec : Prop :=
  ∀ n, P11381659579546673467.a n = A144965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11381659579546673467.correct : P11381659579546673467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144965] [A144965.P11381659579546673467.a, A144965.P16257968433978150562.a] [A007900, A007900.P7399224632115445586.a, A008574, A008574.P1300280032690682112.a]

end A144965

/-! ## A144965.P7170294875088003787

`A019560(n)-A001386(n)`
-/

namespace A144965.P7170294875088003787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019560 n - A001386 n

end

end A144965.P7170294875088003787

namespace A144965

/-- `A019560(n)-A001386(n)` -/
def P7170294875088003787.Spec : Prop :=
  ∀ n, P7170294875088003787.a n = A144965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7170294875088003787.correct : P7170294875088003787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144965] [A144965.P7170294875088003787.a, A144965.P16257968433978150562.a] [A001386, A001386.P3145657325654465222.a, A019560, A019560.P6308997098226011224.a, A008412, A008412.P13878766666542366952.a, A035471, A035471.P11443095032712327449.a, A005899, A005899.P4162979677913820766.a]

end A144965

/-! ## A144965.P1853869103838644924

`A271636(n)-A008590(n)`
-/

namespace A144965.P1853869103838644924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271636 n - A008590 n

end

end A144965.P1853869103838644924

namespace A144965

/-- `A271636(n)-A008590(n)` -/
def P1853869103838644924.Spec : Prop :=
  ∀ n, P1853869103838644924.a n = A144965 n

/-- Found by the tactic `unfold_references`. -/
theorem P1853869103838644924.correct : P1853869103838644924.Spec := by
  intro n
  simp only [A144965, Nat.add_sub_cancel, A144965.P1853869103838644924.a, A144965.P16257968433978150562.a, A008590, A008590.P15621076316638553644.a, A271636, A271636.P3875615987854989896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144965

/-! ## A144965.P3035817979544086204

`A272130(n)-A158187(n)`
-/

namespace A144965.P3035817979544086204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272130 n - A158187 n

end

end A144965.P3035817979544086204

namespace A144965

/-- `A272130(n)-A158187(n)` -/
def P3035817979544086204.Spec : Prop :=
  ∀ n, P3035817979544086204.a n = A144965 n

/-- Found by the tactic `unfold_references`. -/
theorem P3035817979544086204.correct : P3035817979544086204.Spec := by
  intro n
  simp only [A144965, Nat.add_sub_cancel, A144965.P3035817979544086204.a, A144965.P16257968433978150562.a, A158187, A158187.P2080251887677523797.a, A272130, A272130.P8084678550180586502.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144965

/-! ## A144965.P10084100005870695840

`A173200(n+1)+A118465(n)`
-/

namespace A144965.P10084100005870695840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173200 (n + 1) + A118465 n

end

end A144965.P10084100005870695840

namespace A144965

/-- `A173200(n+1)+A118465(n)` -/
def P10084100005870695840.Spec : Prop :=
  ∀ n, P10084100005870695840.a n = A144965 n

/-- Found by the tactic `unfold_references`. -/
theorem P10084100005870695840.correct : P10084100005870695840.Spec := by
  intro n
  simp only [A144965, Nat.add_sub_cancel, A144965.P10084100005870695840.a, A144965.P16257968433978150562.a, A118465, A118465.P10404194839924419518.a, A173200, A173200.P5174319977372624570.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144965

/-! ## A144965.P12191122908422540422

`A101098(n+1)-A008532(n)`
-/

namespace A144965.P12191122908422540422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101098 (n + 1) - A008532 n

end

end A144965.P12191122908422540422

namespace A144965

/-- `A101098(n+1)-A008532(n)` -/
def P12191122908422540422.Spec : Prop :=
  ∀ n, P12191122908422540422.a n = A144965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12191122908422540422.correct : P12191122908422540422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144965] [A144965.P12191122908422540422.a, A144965.P16257968433978150562.a] [A008532, A008532.P7941238656224235068.a, A101098, A101098.P11972583627002305406.a]

end A144965

/-! ## A144965.P1722662148939625896

`A046142(n+1)-A158480(n)`
-/

namespace A144965.P1722662148939625896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046142 (n + 1) - A158480 n

end

end A144965.P1722662148939625896

namespace A144965

/-- `A046142(n+1)-A158480(n)` -/
def P1722662148939625896.Spec : Prop :=
  ∀ n, P1722662148939625896.a n = A144965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1722662148939625896.correct : P1722662148939625896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A144965] [A144965.P1722662148939625896.a, A144965.P16257968433978150562.a] [A046142, A046142.P862032000347106236.a, A158480, A158480.P3708911020539906385.a]

end A144965

/-! ## A144965.P17466331968353638444

`A341043(n+1)-A194454(n)`
-/

namespace A144965.P17466331968353638444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341043 (n + 1) - A194454 n

end

end A144965.P17466331968353638444

namespace A144965

/-- `A341043(n+1)-A194454(n)` -/
def P17466331968353638444.Spec : Prop :=
  ∀ n, P17466331968353638444.a n = A144965 n

/-- Found by the tactic `unfold_references`. -/
theorem P17466331968353638444.correct : P17466331968353638444.Spec := by
  intro n
  simp only [A144965, Nat.add_sub_cancel, A144965.P17466331968353638444.a, A144965.P16257968433978150562.a, A194454, A194454.P11085170661089486753.a, A341043, A341043.P13276608249437996011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144965

/-! ## A144965.P2505249317513910842

`A193250(n+1)-A381424(n)`
-/

namespace A144965.P2505249317513910842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193250 (n + 1) - A381424 n

end

end A144965.P2505249317513910842

namespace A144965

/-- `A193250(n+1)-A381424(n)` -/
def P2505249317513910842.Spec : Prop :=
  ∀ n, P2505249317513910842.a n = A144965 n

/-- Found by the tactic `unfold_references`. -/
theorem P2505249317513910842.correct : P2505249317513910842.Spec := by
  intro n
  simp only [A144965, Nat.add_sub_cancel, A144965.P2505249317513910842.a, A144965.P16257968433978150562.a, A193250, A193250.P11851534502741015744.a, A381424, A381424.P8520062412915218701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144965

/-! ## A144965.P14965748684193463301

`A008586(n)+A000290(n)*A008598(n)`
-/

namespace A144965.P14965748684193463301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 n + A000290 n * A008598 n

end

end A144965.P14965748684193463301

namespace A144965

/-- `A008586(n)+A000290(n)*A008598(n)` -/
def P14965748684193463301.Spec : Prop :=
  ∀ n, P14965748684193463301.a n = A144965 n

/-- Found by the tactic `unfold_references`. -/
theorem P14965748684193463301.correct : P14965748684193463301.Spec := by
  intro n
  simp only [A144965, Nat.add_sub_cancel, A144965.P14965748684193463301.a, A144965.P16257968433978150562.a, A000290, A000290.P12206242496348924484.a, A008586, A008586.P15642444062404201100.a, A008598, A008598.P6226039880973179911.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144965

/-!
# A144966: Square array T(n,k) read by antidiagonals up. A055615 interleaved with k-1 zeros in each column. Redheffer type matrix.

The programs for A144966, there is no canonical definition to state claims against.
-/

/-! ## A144966.P15179413260456767067

`A010766(n+1)*A143142(n+1)`
-/

namespace A144966.P15179413260456767067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (n + 1) * A143142 (n + 1)

end

end A144966.P15179413260456767067

/-! ## A144966.P8934305661228566001

`A112543(n+1)*A143142(n+1)`
-/

namespace A144966.P8934305661228566001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112543 (n + 1) * A143142 (n + 1)

end

end A144966.P8934305661228566001

/-! ## A144966.P1115854430703364577

`abs(A174557(n+1))*A143142(n+1)`
-/

namespace A144966.P1115854430703364577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A174557 (n + 1)| * A143142 (n + 1)

end

end A144966.P1115854430703364577

/-! ## A144966.P17531583376377426195

`A055615(A010766(n+1))*A174856(n+1)`
-/

namespace A144966.P17531583376377426195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055615 (A010766 (n + 1)).toNat * A174856 (n + 1)

end

end A144966.P17531583376377426195

/-! ## A144966.P18429972306074177511

`A055615(A112543(n+1))*A174856(n+1)`
-/

namespace A144966.P18429972306074177511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055615 (A112543 (n + 1)).toNat * A174856 (n + 1)

end

end A144966.P18429972306074177511

/-! ## A144966.P8408814417307522175

`A002260(A286157(n+1))*A143142(n+1)`
-/

namespace A144966.P8408814417307522175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A286157 (n + 1)).toNat * A143142 (n + 1)

end

end A144966.P8408814417307522175

/-! ## A144966.P7498657913516805356

`A074712(n+1)/A002260(n+1)*A143142(n+1)`
-/

namespace A144966.P7498657913516805356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074712 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ) * (A143142 (n + 1) : ℚ)

end

end A144966.P7498657913516805356

/-!
# A144967: Semiprimes n such that n + 1 is divisible by the sum of decimal digits of n.

The programs for A144967, there is no canonical definition to state claims against.
-/

/-! ## A144967.P9137364537722983303

`filter[A144980(n+1), A064911(#)]`
-/

namespace A144967.P9137364537722983303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A144967.P9137364537722983303

/-! ## A144967.P5419767092766013028

`filter[A144980(n+2), A383575(#)]`
-/

namespace A144967.P5419767092766013028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144980 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A383575 (f1 j).toNat = 1) n)

end

end A144967.P5419767092766013028

/-! ## A144967.P4017128073172320598

`∩[A001358(n+1), A144980(n+1)]`
-/

namespace A144967.P4017128073172320598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144967.P4017128073172320598

/-! ## A144967.P11759973197260772614

`∩[A077136(n+1), A144980(n+1)]`
-/

namespace A144967.P11759973197260772614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144967.P11759973197260772614

/-! ## A144967.P17320118770140334556

`∩[A144980(n+1), A323644(n+1)]`
-/

namespace A144967.P17320118770140334556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144967.P17320118770140334556

/-!
# A144968: Number of squares between consecutive cubes.

The programs for A144968, the canonical program `A144968.P16988999501329018116` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144968 has offset 0).

The definition of A144968 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A144968.P16988999501329018116

`ceil((n+1)^(3/2))-ceil(n^(3/2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144968

/-- `ceil((n+1)^(3/2))-ceil(n^(3/2))` -/
def P16988999501329018116.Spec : Prop :=
  ∀ n, P16988999501329018116.a n = A144968 n

theorem P16988999501329018116.correct : P16988999501329018116.Spec := by
  intro n
  simp only [A144968]

end A144968

/-! ## A144968.P1735493954450245370

`Δ[ceil(n*sqrt(and(n, n)))]`
-/

namespace A144968.P1735493954450245370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * Real.sqrt (Nat.land n n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144968.P1735493954450245370

namespace A144968

/-- `Δ[ceil(n*sqrt(and(n, n)))]` -/
def P1735493954450245370.Spec : Prop :=
  ∀ n, P1735493954450245370.a n = A144968 n

end A144968

/-! ## A144968.P6624922437076964033

`Δ[ceil(n*sqrt(or(n, n)))]`
-/

namespace A144968.P6624922437076964033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * Real.sqrt (Nat.lor n n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144968.P6624922437076964033

namespace A144968

/-- `Δ[ceil(n*sqrt(or(n, n)))]` -/
def P6624922437076964033.Spec : Prop :=
  ∀ n, P6624922437076964033.a n = A144968 n

end A144968

/-! ## A144968.P15804020780878621815

`Δ[or(ceil(n^(3/2)), char[1])]`
-/

namespace A144968.P15804020780878621815
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌈(n : ℝ) ^ ((3 : ℚ) / 2 : ℝ)⌉ ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144968.P15804020780878621815

namespace A144968

/-- `Δ[or(ceil(n^(3/2)), char[1])]` -/
def P15804020780878621815.Spec : Prop :=
  ∀ n, P15804020780878621815.a n = A144968 n

end A144968

/-! ## A144968.P12162913014161934414

`Δ[ceil(n*sqrt(n))]%(n+2)`
-/

namespace A144968.P12162913014161934414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * Real.sqrt (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (n + 2 : ℤ)

end

end A144968.P12162913014161934414

namespace A144968

/-- `Δ[ceil(n*sqrt(n))]%(n+2)` -/
def P12162913014161934414.Spec : Prop :=
  ∀ n, P12162913014161934414.a n = A144968 n

end A144968

/-! ## A144968.P16748439704247599686

`Δ[ceil(n^(3/2))%∑[n+1]]`
-/

namespace A144968.P16748439704247599686
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈(n : ℝ) ^ ((3 : ℚ) / 2 : ℝ)⌉ ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144968.P16748439704247599686

namespace A144968

/-- `Δ[ceil(n^(3/2))%∑[n+1]]` -/
def P16748439704247599686.Spec : Prop :=
  ∀ n, P16748439704247599686.a n = A144968 n

end A144968

/-! ## A144968.P1855741152459671155

`Δ[A185549(n)]`
-/

namespace A144968.P1855741152459671155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185549 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144968.P1855741152459671155

namespace A144968

/-- `Δ[A185549(n)]` -/
def P1855741152459671155.Spec : Prop :=
  ∀ n, P1855741152459671155.a n = A144968 n

/-- Found by the tactic `unfold_references`. -/
theorem P1855741152459671155.correct : P1855741152459671155.Spec := by
  intro n
  simp only [A144968, Nat.add_sub_cancel, A144968.P1855741152459671155.f1, A144968.P1855741152459671155.a, A144968.P16988999501329018116.a, A185549, A185549.P17028341597429184017.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A144968

/-! ## A144968.P9970727243039242259

`Δ[sqrt(A077115(n))]`
-/

namespace A144968.P9970727243039242259
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A077115 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144968.P9970727243039242259

namespace A144968

/-- `Δ[sqrt(A077115(n))]` -/
def P9970727243039242259.Spec : Prop :=
  ∀ n, P9970727243039242259.a n = (A144968 n : ℝ)

end A144968

/-! ## A144968.P1975679466133994648

`Δ[n²-A084535(n)]`
-/

namespace A144968.P1975679466133994648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A084535 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A144968.P1975679466133994648

namespace A144968

/-- `Δ[n²-A084535(n)]` -/
def P1975679466133994648.Spec : Prop :=
  ∀ n, P1975679466133994648.a n = A144968 n

end A144968

/-! ## A144968.P5005008996629808049

`runs[floor(root(n, 3)²)]`
-/

namespace A144968.P5005008996629808049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℝ) ^ (1 / (3 : ℝ))) ^ 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A144968.P5005008996629808049

namespace A144968

/-- `runs[floor(root(n, 3)²)]` -/
def P5005008996629808049.Spec : Prop :=
  ∀ n, (P5005008996629808049.a n : ℤ) = A144968 n

end A144968

/-!
# A144969: Stirling numbers of second kind S(n,n-6).

The programs for A144969, the canonical program `A144969.P15158922341314194968` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144969 has offset 6).

The definition of A144969 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A144969.P15158922341314194968

`∑[n*∑[n*A001298(n)]]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A144969

/-- `∑[n*∑[n*A001298(n)]]` -/
def P15158922341314194968.Spec : Prop :=
  ∀ n, P15158922341314194968.a n = A144969 (n + 6)

theorem P15158922341314194968.correct : P15158922341314194968.Spec := by
  intro n
  simp only [A144969, Nat.add_sub_cancel]

end A144969

/-! ## A144969.P17141229533565435144

`A106800(A000124(n+6)+5)`
-/

namespace A144969.P17141229533565435144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106800 (A000124 (n + 6) + 5).toNat

end

end A144969.P17141229533565435144

namespace A144969

/-- `A106800(A000124(n+6)+5)` -/
def P17141229533565435144.Spec : Prop :=
  ∀ n, P17141229533565435144.a n = A144969 (n + 6)

end A144969

/-! ## A144969.P3619852055684080329

`A048993(C(n+7, 2)+n)`
-/

namespace A144969.P3619852055684080329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (Nat.choose (n + 7) 2 + n)

end

end A144969.P3619852055684080329

namespace A144969

/-- `A048993(C(n+7, 2)+n)` -/
def P3619852055684080329.Spec : Prop :=
  ∀ n, P3619852055684080329.a n = A144969 (n + 6)

end A144969

/-!
# A144970: Integers in the sequence of rationals defined by b(1) = 61, b(n) = b(n-1) + (n+60)/n for n > 1.

The programs for A144970, there is no canonical definition to state claims against.
-/

/-! ## A144970.P6488561745273634038

`a(n-1)` with `a(0)=61, a(1)=92, a(2)=113, a(3)=129, a(4)=142, a(5)=153`
-/

namespace A144970.P6488561745273634038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [61, 92, 113, 129, 142, 153] fun n a =>
  a (n - 1)

end

end A144970.P6488561745273634038

/-!
# A144972: Power-6-free numbers: numbers whose exponents in their prime factorization are all less than 6.

The programs for A144972, the canonical program `A144972.P15925471554680666026` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144972 has offset 1).

The definition of A144972 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9831 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A144972.P15925471554680666026

`record[A073353(n+1)-A015052(n+1)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A144972

/-- `record[A073353(n+1)-A015052(n+1)]` -/
def P15925471554680666026.Spec : Prop :=
  ∀ n, P15925471554680666026.a n = A144972 (n + 1)

theorem P15925471554680666026.correct : P15925471554680666026.Spec := by
  intro n
  simp only [A144972, Nat.add_sub_cancel]

end A144972

/-! ## A144972.P13063924038579490760

`record[(n+1)/A061704(A000188(n+1))]`
-/

namespace A144972.P13063924038579490760
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A061704 (A000188 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144972.P13063924038579490760

namespace A144972

/-- `record[(n+1)/A061704(A000188(n+1))]` -/
def P13063924038579490760.Spec : Prop :=
  ∀ n, P13063924038579490760.a n = (A144972 (n + 1) : ℚ)

end A144972

/-! ## A144972.P6905314981772123043

`record[A064549(n+1)/A015052(n+1)]`
-/

namespace A144972.P6905314981772123043
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064549 (n + 1) : ℚ) / (A015052 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144972.P6905314981772123043

namespace A144972

/-- `record[A064549(n+1)/A015052(n+1)]` -/
def P6905314981772123043.Spec : Prop :=
  ∀ n, P6905314981772123043.a n = (A144972 (n + 1) : ℚ)

end A144972

/-! ## A144972.P4841908420738104676

`record[n+1-A297246(A007318(xor(n, n+1)))]`
-/

namespace A144972.P4841908420738104676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A297246 (A007318 (Nat.xor n (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A144972.P4841908420738104676

namespace A144972

/-- `record[n+1-A297246(A007318(xor(n, n+1)))]` -/
def P4841908420738104676.Spec : Prop :=
  ∀ n, P4841908420738104676.a n = A144972 (n + 1)

end A144972

/-! ## A144972.P15252661165486034687

`∪[A138591(n+1), A337945(A383099(n+1))]`
-/

namespace A144972.P15252661165486034687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337945 (A383099 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A144972.P15252661165486034687

namespace A144972

/-- `∪[A138591(n+1), A337945(A383099(n+1))]` -/
def P15252661165486034687.Spec : Prop :=
  ∀ n, (P15252661165486034687.a n : ℤ) = A144972 (n + 1)

end A144972

/-! ## A144972.P10493817317776295182

`∪[A355529(n+1)-1, A007412(n+1)]`
-/

namespace A144972.P10493817317776295182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355529 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A144972.P10493817317776295182

namespace A144972

/-- `∪[A355529(n+1)-1, A007412(n+1)]` -/
def P10493817317776295182.Spec : Prop :=
  ∀ n, (P10493817317776295182.a n : ℤ) = A144972 (n + 1)

end A144972

/-! ## A144972.P11053541163173322814

`A048766(A048766(A193416(A400004((n+1)²))))+n`
-/

namespace A144972.P11053541163173322814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A048766 (A193416 (A400004 ((n + 1) ^ 2)).toNat).toNat).toNat + (n : ℤ)

end

end A144972.P11053541163173322814

namespace A144972

/-- `A048766(A048766(A193416(A400004((n+1)²))))+n` -/
def P11053541163173322814.Spec : Prop :=
  ∀ n, P11053541163173322814.a n = A144972 (n + 1)

end A144972

/-!
# A144974: Centered heptagonal prime numbers.

The programs for A144974, the canonical program `A144974.P12476128538530691024` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144974 has offset 1).

The definition of A144974 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A144974.P12476128538530691024

`p?[∑[7*n]+1]`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A144974

/-- `p?[∑[7*n]+1]` -/
def P12476128538530691024.Spec : Prop :=
  ∀ n, (P12476128538530691024.a n : ℤ) = A144974 (n + 1)

theorem P12476128538530691024.correct : P12476128538530691024.Spec := by
  intro n
  simp only [A144974, Nat.add_sub_cancel]

end A144974

/-! ## A144974.P4571743073150813653

`or(1, p?[a(n-1)+7*n])` with `a(0)=1`
-/

namespace A144974.P4571743073150813653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 7 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A144974.P4571743073150813653

namespace A144974

/-- `or(1, p?[a(n-1)+7*n])` -/
def P4571743073150813653.Spec : Prop :=
  ∀ n, (P4571743073150813653.a n : ℤ) = A144974 (n + 1)

end A144974

/-! ## A144974.P9126126270116965139

`∩[A045465(n+1), A069099(n+1)]`
-/

namespace A144974.P9126126270116965139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144974.P9126126270116965139

namespace A144974

/-- `∩[A045465(n+1), A069099(n+1)]` -/
def P9126126270116965139.Spec : Prop :=
  ∀ n, (P9126126270116965139.a n : ℤ) = A144974 (n + 1)

end A144974

/-! ## A144974.P8143487709862600955

`∩[A069099(n+1), A140444(n+1)]`
-/

namespace A144974.P8143487709862600955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140444 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144974.P8143487709862600955

namespace A144974

/-- `∩[A069099(n+1), A140444(n+1)]` -/
def P8143487709862600955.Spec : Prop :=
  ∀ n, (P8143487709862600955.a n : ℤ) = A144974 (n + 1)

end A144974

/-! ## A144974.P1800982191941273480

`∩[A045465(n+1), A362869(n+1)]`
-/

namespace A144974.P1800982191941273480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144974.P1800982191941273480

namespace A144974

/-- `∩[A045465(n+1), A362869(n+1)]` -/
def P1800982191941273480.Spec : Prop :=
  ∀ n, (P1800982191941273480.a n : ℤ) = A144974 (n + 1)

end A144974

/-! ## A144974.P9907216367934929338

`∩[A140444(n+1), A362869(n+1)]`
-/

namespace A144974.P9907216367934929338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144974.P9907216367934929338

namespace A144974

/-- `∩[A140444(n+1), A362869(n+1)]` -/
def P9907216367934929338.Spec : Prop :=
  ∀ n, (P9907216367934929338.a n : ℤ) = A144974 (n + 1)

end A144974

/-! ## A144974.P16487862231041497253

`∩[A045381(n+1), A069099(n+1)]`
-/

namespace A144974.P16487862231041497253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144974.P16487862231041497253

namespace A144974

/-- `∩[A045381(n+1), A069099(n+1)]` -/
def P16487862231041497253.Spec : Prop :=
  ∀ n, (P16487862231041497253.a n : ℤ) = A144974 (n + 1)

end A144974

/-! ## A144974.P8873765051746183440

`∩[A045391(n+1), A069099(n+1)]`
-/

namespace A144974.P8873765051746183440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045391 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144974.P8873765051746183440

namespace A144974

/-- `∩[A045391(n+1), A069099(n+1)]` -/
def P8873765051746183440.Spec : Prop :=
  ∀ n, (P8873765051746183440.a n : ℤ) = A144974 (n + 1)

end A144974

/-!
# A144975: Centered heptagonal twin prime numbers.

The programs for A144975, there is no canonical definition to state claims against.
-/

/-! ## A144975.P4388294476766029664

`∩[A171688(n+1), a(n-1)+7*n]` with `a(0)=1`
-/

namespace A144975.P4388294476766029664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171688 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + 7 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A144975.P4388294476766029664

/-! ## A144975.P16346878529337091071

`∩[A171821(n+1), a(n-1)+7*n]` with `a(0)=1`
-/

namespace A144975.P16346878529337091071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171821 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + 7 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A144975.P16346878529337091071

/-! ## A144975.P9165307420594110335

`∩[A001097(n+1), A069099(n+1)]`
-/

namespace A144975.P9165307420594110335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144975.P9165307420594110335

/-! ## A144975.P17835200676942424376

`∩[A069099(n+1), A265760(n+1)]`
-/

namespace A144975.P17835200676942424376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144975.P17835200676942424376

/-! ## A144975.P5670369238198231636

`∩[A069099(n+1), A077800(n+3)]`
-/

namespace A144975.P5670369238198231636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077800 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144975.P5670369238198231636

/-!
# A144976: Nonsquarefree numbers k such that k is divisible by the maximal exponent in the prime factorization of k.

The programs for A144976, the canonical program `A144976.P14905662630367446898` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A144976 has offset 1).

The definition of A144976 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2838 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A144976.P14905662630367446898

`filter[A336064(1+n), A087049(#)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A144976

/-- `filter[A336064(1+n), A087049(#)]` -/
def P14905662630367446898.Spec : Prop :=
  ∀ n, P14905662630367446898.a n = A144976 (n + 1)

theorem P14905662630367446898.correct : P14905662630367446898.Spec := by
  intro n
  simp only [A144976, Nat.add_sub_cancel]

end A144976

/-! ## A144976.P8106705869711456990

`∩[A013929(n+1), A336064(n+1)]`
-/

namespace A144976.P8106705869711456990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336064 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144976.P8106705869711456990

namespace A144976

/-- `∩[A013929(n+1), A336064(n+1)]` -/
def P8106705869711456990.Spec : Prop :=
  ∀ n, (P8106705869711456990.a n : ℤ) = A144976 (n + 1)

end A144976

/-! ## A144976.P3610168044473792686

`∩[A137257(n+1), A336064(n+1)]`
-/

namespace A144976.P3610168044473792686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137257 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336064 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144976.P3610168044473792686

namespace A144976

/-- `∩[A137257(n+1), A336064(n+1)]` -/
def P3610168044473792686.Spec : Prop :=
  ∀ n, (P3610168044473792686.a n : ℤ) = A144976 (n + 1)

end A144976

/-! ## A144976.P12338673664496859716

`∩[A162966(n+1), A336064(n+1)]`
-/

namespace A144976.P12338673664496859716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336064 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144976.P12338673664496859716

namespace A144976

/-- `∩[A162966(n+1), A336064(n+1)]` -/
def P12338673664496859716.Spec : Prop :=
  ∀ n, (P12338673664496859716.a n : ℤ) = A144976 (n + 1)

end A144976

/-! ## A144976.P4028974475772114878

`∩[A336064(n+1), A368715(n+1)]`
-/

namespace A144976.P4028974475772114878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336064 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368715 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A144976.P4028974475772114878

namespace A144976

/-- `∩[A336064(n+1), A368715(n+1)]` -/
def P4028974475772114878.Spec : Prop :=
  ∀ n, (P4028974475772114878.a n : ℤ) = A144976 (n + 1)

end A144976

/-! ## A144976.P5021749301142347486

`filter[A336064(n+1), A107078(#)]`
-/

namespace A144976.P5021749301142347486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336064 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107078 (f1 j).toNat = 1) n)

end

end A144976.P5021749301142347486

namespace A144976

/-- `filter[A336064(n+1), A107078(#)]` -/
def P5021749301142347486.Spec : Prop :=
  ∀ n, P5021749301142347486.a n = A144976 (n + 1)

end A144976

/-!
# A144977: a(n) = A134955(n) - A134955(n-2).

The programs for A144977, there is no canonical definition to state claims against.
-/

/-! ## A144977.P14978263763902609431

`A144959(n)+Δ[A134955(n)]`
-/

namespace A144977.P14978263763902609431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134955 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144959 n + (f1 (n + 1) - f1 n)

end

end A144977.P14978263763902609431

/-! ## A144977.P15809789474046822926

`A144959(1+n)+A144959(n)`
-/

namespace A144977.P15809789474046822926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144959 (1 + n) + A144959 n

end

end A144977.P15809789474046822926

/-! ## A144977.P11056095270288508787

`A024417(A192401(n+1))`
-/

namespace A144977.P11056095270288508787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A192401 (n + 1)).toNat

end

end A144977.P11056095270288508787

/-!
# A144978: A005195(n) - A005195(n-2).

The programs for A144978, there is no canonical definition to state claims against.
-/

/-! ## A144978.P9319453143597918782

`A144958(n)+Δ[A005195(n)]`
-/

namespace A144978.P9319453143597918782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005195 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144958 n + (f1 (n + 1) - f1 n)

end

end A144978.P9319453143597918782

/-! ## A144978.P12940885922484560585

`A144958(1+n)+A144958(n)`
-/

namespace A144978.P12940885922484560585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144958 (1 + n) + A144958 n

end

end A144978.P12940885922484560585

/-! ## A144978.P17339934667390815506

`A226143(round(sqrt(A052801(n))))`
-/

namespace A144978.P17339934667390815506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226143 (SequenceMachineLib.roundAway (Real.sqrt (A052801 n : ℝ))).toNat

end

end A144978.P17339934667390815506

/-! ## A144978.P3695128472681299568

`A023193(A192981(n)+A145267(n))`
-/

namespace A144978.P3695128472681299568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A192981 n + A145267 n).toNat

end

end A144978.P3695128472681299568

/-! ## A144978.P777523653278382072

`A119341(A214958(n+1))-A331444(n)`
-/

namespace A144978.P777523653278382072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119341 (A214958 (n + 1)).toNat - A331444 n

end

end A144978.P777523653278382072

/-!
# A144980: Natural numbers k such that k+1 is divisible by the sum of the decimal digits of k.

The programs for A144980, there is no canonical definition to state claims against.
-/

/-! ## A144980.P13149945951305207057

`A160948(1+n)-1`
-/

namespace A144980.P13149945951305207057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160948 (1 + n) - 1

end

end A144980.P13149945951305207057

/-! ## A144980.P4577501923905933148

`eq[n+1, lcm(n+1, A007953(n))]`
-/

namespace A144980.P4577501923905933148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A007953 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A144980.P4577501923905933148

/-! ## A144980.P4032840696483314571

`eq[gcd(n+1, A007953(n)), A007953(n)]`
-/

namespace A144980.P4032840696483314571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A007953 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A144980.P4032840696483314571

/-! ## A144980.P163465723052352281

`A023443(A160948(n+1))`
-/

namespace A144980.P163465723052352281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A160948 (n + 1)).toNat

end

end A144980.P163465723052352281

