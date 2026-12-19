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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B006.C002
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A248600: G.f.: Sum_{n>=0} R_n(x+x*y) * x^(2*n)*y^n / (1-x-x*y)^(4*n+1) = Sum_{n>=0} Sum_{k=0..n} C(n,k)^4 * x^n*y^k, where R_n(x+x*y) equals the n-th row polynomial R_n(z) = Sum_{k=0..2*n} T(n,k)*z^k at z = x+x*y.

The programs for A248600, there is no canonical definition to state claims against.
-/

/-! ## A248600.P11933552863314398027

`A000984(A000196(n))*A187056(n)`
-/

namespace A248600.P11933552863314398027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (A000196 n).toNat * A187056 n

end

end A248600.P11933552863314398027

/-!
# A248601: Square array T(n, k) read by antidiagonals, n > 0 and k > 0: for any number n > 0, let f(n) be the function that associates k to the prime(k)-adic valuation of n (where prime(k) denotes the k-th prime); f establishes a bijection between the positive numbers and the arithmetic functions with nonnegative integer values and a finite number of nonzero values; let g be the inverse of f; T(n, k) = g(f(n) * f(k)) (where i * j denotes the Dirichlet convolution of i and j).

The programs for A248601, there is no canonical definition to state claims against.
-/

/-! ## A248601.P4511267115077259873

`A400951(A114176(n))`
-/

namespace A248601.P4511267115077259873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400951 (A114176 n).toNat

end

end A248601.P4511267115077259873

/-! ## A248601.P4787190662945434703

`A000005((A144464(n)^A244479(n))%A195670(n+1))`
-/

namespace A248601.P4787190662945434703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.tmod (SequenceMachineLib.roundAway ((A144464 n : ℚ) ^ (A244479 n : ℤ))) (A195670 (n + 1))).toNat

end

end A248601.P4787190662945434703

/-! ## A248601.P7684116049903939498

`A326075(A173887(n))+A007318(n)`
-/

namespace A248601.P7684116049903939498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326075 (A173887 n).toNat + A007318 n

end

end A248601.P7684116049903939498

/-! ## A248601.P15430869293402059685

`A000005(A144464(n)^A244479(n))`
-/

namespace A248601.P15430869293402059685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A144464 n : ℚ) ^ (A244479 n : ℤ))).toNat

end

end A248601.P15430869293402059685

/-! ## A248601.P2892934537025787889

`A014499(A008300(n))`
-/

namespace A248601.P2892934537025787889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014499 (A008300 n).toNat

end

end A248601.P2892934537025787889

/-!
# A248602: Primes p such that p^3 - 6 is prime.

The programs for A248602, there is no canonical definition to state claims against.
-/

/-! ## A248602.P304333504258524906

`p?[ceil(root(A201310(n+1), 3))]`
-/

namespace A248602.P304333504258524906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A201310 (n + 1) : ℝ) ^ (1 / (3 : ℝ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A248602.P304333504258524906

/-! ## A248602.P7559846218849781603

`A090348(A229883(n+1))`
-/

namespace A248602.P7559846218849781603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090348 (A229883 (n + 1)).toNat

end

end A248602.P7559846218849781603

/-!
# A248603: G.f. satisfies: A(x) = Sum_{n>=0} x^n * (A(x) + x^n)^n.

The programs for A248603, there is no canonical definition to state claims against.
-/

/-! ## A248603.P10337774405173665432

`A115630(A270049(n))`
-/

namespace A248603.P10337774405173665432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115630 (A270049 n).toNat

end

end A248603.P10337774405173665432

/-! ## A248603.P9866673817293176625

`A088940(A091487(n+1))`
-/

namespace A248603.P9866673817293176625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088940 (A091487 (n + 1)).toNat

end

end A248603.P9866673817293176625

/-! ## A248603.P18422088434428233529

`A281965(A148455(n+1))`
-/

namespace A248603.P18422088434428233529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281965 (A148455 (n + 1)).toNat

end

end A248603.P18422088434428233529

/-!
# A248604: Numbers a(n) which are the minimum number of moves needed in a variation of the tower of Hanoi with 4 towers and n disks.

The programs for A248604, the canonical program `A248604.P4860792976933984378` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248604 has offset 1).

The definition of A248604 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A248604.P4860792976933984378

`ogf((1-2x^2-4x^4)/(1-3x+2x^2))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248604

/-- `ogf((1-2x^2-4x^4)/(1-3x+2x^2))` -/
def P4860792976933984378.Spec : Prop :=
  ∀ n, P4860792976933984378.a n = A248604 (n + 1)

theorem P4860792976933984378.correct : P4860792976933984378.Spec := by
  intro n
  simp only [A248604, Nat.add_sub_cancel]

end A248604

/-! ## A248604.P385880418099818142

`∑[ogf((-1+2x^2+4x^4)/(-1+2x))]`
-/

namespace A248604.P385880418099818142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 0, -4] [1, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248604.P385880418099818142

namespace A248604

/-- `∑[ogf((-1+2x^2+4x^4)/(-1+2x))]` -/
def P385880418099818142.Spec : Prop :=
  ∀ n, P385880418099818142.a n = A248604 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P385880418099818142.correct : P385880418099818142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248604, Nat.add_sub_cancel, A248604.P385880418099818142.f1, A248604.P385880418099818142.a, A248604.P4860792976933984378.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -2, 0, -4] [1, -3, 2] [1] [1, -3, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -2, 0, -4] [1, -2] [1] [1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A248604

/-! ## A248604.P10772372551069262179

`2*a(n-1)-5` with `a(0)=1, a(1)=3, a(2)=5, a(3)=9`
-/

namespace A248604.P10772372551069262179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 9] fun n a =>
  2 * a (n - 1) - 5

end

end A248604.P10772372551069262179

namespace A248604

/-- `2*a(n-1)-5` -/
def P10772372551069262179.Spec : Prop :=
  ∀ n, P10772372551069262179.a n = A248604 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10772372551069262179.correct : P10772372551069262179.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248604, Nat.add_sub_cancel, A248604.P10772372551069262179.a, A248604.P4860792976933984378.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A248604

/-! ## A248604.P12542106541326203130

`a(n-1)+a(n-1)-5` with `a(0)=1, a(1)=3, a(2)=5, a(3)=9`
-/

namespace A248604.P12542106541326203130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 9] fun n a =>
  a (n - 1) + (a (n - 1) - 5)

end

end A248604.P12542106541326203130

namespace A248604

/-- `a(n-1)+a(n-1)-5` -/
def P12542106541326203130.Spec : Prop :=
  ∀ n, P12542106541326203130.a n = A248604 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12542106541326203130.correct : P12542106541326203130.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248604, Nat.add_sub_cancel, A248604.P12542106541326203130.a, A248604.P4860792976933984378.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A248604

/-! ## A248604.P4664789035671510552

`a(n-1)-(5-a(n-1))` with `a(0)=1, a(1)=3, a(2)=5, a(3)=9`
-/

namespace A248604.P4664789035671510552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 9] fun n a =>
  a (n - 1) - (5 - a (n - 1))

end

end A248604.P4664789035671510552

namespace A248604

/-- `a(n-1)-(5-a(n-1))` -/
def P4664789035671510552.Spec : Prop :=
  ∀ n, P4664789035671510552.a n = A248604 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4664789035671510552.correct : P4664789035671510552.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248604, Nat.add_sub_cancel, A248604.P4664789035671510552.a, A248604.P4860792976933984378.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A248604

/-! ## A248604.P12305638445207317715

`∑[∑[A131575(comp[2*(n+4)-2])]]`
-/

namespace A248604.P12305638445207317715
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 4) : ℤ) - 2

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 (SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248604.P12305638445207317715

namespace A248604

/-- `∑[∑[A131575(comp[2*(n+4)-2])]]` -/
def P12305638445207317715.Spec : Prop :=
  ∀ n, P12305638445207317715.a n = A248604 (n + 1)

end A248604

/-! ## A248604.P7861691635964011636

`∑[A011782(ceil(log2(2^(n-1)+n+3))-1)]`
-/

namespace A248604.P7861691635964011636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (⌈Real.logb 2 ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (n + 3 : ℚ) : ℝ)⌉ - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248604.P7861691635964011636

namespace A248604

/-- `∑[A011782(ceil(log2(2^(n-1)+n+3))-1)]` -/
def P7861691635964011636.Spec : Prop :=
  ∀ n, P7861691635964011636.a n = A248604 (n + 1)

end A248604

/-! ## A248604.P2622364906016947344

`∑[2^n/gcd(4, a(n-1))]` with `a(0)=1`
-/

namespace A248604.P2622364906016947344
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (2 ^ n : ℚ) / (Int.gcd 4 (SequenceMachineLib.roundAway (f1 (n - 1))) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248604.P2622364906016947344

namespace A248604

/-- `∑[2^n/gcd(4, a(n-1))]` -/
def P2622364906016947344.Spec : Prop :=
  ∀ n, P2622364906016947344.a n = (A248604 (n + 1) : ℚ)

end A248604

/-! ## A248604.P2248671238151785505

`∑[2^n/a(3%a(n-1))]` with `a(0)=1`
-/

namespace A248604.P2248671238151785505
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (2 ^ n : ℚ) / f1 (Int.tmod 3 (SequenceMachineLib.roundAway (f1 (n - 1)))).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248604.P2248671238151785505

namespace A248604

/-- `∑[2^n/a(3%a(n-1))]` -/
def P2248671238151785505.Spec : Prop :=
  ∀ n, P2248671238151785505.a n = (A248604 (n + 1) : ℚ)

end A248604

/-!
# A248606: Primes p such that (2*p)^3 - 3 is also prime.

The programs for A248606, there is no canonical definition to state claims against.
-/

/-! ## A248606.P12338968880628016816

`p?[A241808(n+1)]`
-/

namespace A248606.P12338968880628016816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A248606.P12338968880628016816

/-! ## A248606.P13617000972233499835

`record[A006530(A241808(2+n))]`
-/

namespace A248606.P13617000972233499835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A241808 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248606.P13617000972233499835

/-! ## A248606.P6126273740286745253

`record[A020639(A241808(n+3))]`
-/

namespace A248606.P6126273740286745253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A241808 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248606.P6126273740286745253

/-! ## A248606.P10614641078047433764

`filter[A241808(n+1), A010051(#)]`
-/

namespace A248606.P10614641078047433764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A248606.P10614641078047433764

/-! ## A248606.P8001634800267618748

`∩[A000040(n+1), A241808(n+1)]`
-/

namespace A248606.P8001634800267618748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P8001634800267618748

/-! ## A248606.P16968531053629681442

`∩[A040159(n+1), A241808(n+1)]`
-/

namespace A248606.P16968531053629681442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P16968531053629681442

/-! ## A248606.P11599039870697838766

`∩[A040161(n+1), A241808(n+1)]`
-/

namespace A248606.P11599039870697838766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P11599039870697838766

/-! ## A248606.P14895954238450146337

`∩[A040165(n+1), A241808(n+1)]`
-/

namespace A248606.P14895954238450146337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040165 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P14895954238450146337

/-! ## A248606.P4327534271167268475

`∩[A040169(n+1), A241808(n+1)]`
-/

namespace A248606.P4327534271167268475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P4327534271167268475

/-! ## A248606.P11366508341486510802

`∩[A040171(n+1), A241808(n+1)]`
-/

namespace A248606.P11366508341486510802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040171 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P11366508341486510802

/-! ## A248606.P10612663107436986049

`∩[A040177(n+1), A241808(n+1)]`
-/

namespace A248606.P10612663107436986049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P10612663107436986049

/-! ## A248606.P15604129243256198154

`∩[A040179(n+1), A241808(n+1)]`
-/

namespace A248606.P15604129243256198154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P15604129243256198154

/-! ## A248606.P8167901299265930015

`∩[A040184(n+1), A241808(n+1)]`
-/

namespace A248606.P8167901299265930015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040184 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P8167901299265930015

/-! ## A248606.P3658491740363049030

`∩[A040970(n+1), A241808(n+1)]`
-/

namespace A248606.P3658491740363049030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P3658491740363049030

/-! ## A248606.P14884497830527937633

`∩[A040972(n+1), A241808(n+1)]`
-/

namespace A248606.P14884497830527937633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P14884497830527937633

/-! ## A248606.P15457812975566052497

`∩[A040974(n+1), A241808(n+1)]`
-/

namespace A248606.P15457812975566052497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P15457812975566052497

/-! ## A248606.P2437935654230690453

`∩[A040978(n+1), A241808(n+1)]`
-/

namespace A248606.P2437935654230690453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040978 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P2437935654230690453

/-! ## A248606.P2457716014562563979

`∩[A040980(n+1), A241808(n+1)]`
-/

namespace A248606.P2457716014562563979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P2457716014562563979

/-! ## A248606.P4595029192319521067

`∩[A040982(n+1), A241808(n+1)]`
-/

namespace A248606.P4595029192319521067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248606.P4595029192319521067

/-!
# A248607: Least k such that Pi/2 - sum{2^h/((2h+1)*C(2h,h)), h = 1..k} < 1/3^n.

The programs for A248607, there is no canonical definition to state claims against.
-/

/-! ## A248607.P17352936074701157804

`floor(∑[atan(A178861(n+6))])`
-/

namespace A248607.P17352936074701157804
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A178861 (n + 6) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A248607.P17352936074701157804

/-! ## A248607.P14193950375228433446

`floor(∑[atan(A184155(n+4))])`
-/

namespace A248607.P14193950375228433446
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A184155 (n + 4) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A248607.P14193950375228433446

/-! ## A248607.P13986419968573310923

`round(∑[atan(A344085(n+2))])`
-/

namespace A248607.P13986419968573310923
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A344085 (n + 2) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A248607.P13986419968573310923

/-! ## A248607.P633560653697038542

`round(∑[atan(A109950(n+1)+n+1)])`
-/

namespace A248607.P633560653697038542
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A109950 (n + 1) + (n + 1 : ℤ) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A248607.P633560653697038542

/-! ## A248607.P2371283012400785682

`floor(∑[atan(A000926(n+6))])`
-/

namespace A248607.P2371283012400785682
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A000926 (n + 6) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A248607.P2371283012400785682

/-! ## A248607.P3305032802586636558

`ceil(∑[atan(A298305(n+1))])`
-/

namespace A248607.P3305032802586636558
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A298305 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A248607.P3305032802586636558

/-! ## A248607.P11148910082488658432

`floor(∑[atan(A342499(n+1)+6)])`
-/

namespace A248607.P11148910082488658432
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A342499 (n + 1) + 6 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A248607.P11148910082488658432

/-!
# A248608: Numbers k such that A248607(k+1) = A248607(k) + 1.

The programs for A248608, there is no canonical definition to state claims against.
-/

/-! ## A248608.P1740428945718671145

`eq[1, Δ[A248607(n+1)]]+1`
-/

namespace A248608.P1740428945718671145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248607 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A248608.P1740428945718671145

/-! ## A248608.P12726511337530459133

`∑[runs[A000034(A248607(1+n))]]`
-/

namespace A248608.P12726511337530459133
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A248607 (1 + n)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248608.P12726511337530459133

/-! ## A248608.P325407360622550434

`A000196(∑[A000040(A145190(n+1))])`
-/

namespace A248608.P325407360622550434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A145190 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A248608.P325407360622550434

/-! ## A248608.P16449044002676501004

`floor(∑[A205999(n)/A195980(n)]+n)`
-/

namespace A248608.P16449044002676501004
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205999 n : ℚ) / (A195980 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j + (n : ℚ)⌋

end

end A248608.P16449044002676501004

/-! ## A248608.P11227913522234098874

`row(A302478(∑[A001950(n+1)]))`
-/

namespace A248608.P11227913522234098874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A302478 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A248608.P11227913522234098874

/-!
# A248609: Numbers k such that A248607(k+1) = A248607(k) + 2.

The programs for A248609, there is no canonical definition to state claims against.
-/

/-! ## A248609.P17226792761160427220

`∑[runs[A248607(1+n)-n]]`
-/

namespace A248609.P17226792761160427220
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248607 (1 + n) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248609.P17226792761160427220

/-! ## A248609.P16768752277094661135

`comp[A248608(1+n)-1]+1`
-/

namespace A248609.P16768752277094661135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248608 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A248609.P16768752277094661135

/-! ## A248609.P3335146610970294158

`comp[A248607(n+1)-1]-n`
-/

namespace A248609.P3335146610970294158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248607 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A248609.P3335146610970294158

/-! ## A248609.P12828200240023893207

`runs[A248607(n+2)-n]+a(n-1)` with `a(0)=2`
-/

namespace A248609.P12828200240023893207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248607 (n + 2) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + a (n - 1)

end

end A248609.P12828200240023893207

/-! ## A248609.P9267515295929766343

`A020725(eq[2, Δ[A248607(n+1)]])`
-/

namespace A248609.P9267515295929766343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248607 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A248609.P9267515295929766343

/-! ## A248609.P5942052707900637648

`∑[runs[A000034(A248607(n+1)+n)]]`
-/

namespace A248609.P5942052707900637648
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A248607 (n + 1) + (n : ℤ)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248609.P5942052707900637648

/-! ## A248609.P4295489931873846330

`lt[A008683(Δ[A248607(n+1)]), 0]+1`
-/

namespace A248609.P4295489931873846330
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248607 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (f2 (n + 1) - f2 n).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A248609.P4295489931873846330

/-!
# A248610: Least k such that (Pi^2)/18 - sum{1/(h^2*C(2h,h)), h = 1..k} < 1/3^n.

The programs for A248610, there is no canonical definition to state claims against.
-/

/-! ## A248610.P1919161828242689280

`fp[A248612(n+1)]+1`
-/

namespace A248610.P1919161828242689280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248612 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A248610.P1919161828242689280

/-! ## A248610.P18401248357924870780

`floor(log2(A256968(n+2)+1))`
-/

namespace A248610.P18401248357924870780
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A256968 (n + 2) + 1).toNat

end

end A248610.P18401248357924870780

/-! ## A248610.P2369249618429904879

`A036042(A072706(n)+A064922(n+2))`
-/

namespace A248610.P2369249618429904879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036042 (A072706 n + A064922 (n + 2)).toNat

end

end A248610.P2369249618429904879

/-! ## A248610.P7621555855440119360

`∑[A057427(A387082(n))]`
-/

namespace A248610.P7621555855440119360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A387082 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248610.P7621555855440119360

/-! ## A248610.P8220791801268152056

`A367194(A105527(n+3))`
-/

namespace A248610.P8220791801268152056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367194 (A105527 (n + 3)).toNat

end

end A248610.P8220791801268152056

/-!
# A248611: Numbers k such that A248610(k+1) = A248610(k).

The programs for A248611, there is no canonical definition to state claims against.
-/

/-! ## A248611.P12250878168678001653

`∑[runs[A248610(1+n)-n]]`
-/

namespace A248611.P12250878168678001653
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248610 (1 + n) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248611.P12250878168678001653

/-! ## A248611.P9492726412558824456

`comp[A248612(n+1)-1]+1`
-/

namespace A248611.P9492726412558824456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248612 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A248611.P9492726412558824456

/-! ## A248611.P17346847359321951117

`comp[∪[A248612(1+n), A248621(n)]]`
-/

namespace A248611.P17346847359321951117
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248612 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248621 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A248611.P17346847359321951117

/-! ## A248611.P2298138513379338390

`comp[∪[A248598(n+1), A248612(n+1)]]`
-/

namespace A248611.P2298138513379338390
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248598 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248612 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A248611.P2298138513379338390

/-! ## A248611.P801247493976657057

`A227858(runs[A248610(n+1)-n])+a(n-1)` with `a(0)=1`
-/

namespace A248611.P801247493976657057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248610 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A227858 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) + a (n - 1)

end

end A248611.P801247493976657057

/-!
# A248612: Numbers k such that A248610(k+1) = A248610(k) + 1.

The programs for A248612, there is no canonical definition to state claims against.
-/

/-! ## A248612.P3488895938600837359

`∑[runs[A248610(1+n)]]`
-/

namespace A248612.P3488895938600837359
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248610 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248612.P3488895938600837359

/-! ## A248612.P18089524154286158085

`fp[A248610(n+1)-1]`
-/

namespace A248612.P18089524154286158085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248610 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A248612.P18089524154286158085

/-! ## A248612.P4479230915642191451

`record[A209295(Δ[A248610(n+2)])+n]`
-/

namespace A248612.P4479230915642191451
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248610 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209295 (f2 (n + 1) - f2 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248612.P4479230915642191451

/-! ## A248612.P16048892624728373844

`A070939(A047967(n)+2*n)+n+1`
-/

namespace A248612.P16048892624728373844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A047967 n + (2 * n : ℤ)).toNat + (n + 1 : ℤ)

end

end A248612.P16048892624728373844

/-! ## A248612.P632918406848250657

`A003056(∑[A347644(2*n+3)+2])`
-/

namespace A248612.P632918406848250657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347644 (2 * n + 3) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A248612.P632918406848250657

/-!
# A248614: Rank of the n-th distinct value of the Bernoulli denominators in the sequence of the denominators of the Bernoulli numbers.

The programs for A248614, there is no canonical definition to state claims against.
-/

/-! ## A248614.P17334172674120965296

`lt[A346468(1+n), 2]`
-/

namespace A248614.P17334172674120965296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346468 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A248614.P17334172674120965296

/-! ## A248614.P11500821030004770620

`record[and(n, A346467(n+1))]`
-/

namespace A248614.P11500821030004770620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (A346467 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248614.P11500821030004770620

/-! ## A248614.P13048740657342187390

`∪[n^8, ∑[A248913(n)]]`
-/

namespace A248614.P13048740657342187390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 8

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248913 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A248614.P13048740657342187390

/-! ## A248614.P12903746313113837568

`eq[1, A346468(abs(1-n)+2)]`
-/

namespace A248614.P12903746313113837568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346468 (|1 - (n : ℤ)| + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248614.P12903746313113837568

/-! ## A248614.P12898452988873739579

`∑[A248913(n)]-A248913(n)`
-/

namespace A248614.P12898452988873739579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248913 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A248913 n

end

end A248614.P12898452988873739579

/-! ## A248614.P14119695205298129898

`eq[A028310(n), A346467(n+1)]`
-/

namespace A248614.P14119695205298129898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346467 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248614.P14119695205298129898

/-! ## A248614.P3998326938624942434

`eq[A346468(n+1), A355150(n)]`
-/

namespace A248614.P3998326938624942434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355150 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248614.P3998326938624942434

/-! ## A248614.P1946478763268870878

`eq[A185048(n+1), A346467(n+1)]`
-/

namespace A248614.P1946478763268870878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185048 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346467 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248614.P1946478763268870878

/-! ## A248614.P5448682920615068924

`eq[A346468(n+1), A354807(n+1)]`
-/

namespace A248614.P5448682920615068924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354807 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248614.P5448682920615068924

/-! ## A248614.P7245072960192871046

`eq[A346468(n+1), A359196(n+1)]`
-/

namespace A248614.P7245072960192871046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359196 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248614.P7245072960192871046

/-!
# A248615: E.g.f.: Sum_{n>=0} x^n * (1 + exp(n*x))^n.

The programs for A248615, there is no canonical definition to state claims against.
-/

/-! ## A248615.P13722053409503843875

`A060968(n!²)+n`
-/

namespace A248615.P13722053409503843875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060968 (Nat.factorial n ^ 2) + (n : ℤ)

end

end A248615.P13722053409503843875

/-!
# A248616: Least number k such that k^k in base n contains all n possible digits.

The programs for A248616, there is no canonical definition to state claims against.
-/

/-! ## A248616.P7479930794368083314

`A239306(∑[n+1])`
-/

namespace A248616.P7479930794368083314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239306 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A248616.P7479930794368083314

/-!
# A248619: a(n) = (n*(n+1))^4.

The programs for A248619, the canonical program `A248619.P9491875530803965383` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248619 has offset 0).

The definition of A248619 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n*(n+1))^4` (program `A248619.P9491875530803965383`, by `A248619.P9491875530803965383.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A248619.P9491875530803965383

`(n*(n+1))^4`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248619

/-- `(n*(n+1))^4` -/
def P9491875530803965383.Spec : Prop :=
  ∀ n, (P9491875530803965383.a n : ℤ) = A248619 n

theorem P9491875530803965383.correct : P9491875530803965383.Spec := by
  intro n
  simp only [A248619]

end A248619

/-! ## A248619.P10610101394831383467

`A016744(A000217(n))`
-/

namespace A248619.P10610101394831383467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016744 (A000217 n).toNat

end

end A248619.P10610101394831383467

namespace A248619

/-- `A016744(A000217(n))` -/
def P10610101394831383467.Spec : Prop :=
  ∀ n, P10610101394831383467.a n = A248619 n

end A248619

/-! ## A248619.P1677513840423153227

`lcm(1+n, n)²²`
-/

namespace A248619.P1677513840423153227
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (1 + n) n ^ 2) ^ 2

end

end A248619.P1677513840423153227

namespace A248619

/-- `lcm(1+n, n)²²` -/
def P1677513840423153227.Spec : Prop :=
  ∀ n, (P1677513840423153227.a n : ℤ) = A248619 n

end A248619

/-! ## A248619.P8914250880332886628

`(n*xor(n, -1))²²`
-/

namespace A248619.P8914250880332886628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) * Int.xor (n : ℤ) (-1)) ^ 2) ^ 2

end

end A248619.P8914250880332886628

namespace A248619

/-- `(n*xor(n, -1))²²` -/
def P8914250880332886628.Spec : Prop :=
  ∀ n, P8914250880332886628.a n = A248619 n

end A248619

/-! ## A248619.P3561681364991802350

`lcm(2, (2*∑[n])^4)`
-/

namespace A248619.P3561681364991802350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 ((2 * (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 4)

end

end A248619.P3561681364991802350

namespace A248619

/-- `lcm(2, (2*∑[n])^4)` -/
def P3561681364991802350.Spec : Prop :=
  ∀ n, (P3561681364991802350.a n : ℤ) = A248619 n

end A248619

/-! ## A248619.P15559106933509387424

`(2*C(n+1, 2))²²`
-/

namespace A248619.P15559106933509387424
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((2 * Nat.choose (n + 1) 2) ^ 2) ^ 2

end

end A248619.P15559106933509387424

namespace A248619

/-- `(2*C(n+1, 2))²²` -/
def P15559106933509387424.Spec : Prop :=
  ∀ n, (P15559106933509387424.a n : ℤ) = A248619 n

/-- Found by the tactic `unfold_references`. -/
theorem P15559106933509387424.correct : P15559106933509387424.Spec := by
  intro n
  simp only [A248619, Nat.add_sub_cancel, A248619.P15559106933509387424.a, A248619.P9491875530803965383.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A248619

/-! ## A248619.P10677645530401664384

`and(-2, (n²+n)^4)`
-/

namespace A248619.P10677645530401664384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) ((n ^ 2 + n) ^ 4 : ℤ)

end

end A248619.P10677645530401664384

namespace A248619

/-- `and(-2, (n²+n)^4)` -/
def P10677645530401664384.Spec : Prop :=
  ∀ n, P10677645530401664384.a n = A248619 n

end A248619

/-! ## A248619.P3747184949568211514

`∑[and(2*n, -2)]²²`
-/

namespace A248619.P3747184949568211514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2) ^ 2

end

end A248619.P3747184949568211514

namespace A248619

/-- `∑[and(2*n, -2)]²²` -/
def P3747184949568211514.Spec : Prop :=
  ∀ n, P3747184949568211514.a n = A248619 n

end A248619

/-! ## A248619.P1846948033704080153

`and(-2, (n²+n)²)²`
-/

namespace A248619.P1846948033704080153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) ((n ^ 2 + n) ^ 2 : ℤ) ^ 2

end

end A248619.P1846948033704080153

namespace A248619

/-- `and(-2, (n²+n)²)²` -/
def P1846948033704080153.Spec : Prop :=
  ∀ n, P1846948033704080153.a n = A248619 n

end A248619

/-! ## A248619.P2316437640054315993

`(n²*record[(n-1)²])²`
-/

namespace A248619.P2316437640054315993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ^ 2

end

end A248619.P2316437640054315993

namespace A248619

/-- `(n²*record[(n-1)²])²` -/
def P2316437640054315993.Spec : Prop :=
  ∀ n, P2316437640054315993.a n = A248619 n

end A248619

/-! ## A248619.P2457376260305939483

`lcm(n², record[(n-1)²])²`
-/

namespace A248619.P2457376260305939483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n ^ 2 : ℤ) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ^ 2

end

end A248619.P2457376260305939483

namespace A248619

/-- `lcm(n², record[(n-1)²])²` -/
def P2457376260305939483.Spec : Prop :=
  ∀ n, (P2457376260305939483.a n : ℤ) = A248619 n

end A248619

/-! ## A248619.P3340372520545604543

`floor((n+1)/acot(n))²²`
-/

namespace A248619.P3340372520545604543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(n + 1 : ℝ) / SequenceMachineLib.acot (n : ℝ)⌋ ^ 2) ^ 2

end

end A248619.P3340372520545604543

namespace A248619

/-- `floor((n+1)/acot(n))²²` -/
def P3340372520545604543.Spec : Prop :=
  ∀ n, P3340372520545604543.a n = A248619 n

end A248619

/-! ## A248619.P6785867440094431773

`round(n/acot(n+1))²²`
-/

namespace A248619.P6785867440094431773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway ((n : ℝ) / SequenceMachineLib.acot (n + 1 : ℝ)) ^ 2) ^ 2

end

end A248619.P6785867440094431773

namespace A248619

/-- `round(n/acot(n+1))²²` -/
def P6785867440094431773.Spec : Prop :=
  ∀ n, P6785867440094431773.a n = A248619 n

end A248619

/-! ## A248619.P13269607273686151823

`(n/tan(acot(n+1)))²²`
-/

namespace A248619.P13269607273686151823
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n : ℝ) / Real.tan (SequenceMachineLib.acot (n + 1 : ℝ))) ^ 2) ^ 2

end

end A248619.P13269607273686151823

namespace A248619

/-- `(n/tan(acot(n+1)))²²` -/
def P13269607273686151823.Spec : Prop :=
  ∀ n, P13269607273686151823.a n = (A248619 n : ℝ)

end A248619

/-! ## A248619.P12842106695918272316

`∑[a(n-1)+2]^4` with `a(0)=0`
-/

namespace A248619.P12842106695918272316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 4

end

end A248619.P12842106695918272316

namespace A248619

/-- `∑[a(n-1)+2]^4` -/
def P12842106695918272316.Spec : Prop :=
  ∀ n, (P12842106695918272316.a n : ℤ) = A248619 n

end A248619

/-! ## A248619.P13896199855714622032

`n^4*record[(1-n)^4]`
-/

namespace A248619.P13896199855714622032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248619.P13896199855714622032

namespace A248619

/-- `n^4*record[(1-n)^4]` -/
def P13896199855714622032.Spec : Prop :=
  ∀ n, P13896199855714622032.a n = A248619 n

end A248619

/-! ## A248619.P12583939952609702677

`∑[1-or(1, 2*n)]²²`
-/

namespace A248619.P12583939952609702677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.lor 1 (2 * n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2) ^ 2

end

end A248619.P12583939952609702677

namespace A248619

/-- `∑[1-or(1, 2*n)]²²` -/
def P12583939952609702677.Spec : Prop :=
  ∀ n, P12583939952609702677.a n = A248619 n

end A248619

/-! ## A248619.P13393294388448778404

`∑[a(n-1)+2]²²` with `a(0)=0`
-/

namespace A248619.P13393294388448778404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2) ^ 2

end

end A248619.P13393294388448778404

namespace A248619

/-- `∑[a(n-1)+2]²²` -/
def P13393294388448778404.Spec : Prop :=
  ∀ n, (P13393294388448778404.a n : ℤ) = A248619 n

end A248619

/-! ## A248619.P14070720102603789114

`xor(1, n²+1+n)²²`
-/

namespace A248619.P14070720102603789114
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n ^ 2 + 1 + n) ^ 2) ^ 2

end

end A248619.P14070720102603789114

namespace A248619

/-- `xor(1, n²+1+n)²²` -/
def P14070720102603789114.Spec : Prop :=
  ∀ n, (P14070720102603789114.a n : ℤ) = A248619 n

end A248619

/-! ## A248619.P15441329354735063834

`(∑[n]+C(n+1, 2))²²`
-/

namespace A248619.P15441329354735063834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 1) 2) ^ 2) ^ 2

end

end A248619.P15441329354735063834

namespace A248619

/-- `(∑[n]+C(n+1, 2))²²` -/
def P15441329354735063834.Spec : Prop :=
  ∀ n, (P15441329354735063834.a n : ℤ) = A248619 n

end A248619

/-!
# A248620: Lesser of twin primes of (29n + 1, 29n + 3).

The programs for A248620, the canonical program `A248620.P14115097485308387555` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248620 has offset 1).

The definition of A248620 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 966 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248620.P14115097485308387555

`∩[A001359(n+1), A141977(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A248620

/-- `∩[A001359(n+1), A141977(n+1)]` -/
def P14115097485308387555.Spec : Prop :=
  ∀ n, (P14115097485308387555.a n : ℤ) = A248620 (n + 1)

theorem P14115097485308387555.correct : P14115097485308387555.Spec := by
  intro n
  simp only [A248620, Nat.add_sub_cancel]

end A248620

/-! ## A248620.P12875464302621978786

`∩[A141977(n+1), A378983(n+1)]`
-/

namespace A248620.P12875464302621978786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378983 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P12875464302621978786

namespace A248620

/-- `∩[A141977(n+1), A378983(n+1)]` -/
def P12875464302621978786.Spec : Prop :=
  ∀ n, (P12875464302621978786.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P2717617746928784726

`∩[A126193(n+1), A141977(n+1)]`
-/

namespace A248620.P2717617746928784726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126193 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P2717617746928784726

namespace A248620

/-- `∩[A126193(n+1), A141977(n+1)]` -/
def P2717617746928784726.Spec : Prop :=
  ∀ n, (P2717617746928784726.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P8280833539246142159

`∩[A141977(n+1), A087693(n)]`
-/

namespace A248620.P8280833539246142159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087693 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P8280833539246142159

namespace A248620

/-- `∩[A141977(n+1), A087693(n)]` -/
def P8280833539246142159.Spec : Prop :=
  ∀ n, (P8280833539246142159.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P4858086370609621522

`∩[A054799(n+1), A141977(n+1)]`
-/

namespace A248620.P4858086370609621522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P4858086370609621522

namespace A248620

/-- `∩[A054799(n+1), A141977(n+1)]` -/
def P4858086370609621522.Spec : Prop :=
  ∀ n, (P4858086370609621522.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P2316722604367714588

`∩[A063700(n+1), A141977(n+1)]`
-/

namespace A248620.P2316722604367714588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P2316722604367714588

namespace A248620

/-- `∩[A063700(n+1), A141977(n+1)]` -/
def P2316722604367714588.Spec : Prop :=
  ∀ n, (P2316722604367714588.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P18025519251793136727

`∩[A111166(n+1), A141977(n+1)]`
-/

namespace A248620.P18025519251793136727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P18025519251793136727

namespace A248620

/-- `∩[A111166(n+1), A141977(n+1)]` -/
def P18025519251793136727.Spec : Prop :=
  ∀ n, (P18025519251793136727.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P11233918602570389224

`∩[A124588(n+1), A141977(n+1)]`
-/

namespace A248620.P11233918602570389224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P11233918602570389224

namespace A248620

/-- `∩[A124588(n+1), A141977(n+1)]` -/
def P11233918602570389224.Spec : Prop :=
  ∀ n, (P11233918602570389224.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P3830502611058534855

`∩[A141977(n+1), A181747(n+1)]`
-/

namespace A248620.P3830502611058534855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181747 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P3830502611058534855

namespace A248620

/-- `∩[A141977(n+1), A181747(n+1)]` -/
def P3830502611058534855.Spec : Prop :=
  ∀ n, (P3830502611058534855.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P9251016689482396464

`∩[A141977(n+1), A238528(n+1)]`
-/

namespace A248620.P9251016689482396464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P9251016689482396464

namespace A248620

/-- `∩[A141977(n+1), A238528(n+1)]` -/
def P9251016689482396464.Spec : Prop :=
  ∀ n, (P9251016689482396464.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P3334194104881447732

`∩[A063693(n+1), A141977(n+1)]`
-/

namespace A248620.P3334194104881447732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063693 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P3334194104881447732

namespace A248620

/-- `∩[A063693(n+1), A141977(n+1)]` -/
def P3334194104881447732.Spec : Prop :=
  ∀ n, (P3334194104881447732.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P7622054814181271994

`∩[A141977(n+1), A229064(n+1)]`
-/

namespace A248620.P7622054814181271994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229064 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P7622054814181271994

namespace A248620

/-- `∩[A141977(n+1), A229064(n+1)]` -/
def P7622054814181271994.Spec : Prop :=
  ∀ n, (P7622054814181271994.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P8684978960903806713

`∩[A141977(n+1), A280255(n+1)]`
-/

namespace A248620.P8684978960903806713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280255 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P8684978960903806713

namespace A248620

/-- `∩[A141977(n+1), A280255(n+1)]` -/
def P8684978960903806713.Spec : Prop :=
  ∀ n, (P8684978960903806713.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P11032293567404575712

`∩[A141977(n+1), A267944(n+1)]`
-/

namespace A248620.P11032293567404575712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P11032293567404575712

namespace A248620

/-- `∩[A141977(n+1), A267944(n+1)]` -/
def P11032293567404575712.Spec : Prop :=
  ∀ n, (P11032293567404575712.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P11561610975826895603

`∩[A064076(n+1), A141977(n+1)]`
-/

namespace A248620.P11561610975826895603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P11561610975826895603

namespace A248620

/-- `∩[A064076(n+1), A141977(n+1)]` -/
def P11561610975826895603.Spec : Prop :=
  ∀ n, (P11561610975826895603.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P3315518534031895789

`∩[A120431(n+1), A141977(n+1)]`
-/

namespace A248620.P3315518534031895789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P3315518534031895789

namespace A248620

/-- `∩[A120431(n+1), A141977(n+1)]` -/
def P3315518534031895789.Spec : Prop :=
  ∀ n, (P3315518534031895789.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P3736059523289286966

`∩[A141977(n+1), A289995(n+1)]`
-/

namespace A248620.P3736059523289286966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P3736059523289286966

namespace A248620

/-- `∩[A141977(n+1), A289995(n+1)]` -/
def P3736059523289286966.Spec : Prop :=
  ∀ n, (P3736059523289286966.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P11911093581172588279

`∩[A141977(n+1), A394509(n+1)]`
-/

namespace A248620.P11911093581172588279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P11911093581172588279

namespace A248620

/-- `∩[A141977(n+1), A394509(n+1)]` -/
def P11911093581172588279.Spec : Prop :=
  ∀ n, (P11911093581172588279.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P3016473440316630649

`∩[A141977(n+1), A395788(n+1)]`
-/

namespace A248620.P3016473440316630649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P3016473440316630649

namespace A248620

/-- `∩[A141977(n+1), A395788(n+1)]` -/
def P3016473440316630649.Spec : Prop :=
  ∀ n, (P3016473440316630649.a n : ℤ) = A248620 (n + 1)

end A248620

/-! ## A248620.P12896862769929598304

`∩[A073534(n+1), A141977(n+1)]`
-/

namespace A248620.P12896862769929598304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073534 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248620.P12896862769929598304

namespace A248620

/-- `∩[A073534(n+1), A141977(n+1)]` -/
def P12896862769929598304.Spec : Prop :=
  ∀ n, (P12896862769929598304.a n : ℤ) = A248620 (n + 1)

end A248620

/-!
# A248621: Floor of sums of the squares of the non-integer cube roots of n, as partitioned by the integer roots: floor(Sum_{j=n^3+1..(n+1)^3-1} j^(2/3)).

The programs for A248621, the canonical program `A248621.P9342273231102720067` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248621 has offset 0).

The definition of A248621 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A248621.P15782480064577892550

`ogf((16x+40x^2+16x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A248621.P15782480064577892550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 16, 40, 16] [1, -5, 10, -10, 5, -1] n

end

end A248621.P15782480064577892550

namespace A248621

/-- `ogf((16x+40x^2+16x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P15782480064577892550.Spec : Prop :=
  ∀ n, P15782480064577892550.a n = A248621 n

/-- Found by the tactic `generating_function`. -/
theorem P15782480064577892550.correct : P15782480064577892550.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248621, Nat.add_sub_cancel, A248621.P15782480064577892550.a, A248621.P9342273231102720067.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A248621

/-! ## A248621.P9342273231102720067

`2*n+5*n²+6*n^3+3*n^4`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248621

/-- `2*n+5*n²+6*n^3+3*n^4` -/
def P9342273231102720067.Spec : Prop :=
  ∀ n, (P9342273231102720067.a n : ℤ) = A248621 n

theorem P9342273231102720067.correct : P9342273231102720067.Spec := by
  intro n
  simp only [A248621]

end A248621

/-! ## A248621.P1227014845805727028

`floor(∑{#}[(n+1)^3-1-(n^3+1), (#+n^3+1)^(2/3)])`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A248621.P1227014845805727028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℤ) - 1 - (n ^ 3 + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ k ∈ Finset.range (f1 n + 1).toNat, (k + (n ^ 3 + 1) : ℝ) ^ ((2 : ℚ) / 3 : ℝ)⌋

end

end A248621.P1227014845805727028

namespace A248621

/-- `floor(∑{#}[(n+1)^3-1-(n^3+1), (#+n^3+1)^(2/3)])` -/
def P1227014845805727028.Spec : Prop :=
  ∀ n, P1227014845805727028.a n = A248621 n

end A248621

/-! ## A248621.P13619484143700567120

`(lcm(n, Δ[n^3])+n)*(n+1)`
-/

namespace A248621.P13619484143700567120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + n) * (n + 1)

end

end A248621.P13619484143700567120

namespace A248621

/-- `(lcm(n, Δ[n^3])+n)*(n+1)` -/
def P13619484143700567120.Spec : Prop :=
  ∀ n, (P13619484143700567120.a n : ℤ) = A248621 n

end A248621

/-! ## A248621.P15990483174243053841

`floor(xor(1, 3*n*(n+1))²/3)`
-/

namespace A248621.P15990483174243053841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (3 * n * (n + 1)) ^ 2 : ℚ) / 3⌋

end

end A248621.P15990483174243053841

namespace A248621

/-- `floor(xor(1, 3*n*(n+1))²/3)` -/
def P15990483174243053841.Spec : Prop :=
  ∀ n, P15990483174243053841.a n = A248621 n

end A248621

/-! ## A248621.P7914285066978907276

`∑[lcm(3*n, (2*n)²+1)+n]`
-/

namespace A248621.P7914285066978907276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (3 * n) ((2 * n) ^ 2 + 1) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248621.P7914285066978907276

namespace A248621

/-- `∑[lcm(3*n, (2*n)²+1)+n]` -/
def P7914285066978907276.Spec : Prop :=
  ∀ n, (P7914285066978907276.a n : ℤ) = A248621 n

end A248621

/-! ## A248621.P6147213676202001402

`C((n+1)²+C(n, 2), 2)*8/3`
-/

namespace A248621.P6147213676202001402
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((n + 1) ^ 2 + Nat.choose n 2) 2 : ℚ) * ((8 : ℚ) / 3)

end

end A248621.P6147213676202001402

namespace A248621

/-- `C((n+1)²+C(n, 2), 2)*8/3` -/
def P6147213676202001402.Spec : Prop :=
  ∀ n, P6147213676202001402.a n = (A248621 n : ℚ)

end A248621

/-! ## A248621.P7643603458694982095

`2*n*∑[∑[a(n-1)+9]]` with `a(0)=1, a(1)=6`
-/

namespace A248621.P7643603458694982095
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n f2 =>
  f2 (n - 1) + 9

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A248621.P7643603458694982095

namespace A248621

/-- `2*n*∑[∑[a(n-1)+9]]` -/
def P7643603458694982095.Spec : Prop :=
  ∀ n, (P7643603458694982095.a n : ℤ) = A248621 n

end A248621

/-! ## A248621.P7556191378598324020

`2*n*∑[C(n+2, 2)+(2*n)²]`
-/

namespace A248621.P7556191378598324020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2 + (2 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A248621.P7556191378598324020

namespace A248621

/-- `2*n*∑[C(n+2, 2)+(2*n)²]` -/
def P7556191378598324020.Spec : Prop :=
  ∀ n, (P7556191378598324020.a n : ℤ) = A248621 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7556191378598324020.correct : P7556191378598324020.Spec := by
  sequence_tactic Tactics.offset_window_closers [A248621] [A248621.P7556191378598324020.f1, A248621.P7556191378598324020.a, A248621.P9342273231102720067.a] []

end A248621

/-! ## A248621.P6685373126751080871

`n*∑[A082040(n)+1]`
-/

namespace A248621.P6685373126751080871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082040 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A248621.P6685373126751080871

namespace A248621

/-- `n*∑[A082040(n)+1]` -/
def P6685373126751080871.Spec : Prop :=
  ∀ n, P6685373126751080871.a n = A248621 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6685373126751080871.correct : P6685373126751080871.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248621] [A248621.P6685373126751080871.f1, A248621.P6685373126751080871.a, A248621.P9342273231102720067.a] [A082040, A082040.P13987900187150890134.a]

end A248621

/-! ## A248621.P12052558405474055823

`∑[n*(A005914(n)+2)]`
-/

namespace A248621.P12052558405474055823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A005914 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248621.P12052558405474055823

namespace A248621

/-- `∑[n*(A005914(n)+2)]` -/
def P12052558405474055823.Spec : Prop :=
  ∀ n, P12052558405474055823.a n = A248621 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12052558405474055823.correct : P12052558405474055823.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248621] [A248621.P12052558405474055823.f1, A248621.P12052558405474055823.a, A248621.P9342273231102720067.a] [A005914, A005914.P8929701374310542003.a]

end A248621

/-! ## A248621.P5912400413633412876

`n*∑[A045945(n)+2]`
-/

namespace A248621.P5912400413633412876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045945 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A248621.P5912400413633412876

namespace A248621

/-- `n*∑[A045945(n)+2]` -/
def P5912400413633412876.Spec : Prop :=
  ∀ n, P5912400413633412876.a n = A248621 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5912400413633412876.correct : P5912400413633412876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248621] [A248621.P5912400413633412876.f1, A248621.P5912400413633412876.a, A248621.P9342273231102720067.a] [A045945, A045945.P14001929662270589613.a]

end A248621

/-! ## A248621.P18250479322097466940

`∑[2*n*A005897(n)]`
-/

namespace A248621.P18250479322097466940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * A005897 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248621.P18250479322097466940

namespace A248621

/-- `∑[2*n*A005897(n)]` -/
def P18250479322097466940.Spec : Prop :=
  ∀ n, P18250479322097466940.a n = A248621 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18250479322097466940.correct : P18250479322097466940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248621] [A248621.P18250479322097466940.f1, A248621.P18250479322097466940.a, A248621.P9342273231102720067.a] [A005897, A005897.P17448091336519590882.a]

end A248621

/-! ## A248621.P12861328246880213274

`2*n*∑[A038764(n)]`
-/

namespace A248621.P12861328246880213274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A248621.P12861328246880213274

namespace A248621

/-- `2*n*∑[A038764(n)]` -/
def P12861328246880213274.Spec : Prop :=
  ∀ n, P12861328246880213274.a n = A248621 n

end A248621

/-! ## A248621.P6138451579509290020

`2*n*A100175(n+1)`
-/

namespace A248621.P6138451579509290020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * A100175 (n + 1))

end

end A248621.P6138451579509290020

namespace A248621

/-- `2*n*A100175(n+1)` -/
def P6138451579509290020.Spec : Prop :=
  ∀ n, P6138451579509290020.a n = A248621 n

end A248621

/-! ## A248621.P9365494835581642906

`n*(A005915(n)+1+n)`
-/

namespace A248621.P9365494835581642906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A005915 n + 1 + (n : ℤ))

end

end A248621.P9365494835581642906

namespace A248621

/-- `n*(A005915(n)+1+n)` -/
def P9365494835581642906.Spec : Prop :=
  ∀ n, P9365494835581642906.a n = A248621 n

/-- Found by the tactic `unfold_references`. -/
theorem P9365494835581642906.correct : P9365494835581642906.Spec := by
  intro n
  simp only [A248621, Nat.add_sub_cancel, A248621.P9365494835581642906.a, A248621.P9342273231102720067.a, A005915, A005915.P10778017196570457320.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A248621

/-! ## A248621.P14948633178043085656

`(n+1)*(A249354(n)+n)`
-/

namespace A248621.P14948633178043085656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A249354 n + (n : ℤ))

end

end A248621.P14948633178043085656

namespace A248621

/-- `(n+1)*(A249354(n)+n)` -/
def P14948633178043085656.Spec : Prop :=
  ∀ n, P14948633178043085656.a n = A248621 n

/-- Found by the tactic `unfold_references`. -/
theorem P14948633178043085656.correct : P14948633178043085656.Spec := by
  intro n
  simp only [A248621, Nat.add_sub_cancel, A248621.P14948633178043085656.a, A248621.P9342273231102720067.a, A249354, A249354.P14794765986060037338.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A248621

/-! ## A248621.P1677343835816875054

`(A003215(n)+1)*∑[2*n]`
-/

namespace A248621.P1677343835816875054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003215 n + 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A248621.P1677343835816875054

namespace A248621

/-- `(A003215(n)+1)*∑[2*n]` -/
def P1677343835816875054.Spec : Prop :=
  ∀ n, P1677343835816875054.a n = A248621 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1677343835816875054.correct : P1677343835816875054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248621] [A248621.P1677343835816875054.f1, A248621.P1677343835816875054.a, A248621.P9342273231102720067.a] [A003215, A003215.P5851317289441473820.a]

end A248621

/-! ## A248621.P18152388933254739016

`(∑[3*n]+1)*A046092(n)`
-/

namespace A248621.P18152388933254739016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) * A046092 n

end

end A248621.P18152388933254739016

namespace A248621

/-- `(∑[3*n]+1)*A046092(n)` -/
def P18152388933254739016.Spec : Prop :=
  ∀ n, P18152388933254739016.a n = A248621 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18152388933254739016.correct : P18152388933254739016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248621] [A248621.P18152388933254739016.f1, A248621.P18152388933254739016.a, A248621.P9342273231102720067.a] [A046092, A046092.P16411658895297056450.a]

end A248621

/-! ## A248621.P6222186997214380940

`2*n*∑[A000217(3*n)+1]`
-/

namespace A248621.P6222186997214380940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (3 * n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A248621.P6222186997214380940

namespace A248621

/-- `2*n*∑[A000217(3*n)+1]` -/
def P6222186997214380940.Spec : Prop :=
  ∀ n, P6222186997214380940.a n = A248621 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6222186997214380940.correct : P6222186997214380940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248621] [A248621.P6222186997214380940.f1, A248621.P6222186997214380940.a, A248621.P9342273231102720067.a] [A000217, A000217.P10269402890581615239.a]

end A248621

/-!
# A248623: Triangle T(n,k) read by rows, of number of primes in interval [k*n, (k+1)*n] exclusive, n>=k.

The programs for A248623, there is no canonical definition to state claims against.
-/

/-! ## A248623.P4268013604941492958

`A001221(record[A081676(A125165(n))])`
-/

namespace A248623.P4268013604941492958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (A125165 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A248623.P4268013604941492958

/-! ## A248623.P9679268010931666925

`gcd(A000196(A215078(n)), A118458(n))`
-/

namespace A248623.P9679268010931666925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000196 (A215078 n).toNat) (A118458 n)

end

end A248623.P9679268010931666925

/-! ## A248623.P12512067870026126288

`A101825(A270624(n)-A027746(n+1))`
-/

namespace A248623.P12512067870026126288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101825 (A270624 n - A027746 (n + 1)).toNat

end

end A248623.P12512067870026126288

/-! ## A248623.P1974886205835964019

`A193509(A134816(n+1)*A272209(n+1))`
-/

namespace A248623.P1974886205835964019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193509 (A134816 (n + 1) * A272209 (n + 1)).toNat

end

end A248623.P1974886205835964019

/-! ## A248623.P3167885816086002776

`A000001(or(A056239(n+1), A282377(n+1)))`
-/

namespace A248623.P3167885816086002776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (Int.lor (A056239 (n + 1)) (A282377 (n + 1))).toNat

end

end A248623.P3167885816086002776

/-!
# A248625: Lexicographically earliest sequence of nonnegative integers such that no triple (a(n),a(n+d),a(n+2d)) is in arithmetic progression, for any d>0, n>=0.

The programs for A248625, there is no canonical definition to state claims against.
-/

/-! ## A248625.P16160496321582959459

`A229037(1+n)-1`
-/

namespace A248625.P16160496321582959459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229037 (1 + n) - 1

end

end A248625.P16160496321582959459

/-! ## A248625.P3470191898537647537

`row(C(A229037(n+1), 2))`
-/

namespace A248625.P3470191898537647537
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A229037 (n + 1)).toNat 2)

end

end A248625.P3470191898537647537

/-! ## A248625.P6107904020852456849

`abs(1-A229037(n-log2(1/2)))`
-/

namespace A248625.P6107904020852456849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A229037 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat|

end

end A248625.P6107904020852456849

/-! ## A248625.P13150176042157559744

`A002837(A229037(n+1))`
-/

namespace A248625.P13150176042157559744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (A229037 (n + 1)).toNat

end

end A248625.P13150176042157559744

/-! ## A248625.P9811989235262314944

`A057918(A229037(n+1)²)`
-/

namespace A248625.P9811989235262314944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A229037 (n + 1) ^ 2).toNat

end

end A248625.P9811989235262314944

/-! ## A248625.P2139146139926264758

`A086520(A229037(n+1)²)`
-/

namespace A248625.P2139146139926264758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086520 (A229037 (n + 1) ^ 2).toNat

end

end A248625.P2139146139926264758

/-! ## A248625.P5182459127072125509

`A088226(A229037(n+1)²)`
-/

namespace A248625.P5182459127072125509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088226 (A229037 (n + 1) ^ 2).toNat

end

end A248625.P5182459127072125509

/-! ## A248625.P14090453081872988334

`A259361(A229037(n+1)²)`
-/

namespace A248625.P14090453081872988334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A229037 (n + 1) ^ 2).toNat

end

end A248625.P14090453081872988334

/-! ## A248625.P8984974389719433662

`A023444(A229037(n+1)+1)`
-/

namespace A248625.P8984974389719433662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A229037 (n + 1) + 1).toNat

end

end A248625.P8984974389719433662

/-! ## A248625.P15524278392190215461

`A289207(A229037(n+1)+1)`
-/

namespace A248625.P15524278392190215461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A229037 (n + 1) + 1).toNat

end

end A248625.P15524278392190215461

/-!
# A248627: Index at which the first n appears in A248625 = least nonnegative sequence with no AP (a(n), a(n+d), a(n+2d)).

The programs for A248627, there is no canonical definition to state claims against.
-/

/-! ## A248627.P4918425232466330060

`A241752(n+1)-1`
-/

namespace A248627.P4918425232466330060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241752 (n + 1) - 1

end

end A248627.P4918425232466330060

/-! ## A248627.P16941609132922229817

`fo[A229037(n+1)-1]`
-/

namespace A248627.P16941609132922229817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229037 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A248627.P16941609132922229817

/-! ## A248627.P15003963253319419818

`A023443(A241752(n+1))`
-/

namespace A248627.P15003963253319419818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A241752 (n + 1)).toNat

end

end A248627.P15003963253319419818

/-! ## A248627.P13193190830520747990

`A023444(A241752(1+n)+1)`
-/

namespace A248627.P13193190830520747990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A241752 (1 + n) + 1).toNat

end

end A248627.P13193190830520747990

/-! ## A248627.P1352141772283484448

`A289207(A241752(n+1)+1)`
-/

namespace A248627.P1352141772283484448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A241752 (n + 1) + 1).toNat

end

end A248627.P1352141772283484448

/-! ## A248627.P5229122497917408981

`A023445(A241752(n+1)+2)`
-/

namespace A248627.P5229122497917408981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A241752 (n + 1) + 2).toNat

end

end A248627.P5229122497917408981

/-! ## A248627.P10557688020666916618

`A046667(2*A241752(n+1))`
-/

namespace A248627.P10557688020666916618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046667 (2 * A241752 (n + 1)).toNat

end

end A248627.P10557688020666916618

/-! ## A248627.P10683374960179109287

`A140106(2*A241752(n+1))`
-/

namespace A248627.P10683374960179109287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (2 * A241752 (n + 1)).toNat

end

end A248627.P10683374960179109287

/-! ## A248627.P2067052788953282411

`A059169(4*A241752(n+1))`
-/

namespace A248627.P2067052788953282411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059169 (4 * A241752 (n + 1)).toNat

end

end A248627.P2067052788953282411

/-!
# A248629: Least k such that 6 - sum{(h^2)/2^h, h = 1..k} < 1/3^n.

The programs for A248629, there is no canonical definition to state claims against.
-/

/-! ## A248629.P3959494693241641825

`A232753(A000567(n+4))-A289555(n+1)`
-/

namespace A248629.P3959494693241641825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232753 (A000567 (n + 4)).toNat - A289555 (n + 1)

end

end A248629.P3959494693241641825

/-! ## A248629.P15182416857006341688

`n+4+A127321(A006331(n+5))`
-/

namespace A248629.P15182416857006341688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 4 : ℤ) + A127321 (A006331 (n + 5)).toNat

end

end A248629.P15182416857006341688

/-! ## A248629.P3728576250247213758

`record[A016777(n+3)-∑[A054124(n+1)]]`
-/

namespace A248629.P3728576250247213758
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (n + 3) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248629.P3728576250247213758

/-! ## A248629.P878741271024295855

`A005843(n+5)-A055642(A000073(n))`
-/

namespace A248629.P878741271024295855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 5) - A055642 (A000073 n).toNat

end

end A248629.P878741271024295855

/-! ## A248629.P11461035100697307309

`∑[A000002((A332032(2*(n+1))+3)²-1)]+7`
-/

namespace A248629.P11461035100697307309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 ((A332032 (2 * (n + 1)) + 3) ^ 2 - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7

end

end A248629.P11461035100697307309

/-!
# A248630: Numbers k such that A248630(k+1) = A248360(k) + 1.

The programs for A248630, there is no canonical definition to state claims against.
-/

/-! ## A248630.P17855923036256719920

`eq[1, Δ[A248629(n+1)]]+1`
-/

namespace A248630.P17855923036256719920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A248630.P17855923036256719920

/-! ## A248630.P4819061126390690903

`eq[1, Δ[A248629(A028310(n))]]`
-/

namespace A248630.P4819061126390690903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248629 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248630.P4819061126390690903

/-! ## A248630.P4585299307563908114

`∑[runs[A000034(A248629(1+n))]]`
-/

namespace A248630.P4585299307563908114
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A248629 (1 + n)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248630.P4585299307563908114

/-! ## A248630.P9186352042937056124

`lt[1, A139213(Δ[A248629(n+1)])]+1`
-/

namespace A248630.P9186352042937056124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139213 (f3 (n + 1) - f3 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A248630.P9186352042937056124

/-! ## A248630.P6653345607025543345

`A003056(∑[A058080(2*(n+2))+A058080(n+1)])`
-/

namespace A248630.P6653345607025543345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (2 * (n + 2)) + A058080 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A248630.P6653345607025543345

/-!
# A248631: Least k such that 3/2 - sum{(h^2)/3^h, h = 1..k} < 1/2^n.

The programs for A248631, there is no canonical definition to state claims against.
-/

/-! ## A248631.P1740684139431932744

`A074279(A174172(n+1))+2`
-/

namespace A248631.P1740684139431932744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074279 (A174172 (n + 1)).toNat + 2

end

end A248631.P1740684139431932744

/-! ## A248631.P7891759438720065857

`A074279(∑[A001694(n+1)])+2`
-/

namespace A248631.P7891759438720065857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074279 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 2

end

end A248631.P7891759438720065857

/-! ## A248631.P4293540410388148368

`A050499(A110882(2*n+1)+n+2)`
-/

namespace A248631.P4293540410388148368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050499 (A110882 (2 * n + 1) + (n + 2 : ℤ)).toNat

end

end A248631.P4293540410388148368

/-! ## A248631.P8577933880971236173

`A036042(A003022(n+2)+A000041(n+3))`
-/

namespace A248631.P8577933880971236173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036042 (A003022 (n + 2) + A000041 (n + 3)).toNat

end

end A248631.P8577933880971236173

/-! ## A248631.P790877093535814060

`A130234(A221943(n))`
-/

namespace A248631.P790877093535814060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130234 (A221943 n).toNat

end

end A248631.P790877093535814060

/-!
# A248632: Numbers k such that A248631(k+1) = A248631(k).

The programs for A248632, there is no canonical definition to state claims against.
-/

/-! ## A248632.P1774720666192099037

`eq[A248631(n+1), A248631(A000038(n)+n)]`
-/

namespace A248632.P1774720666192099037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248631 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248631 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248632.P1774720666192099037

/-! ## A248632.P9488485710115746326

`A000196(∑[A045572(A337987(n+1))])`
-/

namespace A248632.P9488485710115746326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045572 (A337987 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A248632.P9488485710115746326

/-! ## A248632.P17358551843460994250

`∑[round(A344160(3*n+2)/(5*n+2))]`
-/

namespace A248632.P17358551843460994250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A344160 (3 * n + 2) : ℚ) / (5 * n + 2 : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248632.P17358551843460994250

/-! ## A248632.P9589330643379080183

`∑[runs[or(A197464(n+5)+1, -n)]+2]+3`
-/

namespace A248632.P9589330643379080183
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A197464 (n + 5) + 1) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A248632.P9589330643379080183

/-! ## A248632.P17085978805711024422

`A002024(∑[A229839(3*n+4)])`
-/

namespace A248632.P17085978805711024422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229839 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A248632.P17085978805711024422

/-!
# A248633: Least k such that 20/27- sum{(h^2)/4^h, h = 1..k} < 1/8^n.

The programs for A248633, there is no canonical definition to state claims against.
-/

/-! ## A248633.P3102833677063633907

`ceil((A248634(Δ[n²])-n)/2)`
-/

namespace A248633.P3102833677063633907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A248634 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n : ℤ) : ℚ) / 2⌉

end

end A248633.P3102833677063633907

/-! ## A248633.P10888440896309541347

`floor((A248634(2*n+1)-n+1)/2)`
-/

namespace A248633.P10888440896309541347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A248634 (2 * n + 1) - (n : ℤ) + 1 : ℚ) / 2⌋

end

end A248633.P10888440896309541347

/-! ## A248633.P5564196775885432375

`A065033(A248634(Δ[n²])-n)`
-/

namespace A248633.P5564196775885432375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A248634 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n : ℤ)).toNat

end

end A248633.P5564196775885432375

/-! ## A248633.P7470451990237828773

`A110654(A248634(2*n+1)-n)`
-/

namespace A248633.P7470451990237828773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A248634 (2 * n + 1) - (n : ℤ)).toNat

end

end A248633.P7470451990237828773

/-! ## A248633.P9353794673032703758

`A008619(A248634(2*n+1)-(n+1))`
-/

namespace A248633.P9353794673032703758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A248634 (2 * n + 1) - (n + 1 : ℤ)).toNat

end

end A248633.P9353794673032703758

/-! ## A248633.P3758541601232725517

`A008621(A248634(2*n+1)+A248634(n+1))`
-/

namespace A248633.P3758541601232725517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A248634 (2 * n + 1) + A248634 (n + 1)).toNat

end

end A248633.P3758541601232725517

/-!
# A248634: Numbers k such that A248633(k+1) = A248633(k) + 1.

The programs for A248634, there is no canonical definition to state claims against.
-/

/-! ## A248634.P9344356348470797631

`∑[runs[A134451(A248633(1+n))]]`
-/

namespace A248634.P9344356348470797631
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134451 (A248633 (1 + n)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248634.P9344356348470797631

/-! ## A248634.P3796834027533766473

`comp[A248635(1+n)-1]+1`
-/

namespace A248634.P3796834027533766473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248635 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A248634.P3796834027533766473

/-! ## A248634.P13234472584149228127

`A000267(∑[A075930(n)]+1)`
-/

namespace A248634.P13234472584149228127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075930 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A248634.P13234472584149228127

/-! ## A248634.P18036568629764792466

`A029837(∑[A080900(n+1)+17])+2*n`
-/

namespace A248634.P18036568629764792466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080900 (n + 1) + 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + (2 * n : ℤ)

end

end A248634.P18036568629764792466

/-! ## A248634.P3205609446271351469

`A084556(A268345(n))+2*(n+2)`
-/

namespace A248634.P3205609446271351469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084556 (A268345 n).toNat + (2 * (n + 2) : ℤ)

end

end A248634.P3205609446271351469

/-!
# A248635: Numbers k such that A248633(k+1) = A248633(k) + 2.

The programs for A248635, there is no canonical definition to state claims against.
-/

/-! ## A248635.P3840540090465540455

`comp[A248634(1+n)-1]+1`
-/

namespace A248635.P3840540090465540455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248634 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A248635.P3840540090465540455

/-! ## A248635.P16243922400448631071

`comp[A023443(A248634(1+n))]+1`
-/

namespace A248635.P16243922400448631071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A248634 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A248635.P16243922400448631071

/-! ## A248635.P9159256248407009704

`Δ[n²]-A000523(A023602(n+1))`
-/

namespace A248635.P9159256248407009704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A000523 (A023602 (n + 1)).toNat

end

end A248635.P9159256248407009704

/-! ## A248635.P1182263790569814887

`A000027(n+1)-A000523(A023602(n+1))+n`
-/

namespace A248635.P1182263790569814887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) - A000523 (A023602 (n + 1)).toNat + (n : ℤ)

end

end A248635.P1182263790569814887

/-! ## A248635.P13260346872836991696

`A016789(n)-(A000523(A023602(n+1))+n+1)`
-/

namespace A248635.P13260346872836991696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - (A000523 (A023602 (n + 1)).toNat + (n + 1 : ℤ))

end

end A248635.P13260346872836991696

/-! ## A248635.P5054588459951389657

`A092486(2*n+1)-A000523(A023602(n+1))-1`
-/

namespace A248635.P5054588459951389657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 (2 * n + 1) - A000523 (A023602 (n + 1)).toNat - 1

end

end A248635.P5054588459951389657

/-! ## A248635.P14647070286437086950

`2*n+3-A130249(A126254(n+1))`
-/

namespace A248635.P14647070286437086950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℤ) - A130249 (A126254 (n + 1)).toNat

end

end A248635.P14647070286437086950

/-!
# A248636: Least k such that 33/8- sum{(h^3)/3^h, h = 1..k} < 1/4^n.

The programs for A248636, there is no canonical definition to state claims against.
-/

/-! ## A248636.P5891985993711253224

`A182008(A225852((n+1)²+1)+1)+4+n`
-/

namespace A248636.P5891985993711253224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182008 (A225852 ((n + 1) ^ 2 + 1) + 1).toNat + 4 + (n : ℤ)

end

end A248636.P5891985993711253224

/-! ## A248636.P7771477001059038532

`A184110(A187829(n+2))`
-/

namespace A248636.P7771477001059038532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184110 (A187829 (n + 2)).toNat

end

end A248636.P7771477001059038532

/-! ## A248636.P5052148934655543761

`A184110(A077168(n+1))`
-/

namespace A248636.P5052148934655543761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184110 (A077168 (n + 1)).toNat

end

end A248636.P5052148934655543761

/-!
# A248637: Numbers k such that A248636(k+1) = A248636(k) + 1.

The programs for A248637, there is no canonical definition to state claims against.
-/

/-! ## A248637.P8047372189453775557

`comp[A248638(n+1)-1]+1`
-/

namespace A248637.P8047372189453775557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248638 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A248637.P8047372189453775557

/-! ## A248637.P13493600014066710445

`eq[1, Δ[A248636(n+1)]]+1`
-/

namespace A248637.P13493600014066710445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A248637.P13493600014066710445

/-! ## A248637.P6858979356217322676

`eq[1, Δ[A248636(A028310(n))]]`
-/

namespace A248637.P6858979356217322676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248637.P6858979356217322676

/-! ## A248637.P13793358616215105851

`eq[1, Δ[A248636(A000007(n)+n)]]`
-/

namespace A248637.P13793358616215105851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (A000007 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248637.P13793358616215105851

/-! ## A248637.P2670277958918553859

`eq[1, Δ[A248636(A000038(n)+n)]]`
-/

namespace A248637.P2670277958918553859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (A000038 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248637.P2670277958918553859

/-! ## A248637.P15522290426047072870

`eq[1, A248636(n+1)-A248636(A028310(n))]`
-/

namespace A248637.P15522290426047072870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (n + 1) - A248636 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248637.P15522290426047072870

/-!
# A248638: Numbers k such that A248636(k+1) = A248636(k) + 1.

The programs for A248638, there is no canonical definition to state claims against.
-/

/-! ## A248638.P18035664663273351299

`comp[A248637(n+1)-1]+1`
-/

namespace A248638.P18035664663273351299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248637 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A248638.P18035664663273351299

/-! ## A248638.P12932876380190746193

`lt[1, Δ[A248636(n+1)]]+1`
-/

namespace A248638.P12932876380190746193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A248638.P12932876380190746193

/-! ## A248638.P13933136108780049788

`eq[2, Δ[A248636(A028310(n))]]`
-/

namespace A248638.P13933136108780049788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248638.P13933136108780049788

/-! ## A248638.P15608304536367795940

`eq[2, Δ[A248636(A000007(n)+n)]]`
-/

namespace A248638.P15608304536367795940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (A000007 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248638.P15608304536367795940

/-! ## A248638.P11768775112013507973

`eq[2, Δ[A248636(A000038(n)+n)]]`
-/

namespace A248638.P11768775112013507973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (A000038 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248638.P11768775112013507973

/-! ## A248638.P17142366106166685940

`eq[2, A248636(n+1)-A248636(A028310(n))]`
-/

namespace A248638.P17142366106166685940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248636 (n + 1) - A248636 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248638.P17142366106166685940

/-!
# A248639: Least nonnegative sequence which does not contain a 4-term equidistant subsequence (a(n+k*d); k=0,1,2,3) in arithmetic progression.

The programs for A248639, there is no canonical definition to state claims against.
-/

/-! ## A248639.P7166003268130602742

`A248641(n)-1`
-/

namespace A248639.P7166003268130602742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248641 n - 1

end

end A248639.P7166003268130602742

/-! ## A248639.P6937732878735312908

`A000378(A248641(n))`
-/

namespace A248639.P6937732878735312908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000378 (A248641 n).toNat

end

end A248639.P6937732878735312908

/-! ## A248639.P8031685013016895293

`A057918(A248641(n)²)`
-/

namespace A248639.P8031685013016895293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A248641 n ^ 2).toNat

end

end A248639.P8031685013016895293

/-! ## A248639.P12919173266963729259

`A086520(A248641(n)²)`
-/

namespace A248639.P12919173266963729259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086520 (A248641 n ^ 2).toNat

end

end A248639.P12919173266963729259

/-! ## A248639.P5200460110307700777

`A088226(A248641(n)²)`
-/

namespace A248639.P5200460110307700777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088226 (A248641 n ^ 2).toNat

end

end A248639.P5200460110307700777

/-! ## A248639.P619851569889144345

`A132090(A248641(n)²)`
-/

namespace A248639.P619851569889144345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132090 (A248641 n ^ 2).toNat

end

end A248639.P619851569889144345

/-! ## A248639.P12230249375656640019

`A214526(A248641(n)²)`
-/

namespace A248639.P12230249375656640019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214526 (A248641 n ^ 2).toNat

end

end A248639.P12230249375656640019

/-! ## A248639.P8754081346777719243

`A259361(A248641(n)²)`
-/

namespace A248639.P8754081346777719243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A248641 n ^ 2).toNat

end

end A248639.P8754081346777719243

/-! ## A248639.P1385791278900531024

`A002262(A248641(n)+14)`
-/

namespace A248639.P1385791278900531024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A248641 n + 14).toNat

end

end A248639.P1385791278900531024

/-! ## A248639.P5833562773020717504

`A070198(n)%A248641(n)`
-/

namespace A248639.P5833562773020717504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A248641 n)

end

end A248639.P5833562773020717504

/-! ## A248639.P11367447024679263712

`A153823(n)%A248641(n)`
-/

namespace A248639.P11367447024679263712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153823 n) (A248641 n)

end

end A248639.P11367447024679263712

/-! ## A248639.P13207055616466406632

`A196305(n)%A248641(n)`
-/

namespace A248639.P13207055616466406632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196305 n) (A248641 n)

end

end A248639.P13207055616466406632

/-! ## A248639.P1287235877239778804

`A200748(n)%A248641(n)`
-/

namespace A248639.P1287235877239778804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A248641 n)

end

end A248639.P1287235877239778804

/-! ## A248639.P6518439200792994388

`A004892(∑{digits}[A248641(n), #])`
-/

namespace A248639.P6518439200792994388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248641 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004892 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A248639.P6518439200792994388

/-! ## A248639.P3805954662374812586

`A025581(2*A248641(n)²)`
-/

namespace A248639.P3805954662374812586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (2 * A248641 n ^ 2).toNat

end

end A248639.P3805954662374812586

/-! ## A248639.P17341464853730697801

`A030494(n+1)%A248641(n)`
-/

namespace A248639.P17341464853730697801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A248641 n)

end

end A248639.P17341464853730697801

/-! ## A248639.P14921987177714954309

`A079782(n+1)%A248641(n)`
-/

namespace A248639.P14921987177714954309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A248641 n)

end

end A248639.P14921987177714954309

/-! ## A248639.P5719621058516213773

`A083685(n+1)%A248641(n)`
-/

namespace A248639.P5719621058516213773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A248641 n)

end

end A248639.P5719621058516213773

/-! ## A248639.P9225365895518692589

`A083800(n+1)%A248641(n)`
-/

namespace A248639.P9225365895518692589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083800 (n + 1)) (A248641 n)

end

end A248639.P9225365895518692589

/-! ## A248639.P3200636648360586704

`A121934(n+1)%A248641(n)`
-/

namespace A248639.P3200636648360586704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A248641 n)

end

end A248639.P3200636648360586704

/-!
# A248640: Least nonnegative sequence which does not contain a 5-term equidistant subsequence (a(n+k*d); k=0,1,2,3,4) in arithmetic progression.

The programs for A248640, there is no canonical definition to state claims against.
-/

/-! ## A248640.P2866888475124559514

`A102673(A283317(n+1)+A007091(n))`
-/

namespace A248640.P2866888475124559514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102673 (A283317 (n + 1) + A007091 n).toNat

end

end A248640.P2866888475124559514

/-!
# A248641: Lexicographically earliest positive sequence which does not contain a 4-term equidistant subsequence (a(n+k*d); k=0,1,2,3) in arithmetic progression.

The programs for A248641, there is no canonical definition to state claims against.
-/

/-! ## A248641.P836513857178581440

`A248639(n)+1`
-/

namespace A248641.P836513857178581440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248639 n + 1

end

end A248641.P836513857178581440

/-! ## A248641.P2543469160906690978

`1-A057428(n)*A248639(n)`
-/

namespace A248641.P2543469160906690978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A057428 n * A248639 n

end

end A248641.P2543469160906690978

/-! ## A248641.P402058604781960114

`n-A023443(n-A248639(n))`
-/

namespace A248641.P402058604781960114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A023443 ((n : ℤ) - A248639 n).toNat

end

end A248641.P402058604781960114

/-! ## A248641.P9181939607295148166

`A002522(n)-(n²-A248639(n))`
-/

namespace A248641.P9181939607295148166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n - ((n ^ 2 : ℤ) - A248639 n)

end

end A248641.P9181939607295148166

/-! ## A248641.P15229803286466996100

`A005408(n)-(2*n-A248639(n))`
-/

namespace A248641.P15229803286466996100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - ((2 * n : ℤ) - A248639 n)

end

end A248641.P15229803286466996100

/-! ## A248641.P9541452513142974000

`A000005(∑{d}[n, C(2, #)]^A248639(n))`
-/

namespace A248641.P9541452513142974000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway (((∑ d ∈ Nat.divisors (f1 n), Nat.choose 2 d : ℕ) : ℚ) ^ (A248639 n : ℤ))).toNat

end

end A248641.P9541452513142974000

/-! ## A248641.P788635870699233171

`A001222(2*A020483(n)^A248639(n))`
-/

namespace A248641.P788635870699233171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (2 * (A020483 n : ℚ) ^ (A248639 n : ℤ))).toNat

end

end A248641.P788635870699233171

/-! ## A248641.P8363902315500051661

`A008619(n)-(A004526(n)-A248639(n))`
-/

namespace A248641.P8363902315500051661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - (A004526 n - A248639 n)

end

end A248641.P8363902315500051661

/-! ## A248641.P8068138049318433171

`and(A248639(n)-A125169(n), A125169(n))`
-/

namespace A248641.P8068138049318433171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A248639 n - A125169 n) (A125169 n)

end

end A248641.P8068138049318433171

/-!
# A248643: a(n) = phi(2^n) - phi(n^2), with Euler's totient function phi = A000010.

The programs for A248643, the canonical program `A248643.P10481303452012472952` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248643 has offset 1).

The definition of A248643 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(2^(n+1))-A000010((n+1)²)` (program `A248643.P10481303452012472952`, by `A248643.P10481303452012472952.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A248643.P5536184610427031587

`2^n-(n+1)*A000010(n+1)`
-/

namespace A248643.P5536184610427031587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (n + 1 : ℤ) * A000010 (n + 1)

end

end A248643.P5536184610427031587

namespace A248643

/-- `2^n-(n+1)*A000010(n+1)` -/
def P5536184610427031587.Spec : Prop :=
  ∀ n, P5536184610427031587.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P15599122857225494513

`A000079(n)-A002618(n+1)`
-/

namespace A248643.P15599122857225494513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A002618 (n + 1)

end

end A248643.P15599122857225494513

namespace A248643

/-- `A000079(n)-A002618(n+1)` -/
def P15599122857225494513.Spec : Prop :=
  ∀ n, P15599122857225494513.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P10481303452012472952

`A000010(2^(n+1))-A000010((n+1)²)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A248643

/-- `A000010(2^(n+1))-A000010((n+1)²)` -/
def P10481303452012472952.Spec : Prop :=
  ∀ n, P10481303452012472952.a n = A248643 (n + 1)

theorem P10481303452012472952.correct : P10481303452012472952.Spec := by
  intro n
  simp only [A248643, Nat.add_sub_cancel]

end A248643

/-! ## A248643.P12041719778069552389

`2^n-(n+1)*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A248643.P12041719778069552389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) - (n + 1 : ℚ) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))

end

end A248643.P12041719778069552389

namespace A248643

/-- `2^n-(n+1)*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P12041719778069552389.Spec : Prop :=
  ∀ n, P12041719778069552389.a n = (A248643 (n + 1) : ℚ)

end A248643

/-! ## A248643.P6384212552167736285

`2^n-A002618(n+1)`
-/

namespace A248643.P6384212552167736285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A002618 (n + 1)

end

end A248643.P6384212552167736285

namespace A248643

/-- `2^n-A002618(n+1)` -/
def P6384212552167736285.Spec : Prop :=
  ∀ n, P6384212552167736285.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P17542956668434357881

`A000051(n)-A046152(n+1)`
-/

namespace A248643.P17542956668434357881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - A046152 (n + 1)

end

end A248643.P17542956668434357881

namespace A248643

/-- `A000051(n)-A046152(n+1)` -/
def P17542956668434357881.Spec : Prop :=
  ∀ n, P17542956668434357881.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P11384264557136893891

`A000225(n)-A046151(n+1)`
-/

namespace A248643.P11384264557136893891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n - A046151 (n + 1)

end

end A248643.P11384264557136893891

namespace A248643

/-- `A000225(n)-A046151(n+1)` -/
def P11384264557136893891.Spec : Prop :=
  ∀ n, P11384264557136893891.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P11968578012338498971

`A053650(n+1)-A071099(n)`
-/

namespace A248643.P11968578012338498971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053650 (n + 1) - A071099 n

end

end A248643.P11968578012338498971

namespace A248643

/-- `A053650(n+1)-A071099(n)` -/
def P11968578012338498971.Spec : Prop :=
  ∀ n, P11968578012338498971.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P9698107999029795828

`A000051(n)-(A002618(n+1)+1)`
-/

namespace A248643.P9698107999029795828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A002618 (n + 1) + 1)

end

end A248643.P9698107999029795828

namespace A248643

/-- `A000051(n)-(A002618(n+1)+1)` -/
def P9698107999029795828.Spec : Prop :=
  ∀ n, P9698107999029795828.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P2728181354458722668

`A000225(n)+1-A002618(n+1)`
-/

namespace A248643.P2728181354458722668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (1 - A002618 (n + 1))

end

end A248643.P2728181354458722668

namespace A248643

/-- `A000225(n)+1-A002618(n+1)` -/
def P2728181354458722668.Spec : Prop :=
  ∀ n, P2728181354458722668.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P16834715003143036639

`A000079(n)-(A109606(n+1)+1)*(n+1)`
-/

namespace A248643.P16834715003143036639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (A109606 (n + 1) + 1) * (n + 1 : ℤ)

end

end A248643.P16834715003143036639

namespace A248643

/-- `A000079(n)-(A109606(n+1)+1)*(n+1)` -/
def P16834715003143036639.Spec : Prop :=
  ∀ n, P16834715003143036639.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P874455919215795190

`A000079(n)-A034444(n+1)*A248003(n+1)`
-/

namespace A248643.P874455919215795190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A034444 (n + 1) * A248003 (n + 1)

end

end A248643.P874455919215795190

namespace A248643

/-- `A000079(n)-A034444(n+1)*A248003(n+1)` -/
def P874455919215795190.Spec : Prop :=
  ∀ n, P874455919215795190.a n = A248643 (n + 1)

end A248643

/-! ## A248643.P1936755451726085521

`2^n-A000010((n+1)²)`
-/

namespace A248643.P1936755451726085521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A000010 ((n + 1) ^ 2)

end

end A248643.P1936755451726085521

namespace A248643

/-- `2^n-A000010((n+1)²)` -/
def P1936755451726085521.Spec : Prop :=
  ∀ n, P1936755451726085521.a n = A248643 (n + 1)

end A248643

/-!
# A248644: Evil numbers (A001969) remaining evil if any digit is deleted (zeros allowed).

The programs for A248644, there is no canonical definition to state claims against.
-/

/-! ## A248644.P2907438869268458717

`eq[A000720(A328572(n)), A065359(n)]`
-/

namespace A248644.P2907438869268458717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A328572 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065359 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248644.P2907438869268458717

/-! ## A248644.P8591424384524601790

`eq[A065359(n), A336551(A346101(n))]`
-/

namespace A248644.P8591424384524601790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065359 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336551 (A346101 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248644.P8591424384524601790

/-! ## A248644.P9717252651954382020

`lt[A169821(n), A139337(A110409(n))]`
-/

namespace A248644.P9717252651954382020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169821 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139337 (A110409 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A248644.P9717252651954382020

/-!
# A248645: Number of light-years in a parsec, prior to its redefinition in August 2015.

The programs for A248645, there is no canonical definition to state claims against.
-/

/-! ## A248645.P766532889813890521

`A344323(n+1)-A344310(A184983(n))`
-/

namespace A248645.P766532889813890521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344323 (n + 1) - A344310 (A184983 n).toNat

end

end A248645.P766532889813890521

/-!
# A248646: Expansion of g.f. x*(x^3+x^2+x+2)/(1-2*x).

The programs for A248646, the canonical program `A248646.P2882016070363778612` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248646 has offset 1).

The definition of A248646 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2+x+x^2+x^3)/(1-2x))` (program `A248646.P2882016070363778612`, by `A248646.P2882016070363778612.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A248646.P2882016070363778612

`ogf((2+x+x^2+x^3)/(1-2x))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248646

/-- `ogf((2+x+x^2+x^3)/(1-2x))` -/
def P2882016070363778612.Spec : Prop :=
  ∀ n, P2882016070363778612.a n = A248646 (n + 1)

theorem P2882016070363778612.correct : P2882016070363778612.Spec := by
  intro n
  simp only [A248646, Nat.add_sub_cancel]

end A248646

/-! ## A248646.P17679326210187006890

`2*a(n-1)` with `a(0)=2, a(1)=5, a(2)=11, a(3)=23`
-/

namespace A248646.P17679326210187006890
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 11, 23] fun n a =>
  2 * a (n - 1)

end

end A248646.P17679326210187006890

namespace A248646

/-- `2*a(n-1)` -/
def P17679326210187006890.Spec : Prop :=
  ∀ n, (P17679326210187006890.a n : ℤ) = A248646 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17679326210187006890.correct : P17679326210187006890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248646, Nat.add_sub_cancel, A248646.P17679326210187006890.a, A248646.P2882016070363778612.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A248646

/-! ## A248646.P14413169054568852425

`floor(23*2^(n-3))`
-/

namespace A248646.P14413169054568852425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊23 * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)⌋

end

end A248646.P14413169054568852425

namespace A248646

/-- `floor(23*2^(n-3))` -/
def P14413169054568852425.Spec : Prop :=
  ∀ n, P14413169054568852425.a n = A248646 (n + 1)

end A248646

/-! ## A248646.P15775207337735577819

`a(n-1)+floor(a(n-1)+3/n)` with `a(0)=2, a(1)=5`
-/

namespace A248646.P15775207337735577819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 1) + ⌊(a (n - 1) : ℚ) + 3 / (n : ℚ)⌋

end

end A248646.P15775207337735577819

namespace A248646

/-- `a(n-1)+floor(a(n-1)+3/n)` -/
def P15775207337735577819.Spec : Prop :=
  ∀ n, P15775207337735577819.a n = A248646 (n + 1)

end A248646

/-! ## A248646.P15550791859553044839

`a(n-1)-floor((n/2-2)/a(n-1)-a(n-1))` with `a(0)=2`
-/

namespace A248646.P15550791859553044839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) - ⌊((n : ℚ) / 2 - 2) / (a (n - 1) : ℚ) - (a (n - 1) : ℚ)⌋

end

end A248646.P15550791859553044839

namespace A248646

/-- `a(n-1)-floor((n/2-2)/a(n-1)-a(n-1))` -/
def P15550791859553044839.Spec : Prop :=
  ∀ n, P15550791859553044839.a n = A248646 (n + 1)

end A248646

/-! ## A248646.P3763626846204697660

`or(a(n-1)/sqrt(1/4), A122391(n))` with `a(0)=2`
-/

namespace A248646.P3763626846204697660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  Int.lor (SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / Real.sqrt ((1 : ℚ) / 4 : ℝ))) (A122391 n)

end

end A248646.P3763626846204697660

namespace A248646

/-- `or(a(n-1)/sqrt(1/4), A122391(n))` -/
def P3763626846204697660.Spec : Prop :=
  ∀ n, P3763626846204697660.a n = A248646 (n + 1)

end A248646

/-! ## A248646.P2666603030380062342

`A052996(n+1)-A267539(n)`
-/

namespace A248646.P2666603030380062342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052996 (n + 1) - A267539 n

end

end A248646.P2666603030380062342

namespace A248646

/-- `A052996(n+1)-A267539(n)` -/
def P2666603030380062342.Spec : Prop :=
  ∀ n, P2666603030380062342.a n = A248646 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2666603030380062342.correct : P2666603030380062342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248646, Nat.add_sub_cancel, A248646.P2666603030380062342.a, A248646.P2882016070363778612.a, A052996, A052996.P4414164472271338417.a, A267539, A267539.P2455554242722905473.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, 1, 1, 1] [1, -2] [1, -3, 2] [1, -5, 8, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 1, -1] [1, -3, 2] [1, -2] [1, -5, 8, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -1, 0, 1] [1, -3, 2] [1, -2] [1, -5, 8, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A248646

/-!
# A248647: Records in A098550.

The programs for A248647, there is no canonical definition to state claims against.
-/

/-! ## A248647.P16530596866785293937

`record[A098550(n+1)]`
-/

namespace A248647.P16530596866785293937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098550 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248647.P16530596866785293937

/-! ## A248647.P11178748102767286153

`sqrt(record[A098550(-xor(n, -1))²])`
-/

namespace A248647.P11178748102767286153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098550 (-Int.xor (n : ℤ) (-1)).toNat ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A248647.P11178748102767286153

/-! ## A248647.P17012702208734466580

`record[A098550(-xor(n, -1))%A016946(n)]`
-/

namespace A248647.P17012702208734466580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A098550 (-Int.xor (n : ℤ) (-1)).toNat) (A016946 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248647.P17012702208734466580

/-! ## A248647.P2788335516823556968

`record[A098550(-xor(n, -1))]%A027785(n)`
-/

namespace A248647.P2788335516823556968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098550 (-Int.xor (n : ℤ) (-1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A027785 (n + 10))

end

end A248647.P2788335516823556968

/-! ## A248647.P3599986956612119817

`record[A098550(A008619(2*n))]%A004171(n)`
-/

namespace A248647.P3599986956612119817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098550 (A008619 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A004171 n)

end

end A248647.P3599986956612119817

/-!
# A248648: The squares related to the strictly increasing subsequence of A053667(n), n >= 1.

The programs for A248648, there is no canonical definition to state claims against.
-/

/-! ## A248648.P11250271169019192204

`∑[A379752(A018029(n))]²`
-/

namespace A248648.P11250271169019192204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379752 (A018029 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A248648.P11250271169019192204

/-! ## A248648.P10059143893779493970

`record[A351465(∑[10-a(n-1)]+1)²]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=6`
-/

namespace A248648.P10059143893779493970
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2, 6] fun n f2 =>
  10 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351465 (∑ j ∈ Finset.range (n + 1), f2 j + 1).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248648.P10059143893779493970

/-! ## A248648.P14211295003080320602

`∑[A001876(A018047(n))]²`
-/

namespace A248648.P14211295003080320602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001876 (A018047 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A248648.P14211295003080320602

/-! ## A248648.P10163356797126415047

`∑[A008480(A041783(n))]²`
-/

namespace A248648.P10163356797126415047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A041783 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A248648.P10163356797126415047

/-! ## A248648.P3497230006773388224

`lt[A000041(n), A130139(n)]²`
-/

namespace A248648.P3497230006773388224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130139 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n ^ 2

end

end A248648.P3497230006773388224

/-!
# A248649: Numbers n that are the product of three distinct primes such that x^2+y^2 = n has integer solutions.

The programs for A248649, the canonical program `A248649.P2251139896662346655` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248649 has offset 1).

The definition of A248649 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2415 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248649.P770705627785886949

`filter[A024508(1+n), A354926(#)]`
-/

namespace A248649.P770705627785886949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024508 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A248649.P770705627785886949

namespace A248649

/-- `filter[A024508(1+n), A354926(#)]` -/
def P770705627785886949.Spec : Prop :=
  ∀ n, P770705627785886949.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P2361077683445952851

`filter[A071011(n+1), A354926(#)]`
-/

namespace A248649.P2361077683445952851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071011 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A248649.P2361077683445952851

namespace A248649

/-- `filter[A071011(n+1), A354926(#)]` -/
def P2361077683445952851.Spec : Prop :=
  ∀ n, P2361077683445952851.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P3475453103734424022

`filter[A274044(n+2), A354926(#)]`
-/

namespace A248649.P3475453103734424022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274044 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A248649.P3475453103734424022

namespace A248649

/-- `filter[A274044(n+2), A354926(#)]` -/
def P3475453103734424022.Spec : Prop :=
  ∀ n, P3475453103734424022.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P3307378865907584555

`filter[A274044(n+2), A358753(#)]`
-/

namespace A248649.P3307378865907584555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274044 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A248649.P3307378865907584555

namespace A248649

/-- `filter[A274044(n+2), A358753(#)]` -/
def P3307378865907584555.Spec : Prop :=
  ∀ n, P3307378865907584555.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P2251139896662346655

`filter[A274044(n+2), A373975(#)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A248649

/-- `filter[A274044(n+2), A373975(#)]` -/
def P2251139896662346655.Spec : Prop :=
  ∀ n, P2251139896662346655.a n = A248649 (n + 1)

theorem P2251139896662346655.correct : P2251139896662346655.Spec := by
  intro n
  simp only [A248649, Nat.add_sub_cancel]

end A248649

/-! ## A248649.P16548479031658935238

`filter[A007692(n+1), A354926(#)]`
-/

namespace A248649.P16548479031658935238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007692 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A248649.P16548479031658935238

namespace A248649

/-- `filter[A007692(n+1), A354926(#)]` -/
def P16548479031658935238.Spec : Prop :=
  ∀ n, P16548479031658935238.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P9594924505030966038

`filter[A118882(n+1), A354926(#)]`
-/

namespace A248649.P9594924505030966038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118882 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A248649.P9594924505030966038

namespace A248649

/-- `filter[A118882(n+1), A354926(#)]` -/
def P9594924505030966038.Spec : Prop :=
  ∀ n, P9594924505030966038.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P9360999667793683888

`filter[A020893(n+1), A354926(#)]`
-/

namespace A248649.P9360999667793683888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A248649.P9360999667793683888

namespace A248649

/-- `filter[A020893(n+1), A354926(#)]` -/
def P9360999667793683888.Spec : Prop :=
  ∀ n, P9360999667793683888.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P1593055840847756380

`filter[A020893(n+1), A358753(#)]`
-/

namespace A248649.P1593055840847756380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A248649.P1593055840847756380

namespace A248649

/-- `filter[A020893(n+1), A358753(#)]` -/
def P1593055840847756380.Spec : Prop :=
  ∀ n, P1593055840847756380.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P7953750338198963029

`filter[A008784(n+1), A354926(#)]`
-/

namespace A248649.P7953750338198963029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A248649.P7953750338198963029

namespace A248649

/-- `filter[A008784(n+1), A354926(#)]` -/
def P7953750338198963029.Spec : Prop :=
  ∀ n, P7953750338198963029.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P1772968487150777513

`filter[A378480(n+1), A229062(#)]`
-/

namespace A248649.P1772968487150777513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A248649.P1772968487150777513

namespace A248649

/-- `filter[A378480(n+1), A229062(#)]` -/
def P1772968487150777513.Spec : Prop :=
  ∀ n, P1772968487150777513.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P14111197593059966467

`filter[A378480(n+1), A353814(#)]`
-/

namespace A248649.P14111197593059966467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A248649.P14111197593059966467

namespace A248649

/-- `filter[A378480(n+1), A353814(#)]` -/
def P14111197593059966467.Spec : Prop :=
  ∀ n, P14111197593059966467.a n = A248649 (n + 1)

end A248649

/-! ## A248649.P16412553701185267875

`∩[A007692(n+1), A378480(n+1)]`
-/

namespace A248649.P16412553701185267875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007692 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248649.P16412553701185267875

namespace A248649

/-- `∩[A007692(n+1), A378480(n+1)]` -/
def P16412553701185267875.Spec : Prop :=
  ∀ n, (P16412553701185267875.a n : ℤ) = A248649 (n + 1)

end A248649

/-! ## A248649.P10441392501664769227

`∩[A008784(n+1), A378480(n+1)]`
-/

namespace A248649.P10441392501664769227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248649.P10441392501664769227

namespace A248649

/-- `∩[A008784(n+1), A378480(n+1)]` -/
def P10441392501664769227.Spec : Prop :=
  ∀ n, (P10441392501664769227.a n : ℤ) = A248649 (n + 1)

end A248649

/-! ## A248649.P14393781564019779484

`∩[A020893(n+1), A378480(n+1)]`
-/

namespace A248649.P14393781564019779484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020893 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248649.P14393781564019779484

namespace A248649

/-- `∩[A020893(n+1), A378480(n+1)]` -/
def P14393781564019779484.Spec : Prop :=
  ∀ n, (P14393781564019779484.a n : ℤ) = A248649 (n + 1)

end A248649

/-! ## A248649.P966539556574537849

`∩[A024508(n+1), A378480(n+1)]`
-/

namespace A248649.P966539556574537849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024508 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248649.P966539556574537849

namespace A248649

/-- `∩[A024508(n+1), A378480(n+1)]` -/
def P966539556574537849.Spec : Prop :=
  ∀ n, (P966539556574537849.a n : ℤ) = A248649 (n + 1)

end A248649

/-! ## A248649.P2348454126812812349

`∩[A071011(n+1), A378480(n+1)]`
-/

namespace A248649.P2348454126812812349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248649.P2348454126812812349

namespace A248649

/-- `∩[A071011(n+1), A378480(n+1)]` -/
def P2348454126812812349.Spec : Prop :=
  ∀ n, (P2348454126812812349.a n : ℤ) = A248649 (n + 1)

end A248649

/-! ## A248649.P10118725585864766669

`∩[A118882(n+1), A378480(n+1)]`
-/

namespace A248649.P10118725585864766669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118882 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248649.P10118725585864766669

namespace A248649

/-- `∩[A118882(n+1), A378480(n+1)]` -/
def P10118725585864766669.Spec : Prop :=
  ∀ n, (P10118725585864766669.a n : ℤ) = A248649 (n + 1)

end A248649

/-! ## A248649.P14166203898757500582

`∩[A174051(n+1), A378480(n+1)]`
-/

namespace A248649.P14166203898757500582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248649.P14166203898757500582

namespace A248649

/-- `∩[A174051(n+1), A378480(n+1)]` -/
def P14166203898757500582.Spec : Prop :=
  ∀ n, (P14166203898757500582.a n : ℤ) = A248649 (n + 1)

end A248649

/-! ## A248649.P13509978173017766356

`∩[A274044(n+1), A378480(n+1)]`
-/

namespace A248649.P13509978173017766356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274044 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248649.P13509978173017766356

namespace A248649

/-- `∩[A274044(n+1), A378480(n+1)]` -/
def P13509978173017766356.Spec : Prop :=
  ∀ n, (P13509978173017766356.a n : ℤ) = A248649 (n + 1)

end A248649

/-!
# A248651: a(n) is the smallest number greater than a(n-1) such that in a(1) through a(n) no digit occurs more than once more than any other digit, starting with a(1) = 1.

The programs for A248651, there is no canonical definition to state claims against.
-/

/-! ## A248651.P9445878337047500766

`A002262(C(n, 9)²)+1+n`
-/

namespace A248651.P9445878337047500766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (Nat.choose n 9 ^ 2) + 1 + (n : ℤ)

end

end A248651.P9445878337047500766

/-! ## A248651.P15518879781071411736

`A349294(∑[1-(∑{digits}[n, #]-n)])`
-/

namespace A248651.P15518879781071411736
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349294 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A248651.P15518879781071411736

/-! ## A248651.P15788622633571571303

`A342591(A032571(n+1))`
-/

namespace A248651.P15788622633571571303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342591 (A032571 (n + 1)).toNat

end

end A248651.P15788622633571571303

/-! ## A248651.P15368138253135347622

`eq[A217657(n), A382954(n)]`
-/

namespace A248651.P15368138253135347622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217657 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382954 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248651.P15368138253135347622

/-! ## A248651.P3977574387534639764

`eq[A076881(n+2), A316345(n)]`
-/

namespace A248651.P3977574387534639764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076881 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316345 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A248651.P3977574387534639764

/-!
# A248652: Union of the factorial numbers (A000142) and the double factorials of odd numbers (A001147).

The programs for A248652, the canonical program `A248652.P8029625454289291401` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248652 has offset 1).

The definition of A248652 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248652.P8029625454289291401

`∪[(n+1)!, ∏[2*n+1]]`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248652

/-- `∪[(n+1)!, ∏[2*n+1]]` -/
def P8029625454289291401.Spec : Prop :=
  ∀ n, (P8029625454289291401.a n : ℤ) = A248652 (n + 1)

theorem P8029625454289291401.correct : P8029625454289291401.Spec := by
  intro n
  simp only [A248652, Nat.add_sub_cancel]

end A248652

/-! ## A248652.P2384609539495240902

`∪[(2*n+1)*a(n-1), (n+1)!]` with `a(0)=1`
-/

namespace A248652.P2384609539495240902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  (2 * n + 1) * f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n

end

end A248652.P2384609539495240902

namespace A248652

/-- `∪[(2*n+1)*a(n-1), (n+1)!]` -/
def P2384609539495240902.Spec : Prop :=
  ∀ n, (P2384609539495240902.a n : ℤ) = A248652 (n + 1)

end A248652

/-! ## A248652.P1544087399704017536

`∪[(n+1)*a(n-1), A001147(n+1)]` with `a(0)=1`
-/

namespace A248652.P1544087399704017536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  (n + 1) * f1 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A248652.P1544087399704017536

namespace A248652

/-- `∪[(n+1)*a(n-1), A001147(n+1)]` -/
def P1544087399704017536.Spec : Prop :=
  ∀ n, (P1544087399704017536.a n : ℤ) = A248652 (n + 1)

end A248652

/-! ## A248652.P4308030605787041880

`∪[A000142(n+1), A001147(n+1)]`
-/

namespace A248652.P4308030605787041880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A248652.P4308030605787041880

namespace A248652

/-- `∪[A000142(n+1), A001147(n+1)]` -/
def P4308030605787041880.Spec : Prop :=
  ∀ n, (P4308030605787041880.a n : ℤ) = A248652 (n + 1)

end A248652

/-! ## A248652.P9727008647392393660

`∩[A052421(n+1), A268645(n+1)]`
-/

namespace A248652.P9727008647392393660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052421 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268645 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248652.P9727008647392393660

namespace A248652

/-- `∩[A052421(n+1), A268645(n+1)]` -/
def P9727008647392393660.Spec : Prop :=
  ∀ n, (P9727008647392393660.a n : ℤ) = A248652 (n + 1)

end A248652

/-!
# A248653: E.g.f.: Sum_{n>=0} x^n * (2 + exp(n*x))^n.

The programs for A248653, there is no canonical definition to state claims against.
-/

/-! ## A248653.P3267948171181961259

`A248387(A000110(2*n))+A130400(n)`
-/

namespace A248653.P3267948171181961259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248387 (A000110 (2 * n)).toNat + A130400 n

end

end A248653.P3267948171181961259

/-!
# A248654: E.g.f.: Sum_{n>=0} x^n * (3 + exp(n*x))^n.

The programs for A248654, there is no canonical definition to state claims against.
-/

/-! ## A248654.P13245381322088717694

`A005187(A059760(n+1)+A003586(n+1))`
-/

namespace A248654.P13245381322088717694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A059760 (n + 1) + A003586 (n + 1)).toNat

end

end A248654.P13245381322088717694

/-!
# A248655: E.g.f.: Sum_{n>=0} x^n * (2*exp(n*x) - 1)^n.

The programs for A248655, there is no canonical definition to state claims against.
-/

/-! ## A248655.P5569765896608471854

`or(1, n)*A058037(ceil(2^(n-1)))`
-/

namespace A248655.P5569765896608471854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) * A058037 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat

end

end A248655.P5569765896608471854

/-!
# A248658: G.f.: Sum_{n>=0} x^n * Sum_{k=0..n} binomial(n,k)^3 * x^(2*k).

The programs for A248658, there is no canonical definition to state claims against.
-/

/-! ## A248658.P13143415915731635953

`A121643(A024651(n))`
-/

namespace A248658.P13143415915731635953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121643 (A024651 n).toNat

end

end A248658.P13143415915731635953

/-! ## A248658.P5656895828498675117

`A370802(A068030(n+1))`
-/

namespace A248658.P5656895828498675117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370802 (A068030 (n + 1)).toNat

end

end A248658.P5656895828498675117

/-!
# A248661: Initial members of prime quadruples (n, n+2, n+54, n+56).

The programs for A248661, there is no canonical definition to state claims against.
-/

/-! ## A248661.P6721312100648836570

`∩[A054799(n+1)-54, A054799(n+1)]`
-/

namespace A248661.P6721312100648836570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1) - 54

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248661.P6721312100648836570

/-!
# A248662: Numbers with the property: tau(n) > sopfr(n), or A000005(n) > A001414(n).

The programs for A248662, the canonical program `A248662.P15236440755590100314` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248662 has offset 1).

The definition of A248662 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 926 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248662.P15236440755590100314

`lt[A001414(n+1), A000005(n+1)]+1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A248662

/-- `lt[A001414(n+1), A000005(n+1)]+1` -/
def P15236440755590100314.Spec : Prop :=
  ∀ n, (P15236440755590100314.a n : ℤ) = A248662 (n + 1)

theorem P15236440755590100314.correct : P15236440755590100314.Spec := by
  intro n
  simp only [A248662, Nat.add_sub_cancel]

end A248662

/-! ## A248662.P17916225880710588969

`lt[A082299(n+1)*A082343(n+1), A000005(n+1)]+1`
-/

namespace A248662.P17916225880710588969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082299 (n + 1) * A082343 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A248662.P17916225880710588969

namespace A248662

/-- `lt[A082299(n+1)*A082343(n+1), A000005(n+1)]+1` -/
def P17916225880710588969.Spec : Prop :=
  ∀ n, (P17916225880710588969.a n : ℤ) = A248662 (n + 1)

end A248662

/-! ## A248662.P13349992346974379573

`lt[A036288(n+1), A334954(n+1)]+1`
-/

namespace A248662.P13349992346974379573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334954 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A248662.P13349992346974379573

namespace A248662

/-- `lt[A036288(n+1), A334954(n+1)]+1` -/
def P13349992346974379573.Spec : Prop :=
  ∀ n, (P13349992346974379573.a n : ℤ) = A248662 (n + 1)

end A248662

/-! ## A248662.P8222862838939574721

`lt[A074373(n+1), A000005(n+1)²]+1`
-/

namespace A248662.P8222862838939574721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074373 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A248662.P8222862838939574721

namespace A248662

/-- `lt[A074373(n+1), A000005(n+1)²]+1` -/
def P8222862838939574721.Spec : Prop :=
  ∀ n, (P8222862838939574721.a n : ℤ) = A248662 (n + 1)

end A248662

/-! ## A248662.P7916258624530899531

`lt[A025281(n+1)-A025281(n), A000005(n+1)]+1`
-/

namespace A248662.P7916258624530899531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025281 (n + 1) - A025281 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A248662.P7916258624530899531

namespace A248662

/-- `lt[A025281(n+1)-A025281(n), A000005(n+1)]+1` -/
def P7916258624530899531.Spec : Prop :=
  ∀ n, (P7916258624530899531.a n : ℤ) = A248662 (n + 1)

end A248662

/-!
# A248663: Binary encoding of the prime factors of the squarefree part of n.

The programs for A248663, the canonical program `A248663.P4155660683917625723` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248663 has offset 1).

The definition of A248663 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A248663.P4155660683917625723

`A048675(A007913(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A248663

/-- `A048675(A007913(n+1))` -/
def P4155660683917625723.Spec : Prop :=
  ∀ n, P4155660683917625723.a n = A248663 (n + 1)

theorem P4155660683917625723.correct : P4155660683917625723.Spec := by
  intro n
  simp only [A248663, Nat.add_sub_cancel]

end A248663

/-! ## A248663.P16055146146297498494

`A048672(A100112(A007913(n+1)))`
-/

namespace A248663.P16055146146297498494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048672 (A100112 (A007913 (n + 1)).toNat).toNat

end

end A248663.P16055146146297498494

namespace A248663

/-- `A048672(A100112(A007913(n+1)))` -/
def P16055146146297498494.Spec : Prop :=
  ∀ n, P16055146146297498494.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P8171655423203202339

`A048675(root(((n+1)/∏{p}[n+1, #^val(n+1, #²)]²)², 2))`
-/

namespace A248663.P8171655423203202339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048675 (SequenceMachineLib.roundAway ((((n + 1 : ℚ) / (((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℚ)) ^ 2 : ℝ) ^ (1 / (2 : ℝ)))).toNat

end

end A248663.P8171655423203202339

namespace A248663

/-- `A048675(root(((n+1)/∏{p}[n+1, #^val(n+1, #²)]²)², 2))` -/
def P8171655423203202339.Spec : Prop :=
  ∀ n, P8171655423203202339.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P3799712785594005530

`A331740(Δ[A069891(n)])`
-/

namespace A248663.P3799712785594005530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331740 (f1 (n + 1) - f1 n).toNat

end

end A248663.P3799712785594005530

namespace A248663

/-- `A331740(Δ[A069891(n)])` -/
def P3799712785594005530.Spec : Prop :=
  ∀ n, P3799712785594005530.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P10659789442942725889

`A087207(A007913(1+n))`
-/

namespace A248663.P10659789442942725889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087207 (A007913 (1 + n)).toNat

end

end A248663.P10659789442942725889

namespace A248663

/-- `A087207(A007913(1+n))` -/
def P10659789442942725889.Spec : Prop :=
  ∀ n, P10659789442942725889.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P8423191569473637249

`A156552(A335423(n+1))`
-/

namespace A248663.P8423191569473637249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (A335423 (n + 1)).toNat

end

end A248663.P8423191569473637249

namespace A248663

/-- `A156552(A335423(n+1))` -/
def P8423191569473637249.Spec : Prop :=
  ∀ n, P8423191569473637249.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P14003245591505656868

`A334872(2*2*A007913(n+1))`
-/

namespace A248663.P14003245591505656868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334872 (2 * (2 * A007913 (n + 1))).toNat

end

end A248663.P14003245591505656868

namespace A248663

/-- `A334872(2*2*A007913(n+1))` -/
def P14003245591505656868.Spec : Prop :=
  ∀ n, P14003245591505656868.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P1739989109759018306

`A285330((n+1)/A008833(n+1))`
-/

namespace A248663.P1739989109759018306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285330 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A008833 (n + 1) : ℚ))).toNat

end

end A248663.P1739989109759018306

namespace A248663

/-- `A285330((n+1)/A008833(n+1))` -/
def P1739989109759018306.Spec : Prop :=
  ∀ n, P1739989109759018306.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P7270813910213979146

`A334871((n+1)/A008833(n+1))`
-/

namespace A248663.P7270813910213979146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334871 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A008833 (n + 1) : ℚ))).toNat

end

end A248663.P7270813910213979146

namespace A248663

/-- `A334871((n+1)/A008833(n+1))` -/
def P7270813910213979146.Spec : Prop :=
  ∀ n, P7270813910213979146.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P17217858743853731159

`A335426(A053143(n+1)/(n+1))`
-/

namespace A248663.P17217858743853731159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335426 (SequenceMachineLib.roundAway ((A053143 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A248663.P17217858743853731159

namespace A248663

/-- `A335426(A053143(n+1)/(n+1))` -/
def P17217858743853731159.Spec : Prop :=
  ∀ n, P17217858743853731159.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P7630007278586037148

`A048675(n+1)-A048675(A008833(n+1))`
-/

namespace A248663.P7630007278586037148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048675 (n + 1) - A048675 (A008833 (n + 1)).toNat

end

end A248663.P7630007278586037148

namespace A248663

/-- `A048675(n+1)-A048675(A008833(n+1))` -/
def P7630007278586037148.Spec : Prop :=
  ∀ n, P7630007278586037148.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P11914052276315068814

`A334871(n+1)-A334871(A008833(n+1))`
-/

namespace A248663.P11914052276315068814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334871 (n + 1) - A334871 (A008833 (n + 1)).toNat

end

end A248663.P11914052276315068814

namespace A248663

/-- `A334871(n+1)-A334871(A008833(n+1))` -/
def P11914052276315068814.Spec : Prop :=
  ∀ n, P11914052276315068814.a n = A248663 (n + 1)

end A248663

/-! ## A248663.P13701550755922903090

`A334109(A055491(n+1))`
-/

namespace A248663.P13701550755922903090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334109 (A055491 (n + 1)).toNat

end

end A248663.P13701550755922903090

namespace A248663

/-- `A334109(A055491(n+1))` -/
def P13701550755922903090.Spec : Prop :=
  ∀ n, P13701550755922903090.a n = A248663 (n + 1)

end A248663

/-!
# A248664: Triangular array of coefficients of polynomials p(n,k) defined in Comments.

The programs for A248664, the canonical program `A248664.P6767391308922541555` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248664 has offset 1).

The definition of A248664 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1512 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248664.P6767391308922541555

`A076112(n+1)*A248669(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A248664

/-- `A076112(n+1)*A248669(n+1)` -/
def P6767391308922541555.Spec : Prop :=
  ∀ n, P6767391308922541555.a n = A248664 (n + 1)

theorem P6767391308922541555.correct : P6767391308922541555.Spec := by
  intro n
  simp only [A248664, Nat.add_sub_cancel]

end A248664

/-! ## A248664.P14494017180412117413

`A076112(1+n)*A248670(A038722(n+1))`
-/

namespace A248664.P14494017180412117413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076112 (1 + n) * A248670 (A038722 (n + 1)).toNat

end

end A248664.P14494017180412117413

namespace A248664

/-- `A076112(1+n)*A248670(A038722(n+1))` -/
def P14494017180412117413.Spec : Prop :=
  ∀ n, P14494017180412117413.a n = A248664 (n + 1)

end A248664

/-! ## A248664.P8248506992395983912

`A248665(A038722(n+1))`
-/

namespace A248664.P8248506992395983912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248665 (A038722 (n + 1)).toNat

end

end A248664.P8248506992395983912

namespace A248664

/-- `A248665(A038722(n+1))` -/
def P8248506992395983912.Spec : Prop :=
  ∀ n, P8248506992395983912.a n = A248664 (n + 1)

end A248664

/-!
# A248665: Triangular array of coefficients of polynomials p(n,x) defined in Comments; these are the polynomials defined at A248664, but here the coefficients are written in the order of decreasing powers of x.

The programs for A248665, the canonical program `A248665.P1449544776491715540` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248665 has offset 1).

The definition of A248665 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1492 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248665.P1449544776491715540

`A095888(1+n)*A248670(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A248665

/-- `A095888(1+n)*A248670(n+1)` -/
def P1449544776491715540.Spec : Prop :=
  ∀ n, P1449544776491715540.a n = A248665 (n + 1)

theorem P1449544776491715540.correct : P1449544776491715540.Spec := by
  intro n
  simp only [A248665, Nat.add_sub_cancel]

end A248665

/-! ## A248665.P12481445091627241574

`A076112(A038722(n+1))*A248670(n+1)`
-/

namespace A248665.P12481445091627241574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076112 (A038722 (n + 1)).toNat * A248670 (n + 1)

end

end A248665.P12481445091627241574

namespace A248665

/-- `A076112(A038722(n+1))*A248670(n+1)` -/
def P12481445091627241574.Spec : Prop :=
  ∀ n, P12481445091627241574.a n = A248665 (n + 1)

end A248665

/-! ## A248665.P7813533818471588679

`A248664(A038722(n+1))`
-/

namespace A248665.P7813533818471588679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248664 (A038722 (n + 1)).toNat

end

end A248665.P7813533818471588679

namespace A248665

/-- `A248664(A038722(n+1))` -/
def P7813533818471588679.Spec : Prop :=
  ∀ n, P7813533818471588679.a n = A248665 (n + 1)

end A248665

/-!
# A248666: Greatest common divisor of the coefficients of the polynomial p(n,x) defined in Comments.

The programs for A248666, there is no canonical definition to state claims against.
-/

/-! ## A248666.P17972450069145366181

`gcd(32^(8/2)+4, n+1)`
-/

namespace A248666.P17972450069145366181
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((32 : ℝ) ^ ((8 : ℚ) / 2 : ℝ) + 4)) (n + 1 : ℤ)

end

end A248666.P17972450069145366181

/-! ## A248666.P12752358487422490904

`n%(2*A124781(3*n))+1`
-/

namespace A248666.P12752358487422490904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (2 * A124781 (3 * n)) + 1

end

end A248666.P12752358487422490904

/-! ## A248666.P8798006388032447177

`A370181(A004800(n+1))`
-/

namespace A248666.P8798006388032447177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370181 (A004800 (n + 1)).toNat

end

end A248666.P8798006388032447177

/-!
# A248667: Numbers k for which coefficients of the polynomial p(k,x) defined in Comments are relatively prime.

The programs for A248667, the canonical program `A248667.P7153852537521096402` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248667 has offset 1).

The definition of A248667 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1470 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248667.P7153852537521096402

`record[A124782(2+n)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A248667

/-- `record[A124782(2+n)]` -/
def P7153852537521096402.Spec : Prop :=
  ∀ n, P7153852537521096402.a n = A248667 (n + 1)

theorem P7153852537521096402.correct : P7153852537521096402.Spec := by
  intro n
  simp only [A248667, Nat.add_sub_cancel]

end A248667

/-! ## A248667.P1863895620963988437

`record[A124782(n)^floor(atan(n))]`
-/

namespace A248667.P1863895620963988437
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124782 n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248667.P1863895620963988437

namespace A248667

/-- `record[A124782(n)^floor(atan(n))]` -/
def P1863895620963988437.Spec : Prop :=
  ∀ n, P1863895620963988437.a n = (A248667 (n + 1) : ℚ)

end A248667

/-! ## A248667.P14054143529321022961

`record[A123901(2*n+1)^(n%2)]`
-/

namespace A248667.P14054143529321022961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123901 (2 * n + 1) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248667.P14054143529321022961

namespace A248667

/-- `record[A123901(2*n+1)^(n%2)]` -/
def P14054143529321022961.Spec : Prop :=
  ∀ n, P14054143529321022961.a n = A248667 (n + 1)

end A248667

/-! ## A248667.P783241798393856962

`record[A123901(3*n)/3]`
-/

namespace A248667.P783241798393856962
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123901 (3 * n) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248667.P783241798393856962

namespace A248667

/-- `record[A123901(3*n)/3]` -/
def P783241798393856962.Spec : Prop :=
  ∀ n, P783241798393856962.a n = (A248667 (n + 1) : ℚ)

end A248667

/-! ## A248667.P15337810907981574518

`record[A124782(3*n)/3]`
-/

namespace A248667.P15337810907981574518
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124782 (3 * n) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248667.P15337810907981574518

namespace A248667

/-- `record[A124782(3*n)/3]` -/
def P15337810907981574518.Spec : Prop :=
  ∀ n, P15337810907981574518.a n = (A248667 (n + 1) : ℚ)

end A248667

/-! ## A248667.P8820425721989788188

`eq[1, A124780(3*n)]+1`
-/

namespace A248667.P8820425721989788188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124780 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A248667.P8820425721989788188

namespace A248667

/-- `eq[1, A124780(3*n)]+1` -/
def P8820425721989788188.Spec : Prop :=
  ∀ n, (P8820425721989788188.a n : ℤ) = A248667 (n + 1)

end A248667

/-! ## A248667.P2933476937225299583

`eq[1, A124781(3*n)]+1`
-/

namespace A248667.P2933476937225299583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124781 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A248667.P2933476937225299583

namespace A248667

/-- `eq[1, A124781(3*n)]+1` -/
def P2933476937225299583.Spec : Prop :=
  ∀ n, (P2933476937225299583.a n : ℤ) = A248667 (n + 1)

end A248667

/-! ## A248667.P13260804736792054518

`eq[1, A124781(abs(3*(1-n)))]`
-/

namespace A248667.P13260804736792054518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124781 |3 * (1 - (n : ℤ))|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A248667.P13260804736792054518

namespace A248667

/-- `eq[1, A124781(abs(3*(1-n)))]` -/
def P13260804736792054518.Spec : Prop :=
  ∀ n, (P13260804736792054518.a n : ℤ) = A248667 (n + 1)

end A248667

/-! ## A248667.P10692262645191888519

`record[A006083(A123901(n))]`
-/

namespace A248667.P10692262645191888519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006083 (A123901 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248667.P10692262645191888519

namespace A248667

/-- `record[A006083(A123901(n))]` -/
def P10692262645191888519.Spec : Prop :=
  ∀ n, P10692262645191888519.a n = A248667 (n + 1)

end A248667

/-! ## A248667.P12025014094242075027

`record[A093803(A124782(n))]`
-/

namespace A248667.P12025014094242075027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093803 (A124782 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248667.P12025014094242075027

namespace A248667

/-- `record[A093803(A124782(n))]` -/
def P12025014094242075027.Spec : Prop :=
  ∀ n, P12025014094242075027.a n = A248667 (n + 1)

end A248667

/-! ## A248667.P4823198810460862352

`record[A006083(record[A124782(n)])]`
-/

namespace A248667.P4823198810460862352
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006083 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248667.P4823198810460862352

namespace A248667

/-- `record[A006083(record[A124782(n)])]` -/
def P4823198810460862352.Spec : Prop :=
  ∀ n, P4823198810460862352.a n = A248667 (n + 1)

end A248667

/-!
# A248668: Sum of the numbers in the n-th row of the array at A248664.

The programs for A248668, the canonical program `A248668.P9214061138748243873` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248668 has offset 1).

The definition of A248668 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A248668.P9214061138748243873

`∑{#}[n, #!*C(2*(n+1)-1, #)]`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248668

/-- `∑{#}[n, #!*C(2*(n+1)-1, #)]` -/
def P9214061138748243873.Spec : Prop :=
  ∀ n, (P9214061138748243873.a n : ℤ) = A248668 (n + 1)

theorem P9214061138748243873.correct : P9214061138748243873.Spec := by
  intro n
  simp only [A248668, Nat.add_sub_cancel]

end A248668

/-! ## A248668.P7812815620051230441

`A347667(A056220(n+1))`
-/

namespace A248668.P7812815620051230441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347667 (A056220 (n + 1)).toNat

end

end A248668.P7812815620051230441

namespace A248668

/-- `A347667(A056220(n+1))` -/
def P7812815620051230441.Spec : Prop :=
  ∀ n, P7812815620051230441.a n = A248668 (n + 1)

end A248668

/-! ## A248668.P14041857618935733509

`A038156(2*n+1)%A000407(n)+1`
-/

namespace A248668.P14041857618935733509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038156 (2 * n + 1)) (A000407 n) + 1

end

end A248668.P14041857618935733509

namespace A248668

/-- `A038156(2*n+1)%A000407(n)+1` -/
def P14041857618935733509.Spec : Prop :=
  ∀ n, P14041857618935733509.a n = A248668 (n + 1)

end A248668

/-!
# A248669: Triangular array of coefficients of polynomials q(n,k) defined in Comments.

The programs for A248669, the canonical program `A248669.P6679644038582547592` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248669 has offset 1).

The definition of A248669 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2485 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248669.P6679644038582547592

`T(T(n-1,k-1), 2*T(n-1,k-1))+T(n-1,k-1)+row(n)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248669

/-- `T(T(n-1,k-1), 2*T(n-1,k-1))+T(n-1,k-1)+row(n)*T(n-1,k)` -/
def P6679644038582547592.Spec : Prop :=
  ∀ n, (P6679644038582547592.a n : ℤ) = A248669 (n + 1)

theorem P6679644038582547592.correct : P6679644038582547592.Spec := by
  intro n
  simp only [A248669, Nat.add_sub_cancel]

end A248669

/-! ## A248669.P14842838158782797215

`A010054(n)+T(n-1,k-1)+row(n)*T(n-1,k)` with `a(0)=1`
-/

namespace A248669.P14842838158782797215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010054 n + (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUp a n)

end

end A248669.P14842838158782797215

namespace A248669

/-- `A010054(n)+T(n-1,k-1)+row(n)*T(n-1,k)` -/
def P14842838158782797215.Spec : Prop :=
  ∀ n, P14842838158782797215.a n = A248669 (n + 1)

end A248669

/-! ## A248669.P11688155760860256816

`A248670(A038722(1+n))`
-/

namespace A248669.P11688155760860256816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248670 (A038722 (1 + n)).toNat

end

end A248669.P11688155760860256816

namespace A248669

/-- `A248670(A038722(1+n))` -/
def P11688155760860256816.Spec : Prop :=
  ∀ n, P11688155760860256816.a n = A248669 (n + 1)

end A248669

/-! ## A248669.P913812024661698130

`A248664(n+1)/A076112(n+1)`
-/

namespace A248669.P913812024661698130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248664 (n + 1) : ℚ) / (A076112 (n + 1) : ℚ)

end

end A248669.P913812024661698130

namespace A248669

/-- `A248664(n+1)/A076112(n+1)` -/
def P913812024661698130.Spec : Prop :=
  ∀ n, P913812024661698130.a n = (A248669 (n + 1) : ℚ)

end A248669

/-!
# A248670: Triangular array of coefficients of polynomials q defined in Comments; the coefficients are written in the order of decreasing powers of x.

The programs for A248670, the canonical program `A248670.P16891588592594497232` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248670 has offset 1).

The definition of A248670 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2547 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248670.P814423631094329710

`row(n)*T(n-1,k-1)+a(n-row(n))` with `a(0)=1`
-/

namespace A248670.P814423631094329710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow n * SequenceMachineLib.triUpLeft a n + a (n - SequenceMachineLib.triRow n)

end

end A248670.P814423631094329710

namespace A248670

/-- `row(n)*T(n-1,k-1)+a(n-row(n))` -/
def P814423631094329710.Spec : Prop :=
  ∀ n, (P814423631094329710.a n : ℤ) = A248670 (n + 1)

end A248670

/-! ## A248670.P16891588592594497232

`T(col(n), T(n-1,k))+T(n-1,k)+row(n)*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248670

/-- `T(col(n), T(n-1,k))+T(n-1,k)+row(n)*T(n-1,k-1)` -/
def P16891588592594497232.Spec : Prop :=
  ∀ n, (P16891588592594497232.a n : ℤ) = A248670 (n + 1)

theorem P16891588592594497232.correct : P16891588592594497232.Spec := by
  intro n
  simp only [A248670, Nat.add_sub_cancel]

end A248670

/-! ## A248670.P18324976399746512051

`T(1, 2*T(n-1,k))+T(n-1,k)+row(n)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A248670.P18324976399746512051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a 1 (2 * SequenceMachineLib.triUp a n : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n * SequenceMachineLib.triUpLeft a n

end

end A248670.P18324976399746512051

namespace A248670

/-- `T(1, 2*T(n-1,k))+T(n-1,k)+row(n)*T(n-1,k-1)` -/
def P18324976399746512051.Spec : Prop :=
  ∀ n, (P18324976399746512051.a n : ℤ) = A248670 (n + 1)

end A248670

/-! ## A248670.P11515864320738891251

`A248669(A038722(n+1))`
-/

namespace A248670.P11515864320738891251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248669 (A038722 (n + 1)).toNat

end

end A248670.P11515864320738891251

namespace A248670

/-- `A248669(A038722(n+1))` -/
def P11515864320738891251.Spec : Prop :=
  ∀ n, P11515864320738891251.a n = A248670 (n + 1)

end A248670

/-! ## A248670.P3575670677829268885

`A248665(n+1)/A095888(n+1)`
-/

namespace A248670.P3575670677829268885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248665 (n + 1) : ℚ) / (A095888 (n + 1) : ℚ)

end

end A248670.P3575670677829268885

namespace A248670

/-- `A248665(n+1)/A095888(n+1)` -/
def P3575670677829268885.Spec : Prop :=
  ∀ n, P3575670677829268885.a n = (A248670 (n + 1) : ℚ)

end A248670

/-!
# A248671: Number of subgroups of the dihedral group Dn that are intersections of some maximal subgroups.

The programs for A248671, the canonical program `A248671.P13482163374788990009` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248671 has offset 1).

The definition of A248671 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A248671.P13482163374788990009

`∑{d}[∏{p}[n+1, #], #+1]-1`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248671

/-- `∑{d}[∏{p}[n+1, #], #+1]-1` -/
def P13482163374788990009.Spec : Prop :=
  ∀ n, P13482163374788990009.a n = A248671 (n + 1)

theorem P13482163374788990009.correct : P13482163374788990009.Spec := by
  intro n
  simp only [A248671, Nat.add_sub_cancel]

end A248671

/-! ## A248671.P1180725090149287497

`∏{p}[n+1, #+1]+∏{p}[n+1, 2%#²]-1`
-/

namespace A248671.P1180725090149287497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (p + 1) : ℕ) : ℤ) + (((∏ p ∈ Nat.primeFactors (f2 n), 2 % p ^ 2 : ℕ) : ℤ) - 1)

end

end A248671.P1180725090149287497

namespace A248671

/-- `∏{p}[n+1, #+1]+∏{p}[n+1, 2%#²]-1` -/
def P1180725090149287497.Spec : Prop :=
  ∀ n, P1180725090149287497.a n = A248671 (n + 1)

end A248671

/-! ## A248671.P132396776744181672

`A007503(∏{p}[1+n, #])-1`
-/

namespace A248671.P132396776744181672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (∏ p ∈ Nat.primeFactors (f1 n), p) - 1

end

end A248671.P132396776744181672

namespace A248671

/-- `A007503(∏{p}[1+n, #])-1` -/
def P132396776744181672.Spec : Prop :=
  ∀ n, P132396776744181672.a n = A248671 (n + 1)

end A248671

/-! ## A248671.P10371971762525015282

`∑{d}[∏{p}[n+1, #], A065475(#)]`
-/

namespace A248671.P10371971762525015282
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A065475 d

end

end A248671.P10371971762525015282

namespace A248671

/-- `∑{d}[∏{p}[n+1, #], A065475(#)]` -/
def P10371971762525015282.Spec : Prop :=
  ∀ n, P10371971762525015282.a n = A248671 (n + 1)

end A248671

/-! ## A248671.P2457370424744161443

`∑{d}[A007947(n+1), #+1]-1`
-/

namespace A248671.P2457370424744161443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, (d + 1) : ℕ) : ℤ) - 1

end

end A248671.P2457370424744161443

namespace A248671

/-- `∑{d}[A007947(n+1), #+1]-1` -/
def P2457370424744161443.Spec : Prop :=
  ∀ n, P2457370424744161443.a n = A248671 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2457370424744161443.correct : P2457370424744161443.Spec := by
  sequence_tactic Tactics.offset_window_closers [A248671] [A248671.P2457370424744161443.f1, A248671.P2457370424744161443.a, A248671.P13482163374788990009.f2, A248671.P13482163374788990009.f1, A248671.P13482163374788990009.a] []

end A248671

/-! ## A248671.P8701622063385403801

`∑{d}[1-A066503(n+1)+n, #+1]-1`
-/

namespace A248671.P8701622063385403801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A066503 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, (d + 1) : ℕ) : ℤ) - 1

end

end A248671.P8701622063385403801

namespace A248671

/-- `∑{d}[1-A066503(n+1)+n, #+1]-1` -/
def P8701622063385403801.Spec : Prop :=
  ∀ n, P8701622063385403801.a n = A248671 (n + 1)

end A248671

/-! ## A248671.P6938619743035986484

`∑{d}[A073353(n+1)-(n+1), #+1]-1`
-/

namespace A248671.P6938619743035986484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073353 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, (d + 1) : ℕ) : ℤ) - 1

end

end A248671.P6938619743035986484

namespace A248671

/-- `∑{d}[A073353(n+1)-(n+1), #+1]-1` -/
def P6938619743035986484.Spec : Prop :=
  ∀ n, P6938619743035986484.a n = A248671 (n + 1)

end A248671

/-! ## A248671.P13823700184056645099

`A032741(∏{p}[n+1, #])+∏{p}[n+1, #+1]`
-/

namespace A248671.P13823700184056645099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (∏ p ∈ Nat.primeFactors (f1 n), p) + ((∏ p ∈ Nat.primeFactors (f2 n), (p + 1) : ℕ) : ℤ)

end

end A248671.P13823700184056645099

namespace A248671

/-- `A032741(∏{p}[n+1, #])+∏{p}[n+1, #+1]` -/
def P13823700184056645099.Spec : Prop :=
  ∀ n, P13823700184056645099.a n = A248671 (n + 1)

end A248671

/-! ## A248671.P4431655726534442368

`A000225(∑{p}[n+1, gcd(n, #)])+∏{p}[n+1, #+1]`
-/

namespace A248671.P4431655726534442368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p) + ((∏ p ∈ Nat.primeFactors (f2 n), (p + 1) : ℕ) : ℤ)

end

end A248671.P4431655726534442368

namespace A248671

/-- `A000225(∑{p}[n+1, gcd(n, #)])+∏{p}[n+1, #+1]` -/
def P4431655726534442368.Spec : Prop :=
  ∀ n, P4431655726534442368.a n = A248671 (n + 1)

end A248671

/-! ## A248671.P11395196963529624967

`A000203(∏{p}[n+1, #])+∏{p}[n+1, 2%#²]-1`
-/

namespace A248671.P11395196963529624967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (∏ p ∈ Nat.primeFactors (f1 n), p) + (((∏ p ∈ Nat.primeFactors (f2 n), 2 % p ^ 2 : ℕ) : ℤ) - 1)

end

end A248671.P11395196963529624967

namespace A248671

/-- `A000203(∏{p}[n+1, #])+∏{p}[n+1, 2%#²]-1` -/
def P11395196963529624967.Spec : Prop :=
  ∀ n, P11395196963529624967.a n = A248671 (n + 1)

end A248671

/-! ## A248671.P4957342042138544565

`A309307(n+1)+A048250(n+1)`
-/

namespace A248671.P4957342042138544565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309307 (n + 1) + A048250 (n + 1)

end

end A248671.P4957342042138544565

namespace A248671

/-- `A309307(n+1)+A048250(n+1)` -/
def P4957342042138544565.Spec : Prop :=
  ∀ n, P4957342042138544565.a n = A248671 (n + 1)

end A248671

/-!
# A248686: Triangular array of multinomial coefficients: T(n,k) = n!/(n(1)!*n(2)!* ... *n(k)!), where n(i) = floor((n + i - 1)/k) for i = 1 .. k.

The programs for A248686, there is no canonical definition to state claims against.
-/

/-! ## A248686.P8405450823713398498

`A036038(∑[A008284(n+1)])`
-/

namespace A248686.P8405450823713398498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036038 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A248686.P8405450823713398498

/-! ## A248686.P967213800744794475

`∑[char[∑[n]]]!/A335109(n+1)`
-/

namespace A248686.P967213800744794475
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (A335109 (n + 1) : ℚ)

end

end A248686.P967213800744794475

/-! ## A248686.P9284600058713122432

`Δ[A200748(n)]/A335109(n+1)`
-/

namespace A248686.P9284600058713122432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200748 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A335109 (n + 1) : ℚ)

end

end A248686.P9284600058713122432

/-! ## A248686.P16241238874798773317

`A130493(n+1)/A335109(n+1)`
-/

namespace A248686.P16241238874798773317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130493 (n + 1) : ℚ) / (A335109 (n + 1) : ℚ)

end

end A248686.P16241238874798773317

/-! ## A248686.P14755497897845075982

`Δ[A051683(n+1)]/A335109(n+1)`
-/

namespace A248686.P14755497897845075982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051683 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A335109 (n + 1) : ℚ)

end

end A248686.P14755497897845075982

/-! ## A248686.P413003664700913165

`A028421(A127739(n+1))/A335109(n+1)`
-/

namespace A248686.P413003664700913165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028421 (A127739 (n + 1)).toNat : ℚ) / (A335109 (n + 1) : ℚ)

end

end A248686.P413003664700913165

/-!
# A248687: Sum of the numbers in row n of the triangular array at A248686.

The programs for A248687, there is no canonical definition to state claims against.
-/

/-! ## A248687.P6382857489946315396

`A273662(A305128(n)+A052572(n))`
-/

namespace A248687.P6382857489946315396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273662 (A305128 n + A052572 n).toNat

end

end A248687.P6382857489946315396

/-! ## A248687.P7535915419934084171

`or(A000720(A346845(n+1)), A177510(n))`
-/

namespace A248687.P7535915419934084171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000720 (A346845 (n + 1)).toNat) (A177510 n)

end

end A248687.P7535915419934084171

/-!
# A248692: Fully multiplicative with a(prime(i)) = 2^i; If n = Product_{k >= 1} (p_k)^(c_k) where p_k is k-th prime A000040(k) and c_k >= 0 then a(n) = Product_{k >= 1} 2^(k*c_k).

The programs for A248692, the canonical program `A248692.P1706809774081457484` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248692 has offset 1).

The definition of A248692 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A248692.P8443528389735852411

`2^A056239(n+1)`
-/

namespace A248692.P8443528389735852411
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A056239 (n + 1) : ℤ)

end

end A248692.P8443528389735852411

namespace A248692

/-- `2^A056239(n+1)` -/
def P8443528389735852411.Spec : Prop :=
  ∀ n, P8443528389735852411.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P1706809774081457484

`A000079(A056239(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A248692

/-- `A000079(A056239(n+1))` -/
def P1706809774081457484.Spec : Prop :=
  ∀ n, P1706809774081457484.a n = A248692 (n + 1)

theorem P1706809774081457484.correct : P1706809774081457484.Spec := by
  intro n
  simp only [A248692, Nat.add_sub_cancel]

end A248692

/-! ## A248692.P8823413184881415462

`2^∑{d}[1+n, A297109(#)]`
-/

namespace A248692.P8823413184881415462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ d ∈ Nat.divisors (f1 n), A297109 d : ℤ)

end

end A248692.P8823413184881415462

namespace A248692

/-- `2^∑{d}[1+n, A297109(#)]` -/
def P8823413184881415462.Spec : Prop :=
  ∀ n, P8823413184881415462.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P14990051008160425542

`2^(A316436(2*(n+1))-1)`
-/

namespace A248692.P14990051008160425542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A316436 (2 * (n + 1)) - 1 : ℤ)

end

end A248692.P14990051008160425542

namespace A248692

/-- `2^(A316436(2*(n+1))-1)` -/
def P14990051008160425542.Spec : Prop :=
  ∀ n, P14990051008160425542.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P6486739986413606740

`2*a(A252461(n+1)-1)` with `a(0)=1`
-/

namespace A248692.P6486739986413606740
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (A252461 (n + 1) - 1).toNat

end

end A248692.P6486739986413606740

namespace A248692

/-- `2*a(A252461(n+1)-1)` -/
def P6486739986413606740.Spec : Prop :=
  ∀ n, (P6486739986413606740.a n : ℤ) = A248692 (n + 1)

end A248692

/-! ## A248692.P10155078132786786804

`2^(n+1-A178503(n+1))`
-/

namespace A248692.P10155078132786786804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n + 1 : ℤ) - A178503 (n + 1) : ℤ)

end

end A248692.P10155078132786786804

namespace A248692

/-- `2^(n+1-A178503(n+1))` -/
def P10155078132786786804.Spec : Prop :=
  ∀ n, P10155078132786786804.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P8156222416093967207

`2^(A380345(n+1)-(n+1))`
-/

namespace A248692.P8156222416093967207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A380345 (n + 1) - (n + 1 : ℤ) : ℤ)

end

end A248692.P8156222416093967207

namespace A248692

/-- `2^(A380345(n+1)-(n+1))` -/
def P8156222416093967207.Spec : Prop :=
  ∀ n, P8156222416093967207.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P12820332038651840477

`A011782(A056239(n+1)+1)`
-/

namespace A248692.P12820332038651840477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A056239 (n + 1) + 1).toNat

end

end A248692.P12820332038651840477

namespace A248692

/-- `A011782(A056239(n+1)+1)` -/
def P12820332038651840477.Spec : Prop :=
  ∀ n, P12820332038651840477.a n = A248692 (n + 1)

end A248692

/-! ## A248692.P7680243637719085118

`A131577(A056239(n+1)+1)`
-/

namespace A248692.P7680243637719085118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A056239 (n + 1) + 1).toNat

end

end A248692.P7680243637719085118

namespace A248692

/-- `A131577(A056239(n+1)+1)` -/
def P7680243637719085118.Spec : Prop :=
  ∀ n, P7680243637719085118.a n = A248692 (n + 1)

end A248692

/-! ## A248692.P1432779467173012133

`A016116(2*A056239(n+1))`
-/

namespace A248692.P1432779467173012133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (2 * A056239 (n + 1)).toNat

end

end A248692.P1432779467173012133

namespace A248692

/-- `A016116(2*A056239(n+1))` -/
def P1432779467173012133.Spec : Prop :=
  ∀ n, P1432779467173012133.a n = A248692 (n + 1)

end A248692

/-! ## A248692.P15802813522473472736

`A077958(3*A056239(n+1))`
-/

namespace A248692.P15802813522473472736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077958 (3 * A056239 (n + 1)).toNat

end

end A248692.P15802813522473472736

namespace A248692

/-- `A077958(3*A056239(n+1))` -/
def P15802813522473472736.Spec : Prop :=
  ∀ n, P15802813522473472736.a n = A248692 (n + 1)

end A248692

/-! ## A248692.P13493572180333863259

`A336125(A008578(A056239(2*n+n+3)))`
-/

namespace A248692.P13493572180333863259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336125 (A008578 (A056239 (2 * n + (n + 3))).toNat).toNat

end

end A248692.P13493572180333863259

namespace A248692

/-- `A336125(A008578(A056239(2*n+n+3)))` -/
def P13493572180333863259.Spec : Prop :=
  ∀ n, P13493572180333863259.a n = A248692 (n + 1)

end A248692

/-! ## A248692.P6231760592234130731

`A052509(2*(A056239(n+1)+1)²)`
-/

namespace A248692.P6231760592234130731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052509 (2 * (A056239 (n + 1) + 1) ^ 2).toNat

end

end A248692.P6231760592234130731

namespace A248692

/-- `A052509(2*(A056239(n+1)+1)²)` -/
def P6231760592234130731.Spec : Prop :=
  ∀ n, P6231760592234130731.a n = A248692 (n + 1)

end A248692

/-! ## A248692.P16328681844030051091

`A130321(2*A316436(2*(n+1))²)`
-/

namespace A248692.P16328681844030051091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 (2 * A316436 (2 * (n + 1)) ^ 2).toNat

end

end A248692.P16328681844030051091

namespace A248692

/-- `A130321(2*A316436(2*(n+1))²)` -/
def P16328681844030051091.Spec : Prop :=
  ∀ n, P16328681844030051091.a n = A248692 (n + 1)

end A248692

/-! ## A248692.P1538016179780538935

`A007283(n)/A007283(n-A056239(n+1))`
-/

namespace A248692.P1538016179780538935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007283 n : ℚ) / (A007283 ((n : ℤ) - A056239 (n + 1)).toNat : ℚ)

end

end A248692.P1538016179780538935

namespace A248692

/-- `A007283(n)/A007283(n-A056239(n+1))` -/
def P1538016179780538935.Spec : Prop :=
  ∀ n, P1538016179780538935.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P17245080766187059801

`A007283(A056239(n+1)+n)/A007283(n)`
-/

namespace A248692.P17245080766187059801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007283 (A056239 (n + 1) + (n : ℤ)).toNat : ℚ) / (A007283 n : ℚ)

end

end A248692.P17245080766187059801

namespace A248692

/-- `A007283(A056239(n+1)+n)/A007283(n)` -/
def P17245080766187059801.Spec : Prop :=
  ∀ n, P17245080766187059801.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P14666088652978280654

`2^A346698((n+1)²)`
-/

namespace A248692.P14666088652978280654
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A346698 ((n + 1) ^ 2) : ℤ)

end

end A248692.P14666088652978280654

namespace A248692

/-- `2^A346698((n+1)²)` -/
def P14666088652978280654.Spec : Prop :=
  ∀ n, P14666088652978280654.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P17042714193344528726

`2^A249338(A249339(n+1)+1)`
-/

namespace A248692.P17042714193344528726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A249338 (A249339 (n + 1) + 1).toNat : ℤ)

end

end A248692.P17042714193344528726

namespace A248692

/-- `2^A249338(A249339(n+1)+1)` -/
def P17042714193344528726.Spec : Prop :=
  ∀ n, P17042714193344528726.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P15926145110004014198

`2^A346700((n+1)²)`
-/

namespace A248692.P15926145110004014198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A346700 ((n + 1) ^ 2) : ℤ)

end

end A248692.P15926145110004014198

namespace A248692

/-- `2^A346700((n+1)²)` -/
def P15926145110004014198.Spec : Prop :=
  ∀ n, P15926145110004014198.a n = (A248692 (n + 1) : ℚ)

end A248692

/-! ## A248692.P8398688178812714297

`2^A346697((n+1)²)`
-/

namespace A248692.P8398688178812714297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A346697 ((n + 1) ^ 2) : ℤ)

end

end A248692.P8398688178812714297

namespace A248692

/-- `2^A346697((n+1)²)` -/
def P8398688178812714297.Spec : Prop :=
  ∀ n, P8398688178812714297.a n = (A248692 (n + 1) : ℚ)

end A248692

/-!
# A248693: Numbers k such that the product of factorials of proper divisors of k does not divide k!.

The programs for A248693, there is no canonical definition to state claims against.
-/

/-! ## A248693.P3069116268172061175

`∪[A075422(1+n), A091192(n+1)]`
-/

namespace A248693.P3069116268172061175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075422 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091192 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A248693.P3069116268172061175

/-! ## A248693.P12066586026860104572

`lt[A056538(n+1), A300048(A211111(n))]`
-/

namespace A248693.P12066586026860104572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300048 (A211111 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A248693.P12066586026860104572

/-! ## A248693.P12870329637192330087

`lt[A087606(A232529(n+1)), A293814(n)]`
-/

namespace A248693.P12870329637192330087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087606 (A232529 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293814 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A248693.P12870329637192330087

/-! ## A248693.P8234779704547492290

`lt[1, A195310(A033630(n))]`
-/

namespace A248693.P8234779704547492290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195310 (A033630 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A248693.P8234779704547492290

/-! ## A248693.P9371452933305716645

`lt[A238404(n+1)+2, A033630(n)]`
-/

namespace A248693.P9371452933305716645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238404 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033630 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A248693.P9371452933305716645

/-!
# A248694: Odd numbers k such that the product of factorials of proper divisors of k does not divide k!

The programs for A248694, there is no canonical definition to state claims against.
-/

/-! ## A248694.P6769980928102939107

`A005231(lt[A138770(n+2), A325768(3*(n+1))])`
-/

namespace A248694.P6769980928102939107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138770 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325768 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005231 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A248694.P6769980928102939107

/-! ## A248694.P12159942686657102673

`record[A005231(A325181(n)+2)]`
-/

namespace A248694.P12159942686657102673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005231 (A325181 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248694.P12159942686657102673

/-! ## A248694.P15537257390361196948

`record[A005231(A279048(3*n+4)+2)]`
-/

namespace A248694.P15537257390361196948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005231 (A279048 (3 * n + 4) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248694.P15537257390361196948

/-! ## A248694.P11264884137096990496

`record[A005231(A254045(2*(n+2))+1)]`
-/

namespace A248694.P11264884137096990496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005231 (A254045 (2 * (n + 2)) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248694.P11264884137096990496

/-! ## A248694.P3741699547813694851

`A005231(A000005(3^n)+A040000(n))`
-/

namespace A248694.P3741699547813694851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005231 (A000005 (3 ^ n) + A040000 n).toNat

end

end A248694.P3741699547813694851

/-!
# A248697: Primes of the form k+(k+3)^2 where k is a nonnegative integer.

The programs for A248697, there is no canonical definition to state claims against.
-/

/-! ## A248697.P5275607829371890747

`record[A362086(3*n+4)]`
-/

namespace A248697.P5275607829371890747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362086 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A248697.P5275607829371890747

/-! ## A248697.P124310057229668485

`p?[(n+3)²+n]`
-/

namespace A248697.P124310057229668485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) ^ 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A248697.P124310057229668485

/-! ## A248697.P18017699922048010031

`or(1, p?[(n+2)*(n+5)-1])`
-/

namespace A248697.P18017699922048010031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) * (n + 5) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A248697.P18017699922048010031

/-! ## A248697.P1279468275474191504

`p?[(n+1)*(n+6)+3]-1-log2(1/2)`
-/

namespace A248697.P1279468275474191504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (n + 6) + 3

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 1 : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ)

end

end A248697.P1279468275474191504

/-! ## A248697.P4330455566509879374

`∩[A061242(n+1), A014209(n)]`
-/

namespace A248697.P4330455566509879374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014209 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248697.P4330455566509879374

/-! ## A248697.P3487353821340359973

`∩[A004116(n+1), A061242(n+1)]`
-/

namespace A248697.P3487353821340359973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248697.P3487353821340359973

/-! ## A248697.P10954901056883405875

`∩[A061242(n+1), A184112(n+1)]`
-/

namespace A248697.P10954901056883405875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248697.P10954901056883405875

/-! ## A248697.P10322815996784567820

`∩[A129805(n+1), A014209(n)]`
-/

namespace A248697.P10322815996784567820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014209 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248697.P10322815996784567820

/-! ## A248697.P1145793809866438314

`∩[A003627(n+1), A014209(n)]`
-/

namespace A248697.P1145793809866438314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014209 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248697.P1145793809866438314

/-! ## A248697.P16186572501775717838

`∩[A007528(n+1), A014209(n)]`
-/

namespace A248697.P16186572501775717838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007528 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014209 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A248697.P16186572501775717838

/-!
# A248698: Floor of sums of the non-integer fourth roots of n, as partitioned by the integer roots: floor(Sum_{j=n^4+1..(n+1)^4-1} j^(1/4)).

The programs for A248698, the canonical program `A248698.P17768782674993239299` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248698 has offset 0).

The definition of A248698 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A248698.P11149389569251601817

`ogf((23x+51x^2+21x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A248698.P11149389569251601817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 23, 51, 21, 1] [1, -5, 10, -10, 5, -1] n

end

end A248698.P11149389569251601817

namespace A248698

/-- `ogf((23x+51x^2+21x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P11149389569251601817.Spec : Prop :=
  ∀ n, P11149389569251601817.a n = A248698 n

/-- Found by the tactic `generating_function`. -/
theorem P11149389569251601817.correct : P11149389569251601817.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248698, Nat.add_sub_cancel, A248698.P11149389569251601817.a, A248698.P17768782674993239299.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A248698

/-! ## A248698.P17768782674993239299

`3*n+8*n²+8*n^3+4*n^4`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248698

/-- `3*n+8*n²+8*n^3+4*n^4` -/
def P17768782674993239299.Spec : Prop :=
  ∀ n, (P17768782674993239299.a n : ℤ) = A248698 n

theorem P17768782674993239299.correct : P17768782674993239299.Spec := by
  intro n
  simp only [A248698]

end A248698

/-! ## A248698.P11003470293217462757

`floor(∑{#}[(n+1)^4-1-(n^4+1), (#+n^4+1)^(1/4)])`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A248698.P11003470293217462757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - 1 - (n ^ 4 + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ k ∈ Finset.range (f1 n + 1).toNat, (k + (n ^ 4 + 1) : ℝ) ^ ((1 : ℚ) / 4 : ℝ)⌋

end

end A248698.P11003470293217462757

namespace A248698

/-- `floor(∑{#}[(n+1)^4-1-(n^4+1), (#+n^4+1)^(1/4)])` -/
def P11003470293217462757.Spec : Prop :=
  ∀ n, P11003470293217462757.a n = A248698 n

end A248698

/-! ## A248698.P1332267293372739528

`xor(1, ∑[4*n])²-(n+1)`
-/

namespace A248698.P1332267293372739528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) - (n + 1 : ℤ)

end

end A248698.P1332267293372739528

namespace A248698

/-- `xor(1, ∑[4*n])²-(n+1)` -/
def P1332267293372739528.Spec : Prop :=
  ∀ n, P1332267293372739528.a n = A248698 n

end A248698

/-! ## A248698.P6147016297451276653

`xor(1, ∑[4*n])²-n-1`
-/

namespace A248698.P6147016297451276653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) - (n : ℤ) - 1

end

end A248698.P6147016297451276653

namespace A248698

/-- `xor(1, ∑[4*n])²-n-1` -/
def P6147016297451276653.Spec : Prop :=
  ∀ n, P6147016297451276653.a n = A248698 n

end A248698

/-! ## A248698.P8877215848740221891

`∑[a(n-1)+4]²-(n+1)` with `a(0)=1, a(1)=4`
-/

namespace A248698.P8877215848740221891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A248698.P8877215848740221891

namespace A248698

/-- `∑[a(n-1)+4]²-(n+1)` -/
def P8877215848740221891.Spec : Prop :=
  ∀ n, P8877215848740221891.a n = A248698 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8877215848740221891.correct : P8877215848740221891.Spec := by
  sequence_tactic Tactics.keepers_merged [A248698] [A248698.P8877215848740221891.f1, A248698.P8877215848740221891.a, A248698.P17768782674993239299.a] []

end A248698

/-! ## A248698.P3721341780930043849

`(C(2*n+1, 2)+n+1)²-(n+1)`
-/

namespace A248698.P3721341780930043849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (2 * n + 1) 2 + n + 1) ^ 2 : ℤ) - (n + 1 : ℤ)

end

end A248698.P3721341780930043849

namespace A248698

/-- `(C(2*n+1, 2)+n+1)²-(n+1)` -/
def P3721341780930043849.Spec : Prop :=
  ∀ n, P3721341780930043849.a n = A248698 n

/-- Found by the tactic `unfold_references`. -/
theorem P3721341780930043849.correct : P3721341780930043849.Spec := by
  intro n
  simp only [A248698, Nat.add_sub_cancel, A248698.P3721341780930043849.a, A248698.P17768782674993239299.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A248698

/-! ## A248698.P15743090168418003860

`((2*n+1)²+3)*lcm(n, n+1)-n`
-/

namespace A248698.P15743090168418003860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n + 1) ^ 2 + 3) * Nat.lcm n (n + 1) : ℤ) - (n : ℤ)

end

end A248698.P15743090168418003860

namespace A248698

/-- `((2*n+1)²+3)*lcm(n, n+1)-n` -/
def P15743090168418003860.Spec : Prop :=
  ∀ n, P15743090168418003860.a n = A248698 n

end A248698

/-! ## A248698.P5930549169725609350

`∑[A007900(n)-1]`
-/

namespace A248698.P5930549169725609350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007900 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A248698.P5930549169725609350

namespace A248698

/-- `∑[A007900(n)-1]` -/
def P5930549169725609350.Spec : Prop :=
  ∀ n, P5930549169725609350.a n = A248698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5930549169725609350.correct : P5930549169725609350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248698] [A248698.P5930549169725609350.f1, A248698.P5930549169725609350.a, A248698.P17768782674993239299.a] [A007900, A007900.P7399224632115445586.a]

end A248698

/-! ## A248698.P17593318571533710137

`abs(n-A288486(n))`
-/

namespace A248698.P17593318571533710137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A288486 n|

end

end A248698.P17593318571533710137

namespace A248698

/-- `abs(n-A288486(n))` -/
def P17593318571533710137.Spec : Prop :=
  ∀ n, P17593318571533710137.a n = A248698 n

end A248698

/-! ## A248698.P4614590002260561885

`A352758(n+1)%A007204(n)`
-/

namespace A248698.P4614590002260561885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A352758 (n + 1)) (A007204 n)

end

end A248698.P4614590002260561885

namespace A248698

/-- `A352758(n+1)%A007204(n)` -/
def P4614590002260561885.Spec : Prop :=
  ∀ n, P4614590002260561885.a n = A248698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4614590002260561885.correct : P4614590002260561885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248698] [A248698.P4614590002260561885.a, A248698.P17768782674993239299.a] [A007204, A007204.P4435489401006619676.a, A352758, A352758.P5217664039599322537.a]

end A248698

/-! ## A248698.P400417117282511720

`A365206(n+1)%A374489(n)`
-/

namespace A248698.P400417117282511720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A365206 (n + 1)) (A374489 n)

end

end A248698.P400417117282511720

namespace A248698

/-- `A365206(n+1)%A374489(n)` -/
def P400417117282511720.Spec : Prop :=
  ∀ n, P400417117282511720.a n = A248698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P400417117282511720.correct : P400417117282511720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248698] [A248698.P400417117282511720.a, A248698.P17768782674993239299.a] [A365206, A365206.P12264015237008943708.a, A374489, A374489.P13292996333695838344.a]

end A248698

/-! ## A248698.P3495693988298174755

`n*(A033430(n+1)-(2*n+1)²)`
-/

namespace A248698.P3495693988298174755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A033430 (n + 1) - ((2 * n + 1) ^ 2 : ℤ))

end

end A248698.P3495693988298174755

namespace A248698

/-- `n*(A033430(n+1)-(2*n+1)²)` -/
def P3495693988298174755.Spec : Prop :=
  ∀ n, P3495693988298174755.a n = A248698 n

/-- Found by the tactic `unfold_references`. -/
theorem P3495693988298174755.correct : P3495693988298174755.Spec := by
  intro n
  simp only [A248698, Nat.add_sub_cancel, A248698.P3495693988298174755.a, A248698.P17768782674993239299.a, A033430, A033430.P5214425656551841819.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A248698

/-! ## A248698.P2166343441488875468

`n*(A064808(2*n+1)+n)`
-/

namespace A248698.P2166343441488875468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A064808 (2 * n + 1) + (n : ℤ))

end

end A248698.P2166343441488875468

namespace A248698

/-- `n*(A064808(2*n+1)+n)` -/
def P2166343441488875468.Spec : Prop :=
  ∀ n, P2166343441488875468.a n = A248698 n

end A248698

/-! ## A248698.P10411252179154215216

`n*(A002411(2*n+1)+3*n+2)`
-/

namespace A248698.P10411252179154215216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A002411 (2 * n + 1) + (3 * n + 2 : ℤ))

end

end A248698.P10411252179154215216

namespace A248698

/-- `n*(A002411(2*n+1)+3*n+2)` -/
def P10411252179154215216.Spec : Prop :=
  ∀ n, P10411252179154215216.a n = A248698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10411252179154215216.correct : P10411252179154215216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248698] [A248698.P10411252179154215216.a, A248698.P17768782674993239299.a] [A002411, A002411.P3000284336972342338.a]

end A248698

/-! ## A248698.P4770470267785140874

`n*(A006003(2*n+1)+A001105(n+1))`
-/

namespace A248698.P4770470267785140874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A006003 (2 * n + 1) + A001105 (n + 1))

end

end A248698.P4770470267785140874

namespace A248698

/-- `n*(A006003(2*n+1)+A001105(n+1))` -/
def P4770470267785140874.Spec : Prop :=
  ∀ n, P4770470267785140874.a n = A248698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4770470267785140874.correct : P4770470267785140874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A248698] [A248698.P4770470267785140874.a, A248698.P17768782674993239299.a] [A001105, A001105.P6098599260439307493.a, A006003, A006003.P11212673743670392388.a]

end A248698

/-!
# A248699: Expansion of (2 + x + 5*x^2 + 3*x^3 + 3*x^4 + x^5) / ((1 - x^3) * (1 - x^4)) in powers of x.

The programs for A248699, the canonical program `A248699.P11765436438143887929` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A248699 has offset 0).

The definition of A248699 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2+x+5x^2+3x^3+3x^4+x^5)/(1-x^3-x^4+x^7))` (program `A248699.P11765436438143887929`, by `A248699.P11765436438143887929.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A248699.P11765436438143887929

`ogf((2+x+5x^2+3x^3+3x^4+x^5)/(1-x^3-x^4+x^7))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A248699

/-- `ogf((2+x+5x^2+3x^3+3x^4+x^5)/(1-x^3-x^4+x^7))` -/
def P11765436438143887929.Spec : Prop :=
  ∀ n, P11765436438143887929.a n = A248699 n

theorem P11765436438143887929.correct : P11765436438143887929.Spec := by
  intro n
  simp only [A248699]

end A248699

/-! ## A248699.P5540594770728988350

`a(n-3)+a(n-4)-a(n-7)` with `a(0)=2, a(1)=1, a(2)=5, a(3)=5, a(4)=6, a(5)=7, a(6)=10`
-/

namespace A248699.P5540594770728988350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 5, 5, 6, 7, 10] fun n a =>
  a (n - 3) + a (n - 4) - a (n - 7)

end

end A248699.P5540594770728988350

namespace A248699

/-- `a(n-3)+a(n-4)-a(n-7)` -/
def P5540594770728988350.Spec : Prop :=
  ∀ n, P5540594770728988350.a n = A248699 n

/-- Found by the tactic `generating_function`. -/
theorem P5540594770728988350.correct : P5540594770728988350.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A248699, Nat.add_sub_cancel, A248699.P5540594770728988350.a, A248699.P11765436438143887929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A248699

/-! ## A248699.P2331919952654535095

`A008619(A008619(n))+A115360(n)+n`
-/

namespace A248699.P2331919952654535095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A008619 n).toNat + (A115360 n + (n : ℤ))

end

end A248699.P2331919952654535095

namespace A248699

/-- `A008619(A008619(n))+A115360(n)+n` -/
def P2331919952654535095.Spec : Prop :=
  ∀ n, P2331919952654535095.a n = A248699 n

end A248699

/-! ## A248699.P7208620168096955644

`A061800(n)+A004526(A168200(n+1)-A061800(n))`
-/

namespace A248699.P7208620168096955644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061800 n + A004526 (A168200 (n + 1) - A061800 n).toNat

end

end A248699.P7208620168096955644

namespace A248699

/-- `A061800(n)+A004526(A168200(n+1)-A061800(n))` -/
def P7208620168096955644.Spec : Prop :=
  ∀ n, P7208620168096955644.a n = A248699 n

end A248699

/-! ## A248699.P17629947848456824737

`A267453(n+1)-(n²+n)%3`
-/

namespace A248699.P17629947848456824737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267453 (n + 1) - (((n ^ 2 + n) % 3 : ℕ) : ℤ)

end

end A248699.P17629947848456824737

namespace A248699

/-- `A267453(n+1)-(n²+n)%3` -/
def P17629947848456824737.Spec : Prop :=
  ∀ n, P17629947848456824737.a n = A248699 n

end A248699

/-! ## A248699.P15195883613342183581

`A032769(n+2)+Δ[A008615(n+1)]`
-/

namespace A248699.P15195883613342183581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032769 (n + 2) + (f1 (n + 1) - f1 n)

end

end A248699.P15195883613342183581

namespace A248699

/-- `A032769(n+2)+Δ[A008615(n+1)]` -/
def P15195883613342183581.Spec : Prop :=
  ∀ n, P15195883613342183581.a n = A248699 n

end A248699

/-! ## A248699.P3189741909127406154

`Δ[A130519(n+1)+A008615(n+1)]+n+1`
-/

namespace A248699.P3189741909127406154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130519 (n + 1) + A008615 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n + 1 : ℤ)

end

end A248699.P3189741909127406154

namespace A248699

/-- `Δ[A130519(n+1)+A008615(n+1)]+n+1` -/
def P3189741909127406154.Spec : Prop :=
  ∀ n, P3189741909127406154.a n = A248699 n

end A248699

/-! ## A248699.P12591574609258961147

`A115360(n)+A002265(n+2)+n+1`
-/

namespace A248699.P12591574609258961147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115360 n + (A002265 (n + 2) + (n + 1 : ℤ))

end

end A248699.P12591574609258961147

namespace A248699

/-- `A115360(n)+A002265(n+2)+n+1` -/
def P12591574609258961147.Spec : Prop :=
  ∀ n, P12591574609258961147.a n = A248699 n

end A248699

/-! ## A248699.P14674662261580064786

`A004525(2*n+1)+A008679(2*n)+A008679(n+1)`
-/

namespace A248699.P14674662261580064786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (2 * n + 1) + (A008679 (2 * n) + A008679 (n + 1))

end

end A248699.P14674662261580064786

namespace A248699

/-- `A004525(2*n+1)+A008679(2*n)+A008679(n+1)` -/
def P14674662261580064786.Spec : Prop :=
  ∀ n, P14674662261580064786.a n = A248699 n

end A248699

/-! ## A248699.P6862154125918738937

`A004526(A168200(n+1)+A061800(n))`
-/

namespace A248699.P6862154125918738937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A168200 (n + 1) + A061800 n).toNat

end

end A248699.P6862154125918738937

namespace A248699

/-- `A004526(A168200(n+1)+A061800(n))` -/
def P6862154125918738937.Spec : Prop :=
  ∀ n, P6862154125918738937.a n = A248699 n

end A248699

/-! ## A248699.P3633562967670793701

`A004526(A166598(n+1))-Δ[A002264(n+1)]`
-/

namespace A248699.P3633562967670793701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A166598 (n + 1)).toNat - (f1 (n + 1) - f1 n)

end

end A248699.P3633562967670793701

namespace A248699

/-- `A004526(A166598(n+1))-Δ[A002264(n+1)]` -/
def P3633562967670793701.Spec : Prop :=
  ∀ n, P3633562967670793701.a n = A248699 n

end A248699

/-! ## A248699.P16307712251426681955

`A103221(∑[A040033(n)-1])+A103221(n)`
-/

namespace A248699.P16307712251426681955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040033 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A103221 n

end

end A248699.P16307712251426681955

namespace A248699

/-- `A103221(∑[A040033(n)-1])+A103221(n)` -/
def P16307712251426681955.Spec : Prop :=
  ∀ n, P16307712251426681955.a n = A248699 n

end A248699

