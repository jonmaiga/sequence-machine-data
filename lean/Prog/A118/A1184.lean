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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C052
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A118400: Triangle T, read by rows, where all columns of T are different and yet all columns of the matrix square T^2 (A118401) are equal; a signed version of triangle A087698.

The programs for A118400, there is no canonical definition to state claims against.
-/

/-! ## A118400.P17994017302151727071

`-(T(n-1,k)+T(n-1,k-1))` with `a(0)=1, a(1)=1, a(2)=-1, a(3)=1`
-/

namespace A118400.P17994017302151727071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, -1, 1] fun n a =>
  -(SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A118400.P17994017302151727071

/-! ## A118400.P7541974850369810633

`1-(T(n-1,k-1)-xor(T(n-1,k), -1))` with `a(0)=1, a(1)=1, a(2)=-1, a(3)=1`
-/

namespace A118400.P7541974850369810633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, -1, 1] fun n a =>
  1 - (SequenceMachineLib.triUpLeft a n - Int.xor (SequenceMachineLib.triUp a n) (-1))

end

end A118400.P7541974850369810633

/-! ## A118400.P11613485264513344315

`Δ[A010751(n)]*A159853(n)`
-/

namespace A118400.P11613485264513344315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010751 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A159853 n

end

end A118400.P11613485264513344315

/-! ## A118400.P6521269657621356294

`A033999(comp[∑[n]]+n)*A159853(n)`
-/

namespace A118400.P6521269657621356294
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) * A159853 n

end

end A118400.P6521269657621356294

/-! ## A118400.P6967305741981681032

`(-1)^A003057(n+2)*A159853(n)`
-/

namespace A118400.P6967305741981681032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A003057 (n + 2) : ℤ) * (A159853 n : ℚ)

end

end A118400.P6967305741981681032

/-! ## A118400.P7772990200620917361

`A014451(A003056(n))*A159853(n)`
-/

namespace A118400.P7772990200620917361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014451 (A003056 n).toNat * A159853 n

end

end A118400.P7772990200620917361

/-! ## A118400.P10813548033986757148

`A014451(A003987(n))*A159853(n)`
-/

namespace A118400.P10813548033986757148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014451 (A003987 n).toNat * A159853 n

end

end A118400.P10813548033986757148

/-! ## A118400.P17431949229306825047

`A008836(A137688(n))*A159853(n)`
-/

namespace A118400.P17431949229306825047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A137688 n).toNat * A159853 n

end

end A118400.P17431949229306825047

/-!
# A118401: Triangle, read by rows, equal to the matrix square of triangle A118400; also equals the matrix inverse of triangle A118407.

The programs for A118401, there is no canonical definition to state claims against.
-/

/-! ## A118401.P6688110938890555695

`-A196199(A106447(A130321(n)))`
-/

namespace A118401.P6688110938890555695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A196199 (A106447 (A130321 n).toNat).toNat

end

end A118401.P6688110938890555695

/-! ## A118401.P13088426479751490394

`A226304(2*A103217(n))`
-/

namespace A118401.P13088426479751490394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226304 (2 * A103217 n).toNat

end

end A118401.P13088426479751490394

/-! ## A118401.P8192867717330928641

`A005590(A000217((row(n)+1-col(n))!))`
-/

namespace A118401.P8192867717330928641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005590 (A000217 (Nat.factorial ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat)).toNat

end

end A118401.P8192867717330928641

/-! ## A118401.P923507718009622298

`A256232(A111308(A099375(n)))`
-/

namespace A118401.P923507718009622298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256232 (A111308 (A099375 n).toNat).toNat

end

end A118401.P923507718009622298

/-!
# A118402: Row sums of triangle A118401.

The programs for A118402, the canonical program `A118402.P6502560387271175835` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118402 has offset 0).

The definition of A118402 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118402.P6502560387271175835

`ogf((1+2x+3x^2+2x^3+2x^4)/(1+x-x^2-x^3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118402

/-- `ogf((1+2x+3x^2+2x^3+2x^4)/(1+x-x^2-x^3))` -/
def P6502560387271175835.Spec : Prop :=
  ∀ n, P6502560387271175835.a n = A118402 n

theorem P6502560387271175835.correct : P6502560387271175835.Spec := by
  intro n
  simp only [A118402]

end A118402

/-! ## A118402.P13483459339420525971

`2-xor(1-n, (2-n)%2)`
-/

namespace A118402.P13483459339420525971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.xor (1 - (n : ℤ)) (Int.tmod (2 - (n : ℤ)) 2)

end

end A118402.P13483459339420525971

namespace A118402

/-- `2-xor(1-n, (2-n)%2)` -/
def P13483459339420525971.Spec : Prop :=
  ∀ n, P13483459339420525971.a n = A118402 n

end A118402

/-! ## A118402.P15677013404632580862

`Δ[lcm(2, 2-n)]%(n+1)+1`
-/

namespace A118402.P15677013404632580862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (2 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (n + 1 : ℤ) + 1

end

end A118402.P15677013404632580862

namespace A118402

/-- `Δ[lcm(2, 2-n)]%(n+1)+1` -/
def P15677013404632580862.Spec : Prop :=
  ∀ n, P15677013404632580862.a n = A118402 n

end A118402

/-! ## A118402.P14196093374277802920

`xor(4-n, xor(n, a(n-1)))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A118402.P14196093374277802920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  Int.xor (4 - (n : ℤ)) (Int.xor (n : ℤ) (a (n - 1)))

end

end A118402.P14196093374277802920

namespace A118402

/-- `xor(4-n, xor(n, a(n-1)))` -/
def P14196093374277802920.Spec : Prop :=
  ∀ n, P14196093374277802920.a n = A118402 n

end A118402

/-! ## A118402.P9192432855429555482

`n+1-lcm(2*n-3, n%2)`
-/

namespace A118402.P9192432855429555482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Int.lcm ((2 * n : ℤ) - 3) ((n % 2 : ℕ) : ℤ) : ℤ)

end

end A118402.P9192432855429555482

namespace A118402

/-- `n+1-lcm(2*n-3, n%2)` -/
def P9192432855429555482.Spec : Prop :=
  ∀ n, P9192432855429555482.a n = A118402 n

end A118402

/-! ## A118402.P16715006694981610155

`n+1-lcm(n-3+n, and(1, n))`
-/

namespace A118402.P16715006694981610155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Int.lcm ((n : ℤ) - 3 + (n : ℤ)) (Nat.land 1 n : ℤ) : ℤ)

end

end A118402.P16715006694981610155

namespace A118402

/-- `n+1-lcm(n-3+n, and(1, n))` -/
def P16715006694981610155.Spec : Prop :=
  ∀ n, P16715006694981610155.a n = A118402 n

end A118402

/-! ## A118402.P372667732173369063

`5-(a(n-1)-(-1)^n)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A118402.P372667732173369063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  5 - (a (n - 1) - (-1) ^ n)

end

end A118402.P372667732173369063

namespace A118402

/-- `5-(a(n-1)-(-1)^n)` -/
def P372667732173369063.Spec : Prop :=
  ∀ n, P372667732173369063.a n = A118402 n

/-- Found by the tactic `generating_function`. -/
theorem P372667732173369063.correct : P372667732173369063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118402, Nat.add_sub_cancel, A118402.P372667732173369063.a, A118402.P6502560387271175835.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118402

/-! ## A118402.P2067821039472016214

`a(gcd(2, n))+3-a(n-1)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A118402.P2067821039472016214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  a (Nat.gcd 2 n) + (3 - a (n - 1))

end

end A118402.P2067821039472016214

namespace A118402

/-- `a(gcd(2, n))+3-a(n-1)` -/
def P2067821039472016214.Spec : Prop :=
  ∀ n, P2067821039472016214.a n = A118402 n

end A118402

/-! ## A118402.P5386997198827404016

`a(n-3)+a(n-2)-a(n-1)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=1, a(4)=5`
-/

namespace A118402.P5386997198827404016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 1, 5] fun n a =>
  a (n - 3) + a (n - 2) - a (n - 1)

end

end A118402.P5386997198827404016

namespace A118402

/-- `a(n-3)+a(n-2)-a(n-1)` -/
def P5386997198827404016.Spec : Prop :=
  ∀ n, P5386997198827404016.a n = A118402 n

/-- Found by the tactic `generating_function`. -/
theorem P5386997198827404016.correct : P5386997198827404016.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118402, Nat.add_sub_cancel, A118402.P5386997198827404016.a, A118402.P6502560387271175835.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118402

/-! ## A118402.P14889877074424762249

`A267352(xor(1, n))-A004442(n)`
-/

namespace A118402.P14889877074424762249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267352 (Nat.xor 1 n) - A004442 n

end

end A118402.P14889877074424762249

namespace A118402

/-- `A267352(xor(1, n))-A004442(n)` -/
def P14889877074424762249.Spec : Prop :=
  ∀ n, P14889877074424762249.a n = A118402 n

end A118402

/-! ## A118402.P17559442909467206385

`A267352(A004442(n))-A004442(n)`
-/

namespace A118402.P17559442909467206385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267352 (A004442 n).toNat - A004442 n

end

end A118402.P17559442909467206385

namespace A118402

/-- `A267352(A004442(n))-A004442(n)` -/
def P17559442909467206385.Spec : Prop :=
  ∀ n, P17559442909467206385.a n = A118402 n

end A118402

/-! ## A118402.P6105685516577793768

`∑[A118401(∑[n])]`
-/

namespace A118402.P6105685516577793768
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118401 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118402.P6105685516577793768

namespace A118402

/-- `∑[A118401(∑[n])]` -/
def P6105685516577793768.Spec : Prop :=
  ∀ n, P6105685516577793768.a n = A118402 n

end A118402

/-!
# A118403: Unsigned row sums of triangle A118401; a(n) = A118402(n^2-n+2), where A118402 is the row sums of triangle A118400.

The programs for A118403, the canonical program `A118403.P18439019156631755414` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118403 has offset 0).

The definition of A118403 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118403.P18439019156631755414

`ogf((1-2x+3x^2-2x^3+2x^4)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118403

/-- `ogf((1-2x+3x^2-2x^3+2x^4)/(1-3x+3x^2-x^3))` -/
def P18439019156631755414.Spec : Prop :=
  ∀ n, P18439019156631755414.a n = A118403 n

theorem P18439019156631755414.correct : P18439019156631755414.Spec := by
  intro n
  simp only [A118403]

end A118403

/-! ## A118403.P5566679814895796632

`∑[2*(n-a(2%n))]` with `a(0)=1`
-/

namespace A118403.P5566679814895796632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * ((n : ℤ) - f1 (2 % n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118403.P5566679814895796632

namespace A118403

/-- `∑[2*(n-a(2%n))]` -/
def P5566679814895796632.Spec : Prop :=
  ∀ n, P5566679814895796632.a n = A118403 n

end A118403

/-! ## A118403.P7792061758838608082

`∑[2+a(n-1)]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A118403.P7792061758838608082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 2] fun n f1 =>
  2 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118403.P7792061758838608082

namespace A118403

/-- `∑[2+a(n-1)]` -/
def P7792061758838608082.Spec : Prop :=
  ∀ n, (P7792061758838608082.a n : ℤ) = A118403 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7792061758838608082.correct : P7792061758838608082.Spec := by
  sequence_tactic Tactics.keepers_merged [A118403] [A118403.P7792061758838608082.f1, A118403.P7792061758838608082.a, A118403.P18439019156631755414.a] []

end A118403

/-! ## A118403.P12640210888531258017

`(1-n)²+2-abs(2-n)`
-/

namespace A118403.P12640210888531258017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 + (2 - |2 - (n : ℤ)|)

end

end A118403.P12640210888531258017

namespace A118403

/-- `(1-n)²+2-abs(2-n)` -/
def P12640210888531258017.Spec : Prop :=
  ∀ n, P12640210888531258017.a n = A118403 n

end A118403

/-! ## A118403.P7101720439712375666

`a(n-1)+2*(n-2)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A118403.P7101720439712375666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  a (n - 1) + 2 * ((n : ℤ) - 2)

end

end A118403.P7101720439712375666

namespace A118403

/-- `a(n-1)+2*(n-2)` -/
def P7101720439712375666.Spec : Prop :=
  ∀ n, P7101720439712375666.a n = A118403 n

/-- Found by the tactic `generating_function`. -/
theorem P7101720439712375666.correct : P7101720439712375666.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118403, Nat.add_sub_cancel, A118403.P7101720439712375666.a, A118403.P18439019156631755414.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118403

/-! ## A118403.P3921729210962718493

`a(n-1)+n+n-4` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A118403.P3921729210962718493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  a (n - 1) + (n : ℤ) + (n : ℤ) - 4

end

end A118403.P3921729210962718493

namespace A118403

/-- `a(n-1)+n+n-4` -/
def P3921729210962718493.Spec : Prop :=
  ∀ n, P3921729210962718493.a n = A118403 n

/-- Found by the tactic `generating_function`. -/
theorem P3921729210962718493.correct : P3921729210962718493.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118403, Nat.add_sub_cancel, A118403.P3921729210962718493.a, A118403.P18439019156631755414.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118403

/-! ## A118403.P9008857453023394959

`gcd((2-n)²+n+1, C(2, n²))`
-/

namespace A118403.P9008857453023394959
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((2 - (n : ℤ)) ^ 2 + (n + 1 : ℤ)) (Nat.choose 2 (n ^ 2) : ℤ)

end

end A118403.P9008857453023394959

namespace A118403

/-- `gcd((2-n)²+n+1, C(2, n²))` -/
def P9008857453023394959.Spec : Prop :=
  ∀ n, (P9008857453023394959.a n : ℤ) = A118403 n

end A118403

/-! ## A118403.P6189645312476014457

`floor(a(n-1)-2*(2-n))` with `a(0)=1, a(1)=1, a(2)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A118403.P6189645312476014457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  a (n - 1) - 2 * (2 - (n : ℤ))

end

end A118403.P6189645312476014457

namespace A118403

/-- `floor(a(n-1)-2*(2-n))` -/
def P6189645312476014457.Spec : Prop :=
  ∀ n, P6189645312476014457.a n = A118403 n

/-- Found by the tactic `generating_function`. -/
theorem P6189645312476014457.correct : P6189645312476014457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118403, Nat.add_sub_cancel, A118403.P6189645312476014457.a, A118403.P18439019156631755414.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118403

/-! ## A118403.P5959154795070370122

`∑[(n-2)*gcd(2, a(n-1))]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A118403.P5959154795070370122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  ((n : ℤ) - 2) * (Int.gcd 2 (f1 (n - 1)) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118403.P5959154795070370122

namespace A118403

/-- `∑[(n-2)*gcd(2, a(n-1))]` -/
def P5959154795070370122.Spec : Prop :=
  ∀ n, P5959154795070370122.a n = A118403 n

end A118403

/-! ## A118403.P11864920379157788491

`C((2-n)²+n+1, floor(2*n/(n+2)))`
-/

namespace A118403.P11864920379157788491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((2 - (n : ℤ)) ^ 2 + (n + 1 : ℤ)).toNat ⌊(2 * n : ℚ) / (n + 2 : ℚ)⌋.toNat

end

end A118403.P11864920379157788491

namespace A118403

/-- `C((2-n)²+n+1, floor(2*n/(n+2)))` -/
def P11864920379157788491.Spec : Prop :=
  ∀ n, (P11864920379157788491.a n : ℤ) = A118403 n

end A118403

/-! ## A118403.P13761565579559693559

`2*(n-(2-a(n-1))%a(n-1))-a(n-1)` with `a(0)=1`
-/

namespace A118403.P13761565579559693559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℤ) - Int.tmod (2 - a (n - 1)) (a (n - 1))) - a (n - 1)

end

end A118403.P13761565579559693559

namespace A118403

/-- `2*(n-(2-a(n-1))%a(n-1))-a(n-1)` -/
def P13761565579559693559.Spec : Prop :=
  ∀ n, P13761565579559693559.a n = A118403 n

end A118403

/-! ## A118403.P15145040433329362892

`or(1, A289207(n)²+n)`
-/

namespace A118403.P15145040433329362892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A289207 n ^ 2 + (n : ℤ))

end

end A118403.P15145040433329362892

namespace A118403

/-- `or(1, A289207(n)²+n)` -/
def P15145040433329362892.Spec : Prop :=
  ∀ n, P15145040433329362892.a n = A118403 n

end A118403

/-! ## A118403.P1137395156583911679

`A300576(n)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A118403.P1137395156583911679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A300576 n + a (n - 1)

end

end A118403.P1137395156583911679

namespace A118403

/-- `A300576(n)+a(n-1)` -/
def P1137395156583911679.Spec : Prop :=
  ∀ n, P1137395156583911679.a n = A118403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1137395156583911679.correct : P1137395156583911679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118403] [A118403.P1137395156583911679.a, A118403.P18439019156631755414.a] [A300576, A300576.P13848964670764309559.a]

end A118403

/-! ## A118403.P3252944219703993390

`A027688(n-ceil(atan(n)))%(4*C(n, 2)+2)`
-/

namespace A118403.P3252944219703993390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027688 ((n : ℤ) - ⌈Real.arctan (n : ℝ)⌉).toNat) (4 * Nat.choose n 2 + 2 : ℤ)

end

end A118403.P3252944219703993390

namespace A118403

/-- `A027688(n-ceil(atan(n)))%(4*C(n, 2)+2)` -/
def P3252944219703993390.Spec : Prop :=
  ∀ n, P3252944219703993390.a n = A118403 n

end A118403

/-! ## A118403.P16223000984074658939

`∑[2*n-A000005(2*n-a(n-2))]` with `a(0)=1, a(1)=0`
-/

namespace A118403.P16223000984074658939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  (2 * n : ℤ) - A000005 ((2 * n : ℤ) - f1 (n - 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118403.P16223000984074658939

namespace A118403

/-- `∑[2*n-A000005(2*n-a(n-2))]` -/
def P16223000984074658939.Spec : Prop :=
  ∀ n, P16223000984074658939.a n = A118403 n

end A118403

/-! ## A118403.P7570090169379967805

`A028309(A092535(n))`
-/

namespace A118403.P7570090169379967805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028309 (A092535 n).toNat

end

end A118403.P7570090169379967805

namespace A118403

/-- `A028309(A092535(n))` -/
def P7570090169379967805.Spec : Prop :=
  ∀ n, P7570090169379967805.a n = A118403 n

end A118403

/-! ## A118403.P18409682131696751006

`A000265(∑[A004275(abs(1-n))]+1)`
-/

namespace A118403.P18409682131696751006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A118403.P18409682131696751006

namespace A118403

/-- `A000265(∑[A004275(abs(1-n))]+1)` -/
def P18409682131696751006.Spec : Prop :=
  ∀ n, P18409682131696751006.a n = A118403 n

end A118403

/-! ## A118403.P6853772029221127973

`A334869(A334869((1-n)²+n))`
-/

namespace A118403.P6853772029221127973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334869 (A334869 ((1 - (n : ℤ)) ^ 2 + (n : ℤ)).toNat).toNat

end

end A118403.P6853772029221127973

namespace A118403

/-- `A334869(A334869((1-n)²+n))` -/
def P6853772029221127973.Spec : Prop :=
  ∀ n, P6853772029221127973.a n = A118403 n

end A118403

/-!
# A118404: Triangle T, read by rows, where all columns of T are different and yet all columns of the matrix square T^2 (A118407) are equal; also equals the matrix inverse of triangle A118400.

The programs for A118404, there is no canonical definition to state claims against.
-/

/-! ## A118404.P4329681643586569475

`A002324(A032437(2*n+5))-A047999(n)`
-/

namespace A118404.P4329681643586569475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002324 (A032437 (2 * n + 5)).toNat - A047999 n

end

end A118404.P4329681643586569475

/-!
# A118405: Row sums of triangle A118404.

The programs for A118405, the canonical program `A118405.P5174668038940306800` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118405 has offset 0).

The definition of A118405 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118405.P5174668038940306800

`ogf((1+2x+x^2)/(1+2x+x^2+2x^3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118405

/-- `ogf((1+2x+x^2)/(1+2x+x^2+2x^3))` -/
def P5174668038940306800.Spec : Prop :=
  ∀ n, P5174668038940306800.a n = A118405 n

theorem P5174668038940306800.correct : P5174668038940306800.Spec := by
  intro n
  simp only [A118405]

end A118405

/-! ## A118405.P12771081569521245672

`(-2)^(n-2)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A118405.P12771081569521245672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  (-2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - a (n - 2)

end

end A118405.P12771081569521245672

namespace A118405

/-- `(-2)^(n-2)-a(n-2)` -/
def P12771081569521245672.Spec : Prop :=
  ∀ n, P12771081569521245672.a n = (A118405 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12771081569521245672.correct : P12771081569521245672.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118405, Nat.add_sub_cancel, A118405.P12771081569521245672.a, A118405.P5174668038940306800.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A118405

/-! ## A118405.P16701848106596771454

`2*(1-or(and(3, n-1), a(n-1)))` with `a(0)=1`
-/

namespace A118405.P16701848106596771454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (1 - Int.lor (Int.land 3 ((n : ℤ) - 1)) (a (n - 1)))

end

end A118405.P16701848106596771454

namespace A118405

/-- `2*(1-or(and(3, n-1), a(n-1)))` -/
def P16701848106596771454.Spec : Prop :=
  ∀ n, P16701848106596771454.a n = A118405 n

end A118405

/-! ## A118405.P5529764350977420370

`A084099(n)-2*a(n-1)` with `a(0)=1`
-/

namespace A118405.P5529764350977420370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A084099 n - 2 * a (n - 1)

end

end A118405.P5529764350977420370

namespace A118405

/-- `A084099(n)-2*a(n-1)` -/
def P5529764350977420370.Spec : Prop :=
  ∀ n, P5529764350977420370.a n = A118405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5529764350977420370.correct : P5529764350977420370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118405] [A118405.P5529764350977420370.a, A118405.P5174668038940306800.a] [A084099, A084099.P11286755585527120616.a]

end A118405

/-! ## A118405.P695025624013070664

`Δ[A087960(2*n+1)*A139800(n)]`
-/

namespace A118405.P695025624013070664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 (2 * n + 1) * A139800 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118405.P695025624013070664

namespace A118405

/-- `Δ[A087960(2*n+1)*A139800(n)]` -/
def P695025624013070664.Spec : Prop :=
  ∀ n, P695025624013070664.a n = A118405 n

end A118405

/-! ## A118405.P14884792820260621744

`Δ[(A001045(n)-A007909(n))*A033999(n)]`
-/

namespace A118405.P14884792820260621744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001045 n - A007909 n) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118405.P14884792820260621744

namespace A118405

/-- `Δ[(A001045(n)-A007909(n))*A033999(n)]` -/
def P14884792820260621744.Spec : Prop :=
  ∀ n, P14884792820260621744.a n = A118405 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14884792820260621744.correct : P14884792820260621744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118405] [A118405.P14884792820260621744.f1, A118405.P14884792820260621744.a, A118405.P5174668038940306800.a] [A001045, A001045.P7867134490160464591.a, A007909, A007909.P9585563749969821699.a, A033999, A033999.P17703899380244199787.a]

end A118405

/-! ## A118405.P13357151381882248285

`∑{#}[n, (-1)^(n-#)*C(n, #)*A077950(#)]`
-/

namespace A118405.P13357151381882248285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A077950 k : ℚ)

end

end A118405.P13357151381882248285

namespace A118405

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A077950(#)]` -/
def P13357151381882248285.Spec : Prop :=
  ∀ n, P13357151381882248285.a n = (A118405 n : ℚ)

end A118405

/-!
# A118406: Unsigned row sums of triangle A118404.

The programs for A118406, the canonical program `A118406.P6982282716656846108` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118406 has offset 0).

The definition of A118406 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118406.P6982282716656846108

`ogf((1-2x^2-5x^4)/(1-2x-x^4+2x^5))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118406

/-- `ogf((1-2x^2-5x^4)/(1-2x-x^4+2x^5))` -/
def P6982282716656846108.Spec : Prop :=
  ∀ n, P6982282716656846108.a n = A118406 n

theorem P6982282716656846108.correct : P6982282716656846108.Spec := by
  intro n
  simp only [A118406]

end A118406

/-! ## A118406.P2769099348806743288

`2*(a(n-1)-log2(gcd(4, n)))` with `a(0)=1`
-/

namespace A118406.P2769099348806743288
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - Real.logb 2 (Nat.gcd 4 n : ℝ))

end

end A118406.P2769099348806743288

namespace A118406

/-- `2*(a(n-1)-log2(gcd(4, n)))` -/
def P2769099348806743288.Spec : Prop :=
  ∀ n, P2769099348806743288.a n = (A118406 n : ℝ)

end A118406

/-! ## A118406.P14829043614593646063

`2*(a(n-1)-val(or(4, n), 2))` with `a(0)=1`
-/

namespace A118406.P14829043614593646063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - (SequenceMachineLib.valuation (Nat.lor 4 n) 2 : ℤ))

end

end A118406.P14829043614593646063

namespace A118406

/-- `2*(a(n-1)-val(or(4, n), 2))` -/
def P14829043614593646063.Spec : Prop :=
  ∀ n, P14829043614593646063.a n = A118406 n

end A118406

/-! ## A118406.P3144411035219138265

`2*(a(n-1)-∑[gcd(2, ∑[n])]%3)` with `a(0)=1`
-/

namespace A118406.P3144411035219138265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - (((∑ j ∈ Finset.range (n + 1), f1 j) % 3 : ℕ) : ℤ))

end

end A118406.P3144411035219138265

namespace A118406

/-- `2*(a(n-1)-∑[gcd(2, ∑[n])]%3)` -/
def P3144411035219138265.Spec : Prop :=
  ∀ n, P3144411035219138265.a n = A118406 n

end A118406

/-! ## A118406.P7019104714633605642

`2*(a(n-2)-2)+a(n-1)+and(2, n)` with `a(0)=1, a(1)=2`
-/

namespace A118406.P7019104714633605642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (a (n - 2) - 2) + (a (n - 1) + (Nat.land 2 n : ℤ))

end

end A118406.P7019104714633605642

namespace A118406

/-- `2*(a(n-2)-2)+a(n-1)+and(2, n)` -/
def P7019104714633605642.Spec : Prop :=
  ∀ n, P7019104714633605642.a n = A118406 n

end A118406

/-! ## A118406.P13154769307237030384

`2*(a(n-1)+(a(n-2)-a(n-1))%3)` with `a(0)=1, a(1)=2`
-/

namespace A118406.P13154769307237030384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (a (n - 1) + Int.tmod (a (n - 2) - a (n - 1)) 3)

end

end A118406.P13154769307237030384

namespace A118406

/-- `2*(a(n-1)+(a(n-2)-a(n-1))%3)` -/
def P13154769307237030384.Spec : Prop :=
  ∀ n, P13154769307237030384.a n = A118406 n

end A118406

/-! ## A118406.P4006598227737792748

`A390562(n)-A187331(n)`
-/

namespace A118406.P4006598227737792748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390562 n - A187331 n

end

end A118406.P4006598227737792748

namespace A118406

/-- `A390562(n)-A187331(n)` -/
def P4006598227737792748.Spec : Prop :=
  ∀ n, P4006598227737792748.a n = A118406 n

end A118406

/-! ## A118406.P6682086065412771273

`A256494(n+1)+A177704(n)`
-/

namespace A118406.P6682086065412771273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256494 (n + 1) + A177704 n

end

end A118406.P6682086065412771273

namespace A118406

/-- `A256494(n+1)+A177704(n)` -/
def P6682086065412771273.Spec : Prop :=
  ∀ n, P6682086065412771273.a n = A118406 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6682086065412771273.correct : P6682086065412771273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118406] [A118406.P6682086065412771273.a, A118406.P6982282716656846108.a] [A177704, A177704.P8770811667183017524.a, A256494, A256494.P2666755602686015882.a]

end A118406

/-! ## A118406.P13272247821320360858

`A049332(n)-A007910(n)`
-/

namespace A118406.P13272247821320360858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049332 n - A007910 n

end

end A118406.P13272247821320360858

namespace A118406

/-- `A049332(n)-A007910(n)` -/
def P13272247821320360858.Spec : Prop :=
  ∀ n, P13272247821320360858.a n = A118406 n

end A118406

/-! ## A118406.P2804955928989079983

`floor(A177704(n)+A062709(n)/5)`
-/

namespace A118406.P2804955928989079983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A177704 n : ℚ) + (A062709 n : ℚ) / 5⌋

end

end A118406.P2804955928989079983

namespace A118406

/-- `floor(A177704(n)+A062709(n)/5)` -/
def P2804955928989079983.Spec : Prop :=
  ∀ n, P2804955928989079983.a n = A118406 n

end A118406

/-! ## A118406.P15933866416146959299

`2*(a(n-1)-A000032(2*n)%3)` with `a(0)=1`
-/

namespace A118406.P15933866416146959299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - Int.tmod (A000032 (2 * n)) 3)

end

end A118406.P15933866416146959299

namespace A118406

/-- `2*(a(n-1)-A000032(2*n)%3)` -/
def P15933866416146959299.Spec : Prop :=
  ∀ n, P15933866416146959299.a n = A118406 n

end A118406

/-! ## A118406.P4885837165672588356

`A000079(n)-2*A140659(n)`
-/

namespace A118406.P4885837165672588356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - 2 * A140659 n

end

end A118406.P4885837165672588356

namespace A118406

/-- `A000079(n)-2*A140659(n)` -/
def P4885837165672588356.Spec : Prop :=
  ∀ n, P4885837165672588356.a n = A118406 n

end A118406

/-! ## A118406.P11177005391589385590

`A011782(n+1)-2*A140659(n)`
-/

namespace A118406.P11177005391589385590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) - 2 * A140659 n

end

end A118406.P11177005391589385590

namespace A118406

/-- `A011782(n+1)-2*A140659(n)` -/
def P11177005391589385590.Spec : Prop :=
  ∀ n, P11177005391589385590.a n = A118406 n

end A118406

/-!
# A118407: Triangle, read by rows, equal to the matrix square of triangle A118404; also equals the matrix inverse of triangle A118401.

The programs for A118407, there is no canonical definition to state claims against.
-/

/-! ## A118407.P825289610225819557

`A262780(A062344(A099375(n)²))`
-/

namespace A118407.P825289610225819557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262780 (A062344 (A099375 n ^ 2).toNat).toNat

end

end A118407.P825289610225819557

/-! ## A118407.P4288899272195744806

`A020639(A048854(n))*A128834(A099375(n))`
-/

namespace A118407.P4288899272195744806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A048854 n).toNat * A128834 (A099375 n).toNat

end

end A118407.P4288899272195744806

/-! ## A118407.P15270606746679120179

`A109265(A025646(n+1)*A137688(n)*A137688(n))`
-/

namespace A118407.P15270606746679120179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109265 (A025646 (n + 1) * A137688 n * A137688 n).toNat

end

end A118407.P15270606746679120179

/-! ## A118407.P8410108134130434782

`A321925(A158753(n+2))`
-/

namespace A118407.P8410108134130434782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321925 (A158753 (n + 2)).toNat

end

end A118407.P8410108134130434782

/-! ## A118407.P6841177729688766740

`A208955(round(3/acot(2*n)²)*A025581(n))`
-/

namespace A118407.P6841177729688766740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208955 (SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (2 * n : ℝ) ^ 2) * A025581 n).toNat

end

end A118407.P6841177729688766740

/-!
# A118408: Row sums of triangle A118407.

The programs for A118408, the canonical program `A118408.P13013249655991065928` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118408 has offset 0).

The definition of A118408 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118408.P13013249655991065928

`ogf((1+2x+x^2)/(1+x+x^2-x^3-2x^5))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118408

/-- `ogf((1+2x+x^2)/(1+x+x^2-x^3-2x^5))` -/
def P13013249655991065928.Spec : Prop :=
  ∀ n, P13013249655991065928.a n = A118408 n

theorem P13013249655991065928.correct : P13013249655991065928.Spec := by
  intro n
  simp only [A118408]

end A118408

/-! ## A118408.P7991888673922869917

`A137505(n)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A118408.P7991888673922869917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A137505 n - a (n - 2)

end

end A118408.P7991888673922869917

namespace A118408

/-- `A137505(n)-a(n-2)` -/
def P7991888673922869917.Spec : Prop :=
  ∀ n, P7991888673922869917.a n = A118408 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7991888673922869917.correct : P7991888673922869917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118408] [A118408.P7991888673922869917.a, A118408.P13013249655991065928.a] [A137505, A137505.P5932675182532102781.a]

end A118408

/-! ## A118408.P6501612276194551554

`∑[A118407(∑[n])]`
-/

namespace A118408.P6501612276194551554
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118407 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118408.P6501612276194551554

namespace A118408

/-- `∑[A118407(∑[n])]` -/
def P6501612276194551554.Spec : Prop :=
  ∀ n, P6501612276194551554.a n = A118408 n

end A118408

/-!
# A118409: Unsigned row sums of triangle A118407.

The programs for A118409, the canonical program `A118409.P17758856717627435125` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118409 has offset 0).

The definition of A118409 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118409.P17758856717627435125

`ogf((1+2x^2+2x^3-3x^4+2x^5-2x^6)/(1-x-3x^4+3x^5-4x^8+4x^9))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118409

/-- `ogf((1+2x^2+2x^3-3x^4+2x^5-2x^6)/(1-x-3x^4+3x^5-4x^8+4x^9))` -/
def P17758856717627435125.Spec : Prop :=
  ∀ n, P17758856717627435125.a n = A118409 n

theorem P17758856717627435125.correct : P17758856717627435125.Spec := by
  intro n
  simp only [A118409]

end A118409

/-! ## A118409.P10668805341751321481

`∑[abs(A118407(∑[n]))]`
-/

namespace A118409.P10668805341751321481
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A118407 (∑ j ∈ Finset.range (n + 1), f2 j)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118409.P10668805341751321481

namespace A118409

/-- `∑[abs(A118407(∑[n]))]` -/
def P10668805341751321481.Spec : Prop :=
  ∀ n, P10668805341751321481.a n = A118409 n

end A118409

/-! ## A118409.P4265121384064554273

`∑[A000194(A118407(∑[n])²)]`
-/

namespace A118409.P4265121384064554273
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A118407 (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118409.P4265121384064554273

namespace A118409

/-- `∑[A000194(A118407(∑[n])²)]` -/
def P4265121384064554273.Spec : Prop :=
  ∀ n, P4265121384064554273.a n = A118409 n

end A118409

/-!
# A118410: G.f. A(x) = Sum_{n>=0} a(n)*x^n/2^(n*(n-1)/2) satisfies: A(x) = Sum_{n>=0} A(x)^n*x^n/2^(n*(n-1)/2).

The programs for A118410, there is no canonical definition to state claims against.
-/

/-! ## A118410.P1745773658633317708

`and(A183483(A023439(2*n+1)), A240936(n))`
-/

namespace A118410.P1745773658633317708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A183483 (A023439 (2 * n + 1)).toNat) (A240936 n)

end

end A118410.P1745773658633317708

/-! ## A118410.P18386354475138783228

`and(A183483(A171997(3*n+4)), A240936(n))`
-/

namespace A118410.P18386354475138783228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A183483 (A171997 (3 * n + 4)).toNat) (A240936 n)

end

end A118410.P18386354475138783228

/-!
# A118413: Triangle read by rows: T(n,k) = (2*n-1)*2^(k-1), 0<k<=n.

The programs for A118413, the canonical program `A118413.P5278517520903194411` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118413 has offset 1).

The definition of A118413 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(row(n)+1)-1)*2^col(n)` (program `A118413.P5278517520903194411`, by `A118413.P5278517520903194411.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118413.P5278517520903194411

`(2*(row(n)+1)-1)*2^col(n)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118413

/-- `(2*(row(n)+1)-1)*2^col(n)` -/
def P5278517520903194411.Spec : Prop :=
  ∀ n, P5278517520903194411.a n = A118413 (n + 1)

theorem P5278517520903194411.correct : P5278517520903194411.Spec := by
  intro n
  simp only [A118413, Nat.add_sub_cancel]

end A118413

/-! ## A118413.P11353985053561445552

`(1+2*row(n))*2^col(n)`
-/

namespace A118413.P11353985053561445552
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + 2 * SequenceMachineLib.triRow n) * 2 ^ SequenceMachineLib.triCol n

end

end A118413.P11353985053561445552

namespace A118413

/-- `(1+2*row(n))*2^col(n)` -/
def P11353985053561445552.Spec : Prop :=
  ∀ n, (P11353985053561445552.a n : ℤ) = A118413 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P11353985053561445552.correct : P11353985053561445552.Spec := by
  intro n
  simp only [A118413, Nat.add_sub_cancel, A118413.P11353985053561445552.a, A118413.P5278517520903194411.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A118413

/-! ## A118413.P15137784740408689695

`(∑[2*char[∑[n]]]-1)*2^col(n)`
-/

namespace A118413.P15137784740408689695
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1) * (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A118413.P15137784740408689695

namespace A118413

/-- `(∑[2*char[∑[n]]]-1)*2^col(n)` -/
def P15137784740408689695.Spec : Prop :=
  ∀ n, P15137784740408689695.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P15800700448890427372

`2^col(n)*A131507(n)`
-/

namespace A118413.P15800700448890427372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A131507 n

end

end A118413.P15800700448890427372

namespace A118413

/-- `2^col(n)*A131507(n)` -/
def P15800700448890427372.Spec : Prop :=
  ∀ n, P15800700448890427372.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P5314160509760688592

`2^col(n)*A005408(row(n))`
-/

namespace A118413.P5314160509760688592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A005408 (SequenceMachineLib.triRow n)

end

end A118413.P5314160509760688592

namespace A118413

/-- `2^col(n)*A005408(row(n))` -/
def P5314160509760688592.Spec : Prop :=
  ∀ n, P5314160509760688592.a n = A118413 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5314160509760688592.correct : P5314160509760688592.Spec := by
  intro n
  simp only [A118413, Nat.add_sub_cancel, A118413.P5314160509760688592.a, A118413.P5278517520903194411.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118413

/-! ## A118413.P3105641507826198871

`(2*row(n)+1)*A059268(n)`
-/

namespace A118413.P3105641507826198871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.triRow n + 1 : ℤ) * A059268 n

end

end A118413.P3105641507826198871

namespace A118413

/-- `(2*row(n)+1)*A059268(n)` -/
def P3105641507826198871.Spec : Prop :=
  ∀ n, P3105641507826198871.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P6908954267500262777

`(2*floor(sqrt(2*n+1)+1/2)-1)*A000079(col(n))`
-/

namespace A118413.P6908954267500262777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * ⌊Real.sqrt (2 * n + 1 : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋ - 1) * A000079 (SequenceMachineLib.triCol n)

end

end A118413.P6908954267500262777

namespace A118413

/-- `(2*floor(sqrt(2*n+1)+1/2)-1)*A000079(col(n))` -/
def P6908954267500262777.Spec : Prop :=
  ∀ n, P6908954267500262777.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P15292587707269614068

`(2*floor(sqrt(2*n+1)+1/2)-1)*A011782(col(n)+1)`
-/

namespace A118413.P15292587707269614068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * ⌊Real.sqrt (2 * n + 1 : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋ - 1) * A011782 (SequenceMachineLib.triCol n + 1)

end

end A118413.P15292587707269614068

namespace A118413

/-- `(2*floor(sqrt(2*n+1)+1/2)-1)*A011782(col(n)+1)` -/
def P15292587707269614068.Spec : Prop :=
  ∀ n, P15292587707269614068.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P8171649626606925658

`A059268(n)*A131507(n)`
-/

namespace A118413.P8171649626606925658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A131507 n

end

end A118413.P8171649626606925658

namespace A118413

/-- `A059268(n)*A131507(n)` -/
def P8171649626606925658.Spec : Prop :=
  ∀ n, P8171649626606925658.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P15949000476604918146

`A393901(n+1)+A152920(n)`
-/

namespace A118413.P15949000476604918146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393901 (n + 1) + A152920 n

end

end A118413.P15949000476604918146

namespace A118413

/-- `A393901(n+1)+A152920(n)` -/
def P15949000476604918146.Spec : Prop :=
  ∀ n, P15949000476604918146.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P10935104765922935404

`2^A002262(n)*A131507(n)`
-/

namespace A118413.P10935104765922935404
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A131507 n : ℚ)

end

end A118413.P10935104765922935404

namespace A118413

/-- `2^A002262(n)*A131507(n)` -/
def P10935104765922935404.Spec : Prop :=
  ∀ n, P10935104765922935404.a n = (A118413 (n + 1) : ℚ)

end A118413

/-! ## A118413.P16208910529855501755

`A118416(n+1)-A123002(n+1)`
-/

namespace A118413.P16208910529855501755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118416 (n + 1) - A123002 (n + 1)

end

end A118413.P16208910529855501755

namespace A118413

/-- `A118416(n+1)-A123002(n+1)` -/
def P16208910529855501755.Spec : Prop :=
  ∀ n, P16208910529855501755.a n = A118413 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16208910529855501755.correct : P16208910529855501755.Spec := by
  intro n
  simp only [A118413, Nat.add_sub_cancel, A118413.P16208910529855501755.a, A118413.P5278517520903194411.a, A118416, A118416.P9006777836703307305.a, A123002, A123002.P8678046357304303956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118413

/-! ## A118413.P8117738982919355732

`(A111650(n+1)-1)*A059268(n)`
-/

namespace A118413.P8117738982919355732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A111650 (n + 1) - 1) * A059268 n

end

end A118413.P8117738982919355732

namespace A118413

/-- `(A111650(n+1)-1)*A059268(n)` -/
def P8117738982919355732.Spec : Prop :=
  ∀ n, P8117738982919355732.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P5853293880487425335

`lcm(A059268(n), A131507(n%(n+1)))`
-/

namespace A118413.P5853293880487425335
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A059268 n) (A131507 (n % (n + 1)))

end

end A118413.P5853293880487425335

namespace A118413

/-- `lcm(A059268(n), A131507(n%(n+1)))` -/
def P5853293880487425335.Spec : Prop :=
  ∀ n, (P5853293880487425335.a n : ℤ) = A118413 (n + 1)

end A118413

/-! ## A118413.P3522177209560155263

`A005408(A003056(n))*A059268(n)`
-/

namespace A118413.P3522177209560155263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A003056 n).toNat * A059268 n

end

end A118413.P3522177209560155263

namespace A118413

/-- `A005408(A003056(n))*A059268(n)` -/
def P3522177209560155263.Spec : Prop :=
  ∀ n, P3522177209560155263.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P985185820288700285

`A000079(A002262(n))*A131507(n)`
-/

namespace A118413.P985185820288700285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A131507 n

end

end A118413.P985185820288700285

namespace A118413

/-- `A000079(A002262(n))*A131507(n)` -/
def P985185820288700285.Spec : Prop :=
  ∀ n, P985185820288700285.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P12350071645965804804

`A004273(A002024(n+1))*A059268(n)`
-/

namespace A118413.P12350071645965804804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A002024 (n + 1)).toNat * A059268 n

end

end A118413.P12350071645965804804

namespace A118413

/-- `A004273(A002024(n+1))*A059268(n)` -/
def P12350071645965804804.Spec : Prop :=
  ∀ n, P12350071645965804804.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P13626126452362371110

`(A003056(n)+A002024(n+1))*A059268(n)`
-/

namespace A118413.P13626126452362371110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003056 n + A002024 (n + 1)) * A059268 n

end

end A118413.P13626126452362371110

namespace A118413

/-- `(A003056(n)+A002024(n+1))*A059268(n)` -/
def P13626126452362371110.Spec : Prop :=
  ∀ n, P13626126452362371110.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P17781699499303547143

`A000079(A002262(n))*A005408(A003056(n))`
-/

namespace A118413.P17781699499303547143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A005408 (A003056 n).toNat

end

end A118413.P17781699499303547143

namespace A118413

/-- `A000079(A002262(n))*A005408(A003056(n))` -/
def P17781699499303547143.Spec : Prop :=
  ∀ n, P17781699499303547143.a n = A118413 (n + 1)

end A118413

/-! ## A118413.P3729434152943159532

`A000267(A061885(n))*A059268(n)`
-/

namespace A118413.P3729434152943159532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A061885 n).toNat * A059268 n

end

end A118413.P3729434152943159532

namespace A118413

/-- `A000267(A061885(n))*A059268(n)` -/
def P3729434152943159532.Spec : Prop :=
  ∀ n, P3729434152943159532.a n = A118413 (n + 1)

end A118413

/-!
# A118414: a(n) = (2*n - 1) * (2^n - 1).

The programs for A118414, the canonical program `A118414.P17819982263612519796` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118414 has offset 1).

The definition of A118414 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)*(2^(n+1)-1)` (program `A118414.P17819982263612519796`, by `A118414.P17819982263612519796.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118414.P17819982263612519796

`(2*(n+1)-1)*(2^(n+1)-1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118414

/-- `(2*(n+1)-1)*(2^(n+1)-1)` -/
def P17819982263612519796.Spec : Prop :=
  ∀ n, P17819982263612519796.a n = A118414 (n + 1)

theorem P17819982263612519796.correct : P17819982263612519796.Spec := by
  intro n
  simp only [A118414, Nat.add_sub_cancel]

end A118414

/-! ## A118414.P15947017237183833583

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=9, a(2)=35, a(3)=105`
-/

namespace A118414.P15947017237183833583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 35, 105] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 12 * a (n - 3) - 4 * a (n - 4)

end

end A118414.P15947017237183833583

namespace A118414

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P15947017237183833583.Spec : Prop :=
  ∀ n, P15947017237183833583.a n = A118414 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15947017237183833583.correct : P15947017237183833583.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A118414, Nat.add_sub_cancel, A118414.P15947017237183833583.a, A118414.P17819982263612519796.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A118414, Nat.add_sub_cancel, A118414.P15947017237183833583.a, A118414.P17819982263612519796.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A118414

/-! ## A118414.P4293135428571982794

`or(1, n+n)*∑[2^n]`
-/

namespace A118414.P4293135428571982794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A118414.P4293135428571982794

namespace A118414

/-- `or(1, n+n)*∑[2^n]` -/
def P4293135428571982794.Spec : Prop :=
  ∀ n, (P4293135428571982794.a n : ℤ) = A118414 (n + 1)

end A118414

/-! ## A118414.P6552843654428801310

`∑[∑[ogf((1+3x-6x^2)/(1-4x+4x^2))]]`
-/

namespace A118414.P6552843654428801310
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -6] [1, -4, 4] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118414.P6552843654428801310

namespace A118414

/-- `∑[∑[ogf((1+3x-6x^2)/(1-4x+4x^2))]]` -/
def P6552843654428801310.Spec : Prop :=
  ∀ n, P6552843654428801310.a n = A118414 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6552843654428801310.correct : P6552843654428801310.Spec := by
  sequence_tactic Tactics.keepers_merged [A118414] [A118414.P6552843654428801310.f2, A118414.P6552843654428801310.f1, A118414.P6552843654428801310.a, A118414.P17819982263612519796.a] []

end A118414

/-! ## A118414.P10993156653310072368

`∑{#}[n, (2*n+1)*2^#]`
-/

namespace A118414.P10993156653310072368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 * n + 1) * 2 ^ k

end

end A118414.P10993156653310072368

namespace A118414

/-- `∑{#}[n, (2*n+1)*2^#]` -/
def P10993156653310072368.Spec : Prop :=
  ∀ n, (P10993156653310072368.a n : ℤ) = A118414 (n + 1)

end A118414

/-! ## A118414.P12016277723228172236

`∑[2*a(n-1)]*Δ[n²]` with `a(0)=1`
-/

namespace A118414.P12016277723228172236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A118414.P12016277723228172236

namespace A118414

/-- `∑[2*a(n-1)]*Δ[n²]` -/
def P12016277723228172236.Spec : Prop :=
  ∀ n, P12016277723228172236.a n = A118414 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12016277723228172236.correct : P12016277723228172236.Spec := by
  sequence_tactic Tactics.keepers_merged [A118414] [A118414.P12016277723228172236.f1, A118414.P12016277723228172236.f2, A118414.P12016277723228172236.a, A118414.P17819982263612519796.a] []

end A118414

/-! ## A118414.P10597973491139663172

`2*(lcm(2^n, Δ[n²])-n)-1`
-/

namespace A118414.P10597973491139663172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((Int.lcm (2 ^ n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ) - (n : ℤ)) - 1

end

end A118414.P10597973491139663172

namespace A118414

/-- `2*(lcm(2^n, Δ[n²])-n)-1` -/
def P10597973491139663172.Spec : Prop :=
  ∀ n, P10597973491139663172.a n = A118414 (n + 1)

end A118414

/-! ## A118414.P7091367603552616697

`(2*n+1)*∑[2*a(n-1)]` with `a(0)=1`
-/

namespace A118414.P7091367603552616697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A118414.P7091367603552616697

namespace A118414

/-- `(2*n+1)*∑[2*a(n-1)]` -/
def P7091367603552616697.Spec : Prop :=
  ∀ n, (P7091367603552616697.a n : ℤ) = A118414 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7091367603552616697.correct : P7091367603552616697.Spec := by
  sequence_tactic Tactics.keepers_merged [A118414] [A118414.P7091367603552616697.f1, A118414.P7091367603552616697.a, A118414.P17819982263612519796.a] []

end A118414

/-! ## A118414.P9450594232118866991

`lcm(2*n+1, (2*n+1)*∑[2^n])`
-/

namespace A118414.P9450594232118866991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n + 1) ((2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A118414.P9450594232118866991

namespace A118414

/-- `lcm(2*n+1, (2*n+1)*∑[2^n])` -/
def P9450594232118866991.Spec : Prop :=
  ∀ n, (P9450594232118866991.a n : ℤ) = A118414 (n + 1)

end A118414

/-! ## A118414.P9835410836734427953

`(2*n+1)*Δ[2*a(n-1)+n]` with `a(0)=0`
-/

namespace A118414.P9835410836734427953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  2 * f1 (n - 1) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A118414.P9835410836734427953

namespace A118414

/-- `(2*n+1)*Δ[2*a(n-1)+n]` -/
def P9835410836734427953.Spec : Prop :=
  ∀ n, P9835410836734427953.a n = A118414 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9835410836734427953.correct : P9835410836734427953.Spec := by
  sequence_tactic Tactics.keepers_merged [A118414] [A118414.P9835410836734427953.f1, A118414.P9835410836734427953.a, A118414.P17819982263612519796.a] []

end A118414

/-! ## A118414.P16364550177059592614

`A118417(n)-Δ[n²]`
-/

namespace A118414.P16364550177059592614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118417 n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A118414.P16364550177059592614

namespace A118414

/-- `A118417(n)-Δ[n²]` -/
def P16364550177059592614.Spec : Prop :=
  ∀ n, P16364550177059592614.a n = A118414 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16364550177059592614.correct : P16364550177059592614.Spec := by
  intro n
  simp only [A118414, Nat.add_sub_cancel, A118414.P16364550177059592614.f1, A118414.P16364550177059592614.a, A118414.P17819982263612519796.a, A118417, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A118414

/-! ## A118414.P12669940251047725534

`∑[A128135(n+2)-2]`
-/

namespace A118414.P12669940251047725534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128135 (n + 2) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118414.P12669940251047725534

namespace A118414

/-- `∑[A128135(n+2)-2]` -/
def P12669940251047725534.Spec : Prop :=
  ∀ n, P12669940251047725534.a n = A118414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12669940251047725534.correct : P12669940251047725534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118414] [A118414.P12669940251047725534.f1, A118414.P12669940251047725534.a, A118414.P17819982263612519796.a] [A128135, A128135.P17280713247428981015.a]

end A118414

/-! ## A118414.P4431480797349403359

`record[(n+1)*A077896(n)]`
-/

namespace A118414.P4431480797349403359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A077896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118414.P4431480797349403359

namespace A118414

/-- `record[(n+1)*A077896(n)]` -/
def P4431480797349403359.Spec : Prop :=
  ∀ n, P4431480797349403359.a n = A118414 (n + 1)

end A118414

/-! ## A118414.P11167518106566162882

`record[(n+1)*A316742(n)]`
-/

namespace A118414.P11167518106566162882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A316742 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118414.P11167518106566162882

namespace A118414

/-- `record[(n+1)*A316742(n)]` -/
def P11167518106566162882.Spec : Prop :=
  ∀ n, P11167518106566162882.a n = A118414 (n + 1)

end A118414

/-! ## A118414.P8681772908150175231

`record[or(1, n)*A290678(n)]`
-/

namespace A118414.P8681772908150175231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) * A290678 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118414.P8681772908150175231

namespace A118414

/-- `record[or(1, n)*A290678(n)]` -/
def P8681772908150175231.Spec : Prop :=
  ∀ n, P8681772908150175231.a n = A118414 (n + 1)

end A118414

/-! ## A118414.P5094306391398420229

`2*A208658(n+1)+1`
-/

namespace A118414.P5094306391398420229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A208658 (n + 1) + 1

end

end A118414.P5094306391398420229

namespace A118414

/-- `2*A208658(n+1)+1` -/
def P5094306391398420229.Spec : Prop :=
  ∀ n, P5094306391398420229.a n = A118414 (n + 1)

end A118414

/-! ## A118414.P3855954875214389409

`2*A271771(n+1)-1`
-/

namespace A118414.P3855954875214389409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A271771 (n + 1) - 1

end

end A118414.P3855954875214389409

namespace A118414

/-- `2*A271771(n+1)-1` -/
def P3855954875214389409.Spec : Prop :=
  ∀ n, P3855954875214389409.a n = A118414 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3855954875214389409.correct : P3855954875214389409.Spec := by
  intro n
  simp only [A118414, Nat.add_sub_cancel, A118414.P3855954875214389409.a, A118414.P17819982263612519796.a, A271771, A271771.P1012351759369634342.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A118414

/-! ## A118414.P3804680137028110303

`A059673(n+1)-(n+1)`
-/

namespace A118414.P3804680137028110303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059673 (n + 1) - (n + 1 : ℤ)

end

end A118414.P3804680137028110303

namespace A118414

/-- `A059673(n+1)-(n+1)` -/
def P3804680137028110303.Spec : Prop :=
  ∀ n, P3804680137028110303.a n = A118414 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3804680137028110303.correct : P3804680137028110303.Spec := by
  intro n
  simp only [A118414, Nat.add_sub_cancel, A118414.P3804680137028110303.a, A118414.P17819982263612519796.a, A059673, A059673.P1135629432888691762.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A118414

/-! ## A118414.P7227846262906371638

`A392083(n+1)-2*(n+1)`
-/

namespace A118414.P7227846262906371638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392083 (n + 1) - (2 * (n + 1) : ℤ)

end

end A118414.P7227846262906371638

namespace A118414

/-- `A392083(n+1)-2*(n+1)` -/
def P7227846262906371638.Spec : Prop :=
  ∀ n, P7227846262906371638.a n = A118414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7227846262906371638.correct : P7227846262906371638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118414] [A118414.P7227846262906371638.a, A118414.P17819982263612519796.a] [A392083, A392083.P6764457592341736571.a]

end A118414

/-! ## A118414.P1649354123086788504

`A075554(2*n+1)-Δ[n²]`
-/

namespace A118414.P1649354123086788504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075554 (2 * n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A118414.P1649354123086788504

namespace A118414

/-- `A075554(2*n+1)-Δ[n²]` -/
def P1649354123086788504.Spec : Prop :=
  ∀ n, P1649354123086788504.a n = A118414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1649354123086788504.correct : P1649354123086788504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118414] [A118414.P1649354123086788504.f1, A118414.P1649354123086788504.a, A118414.P17819982263612519796.a] [A075554, A075554.P13325017565573494726.a]

end A118414

/-!
# A118415: a(n) = (4*n - 3) * 2^(n - 1).

The programs for A118415, the canonical program `A118415.P7682616475618556844` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118415 has offset 1).

The definition of A118415 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4*(n+1)-3)*2^n` (program `A118415.P7682616475618556844`, by `A118415.P7682616475618556844.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118415.P262599139077351556

`ogf((1+6x)/(1-4x+4x^2))`
-/

namespace A118415.P262599139077351556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, -4, 4] n

end

end A118415.P262599139077351556

namespace A118415

/-- `ogf((1+6x)/(1-4x+4x^2))` -/
def P262599139077351556.Spec : Prop :=
  ∀ n, P262599139077351556.a n = A118415 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P262599139077351556.correct : P262599139077351556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118415, Nat.add_sub_cancel, A118415.P262599139077351556.a, A118415.P7682616475618556844.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118415

/-! ## A118415.P7682616475618556844

`(4*(n+1)-3)*2^n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118415

/-- `(4*(n+1)-3)*2^n` -/
def P7682616475618556844.Spec : Prop :=
  ∀ n, P7682616475618556844.a n = A118415 (n + 1)

theorem P7682616475618556844.correct : P7682616475618556844.Spec := by
  intro n
  simp only [A118415, Nat.add_sub_cancel]

end A118415

/-! ## A118415.P15513588277189177959

`lcm(1+4*n, 2^n)`
-/

namespace A118415.P15513588277189177959
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + 4 * n) (2 ^ n)

end

end A118415.P15513588277189177959

namespace A118415

/-- `lcm(1+4*n, 2^n)` -/
def P15513588277189177959.Spec : Prop :=
  ∀ n, (P15513588277189177959.a n : ℤ) = A118415 (n + 1)

end A118415

/-! ## A118415.P7448504689354653834

`or(1, 4*n)*2^n`
-/

namespace A118415.P7448504689354653834
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * n) * 2 ^ n

end

end A118415.P7448504689354653834

namespace A118415

/-- `or(1, 4*n)*2^n` -/
def P7448504689354653834.Spec : Prop :=
  ∀ n, (P7448504689354653834.a n : ℤ) = A118415 (n + 1)

end A118415

/-! ## A118415.P11740697620232261366

`xor(1, 4*n)*2^n`
-/

namespace A118415.P11740697620232261366
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (4 * n) * 2 ^ n

end

end A118415.P11740697620232261366

namespace A118415

/-- `xor(1, 4*n)*2^n` -/
def P11740697620232261366.Spec : Prop :=
  ∀ n, (P11740697620232261366.a n : ℤ) = A118415 (n + 1)

end A118415

/-! ## A118415.P9332993000963995274

`Δ[C(2*n, 2)]*2^n`
-/

namespace A118415.P9332993000963995274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * (2 ^ n : ℤ)

end

end A118415.P9332993000963995274

namespace A118415

/-- `Δ[C(2*n, 2)]*2^n` -/
def P9332993000963995274.Spec : Prop :=
  ∀ n, P9332993000963995274.a n = A118415 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9332993000963995274.correct : P9332993000963995274.Spec := by
  intro n
  simp only [A118415, Nat.add_sub_cancel, A118415.P9332993000963995274.f1, A118415.P9332993000963995274.a, A118415.P7682616475618556844.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A118415

/-! ## A118415.P3989890341449540303

`4*(a(n-1)-a(n-2))` with `a(0)=1, a(1)=10`
-/

namespace A118415.P3989890341449540303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  4 * (a (n - 1) - a (n - 2))

end

end A118415.P3989890341449540303

namespace A118415

/-- `4*(a(n-1)-a(n-2))` -/
def P3989890341449540303.Spec : Prop :=
  ∀ n, P3989890341449540303.a n = A118415 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P3989890341449540303.correct : P3989890341449540303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A118415, Nat.add_sub_cancel, A118415.P3989890341449540303.a, A118415.P7682616475618556844.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A118415, Nat.add_sub_cancel, A118415.P3989890341449540303.a, A118415.P7682616475618556844.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A118415

/-! ## A118415.P4379941849760154194

`a(n-1)+a(n-1)+2^(n+2)` with `a(0)=1`
-/

namespace A118415.P4379941849760154194
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 2 ^ (n + 2))

end

end A118415.P4379941849760154194

namespace A118415

/-- `a(n-1)+a(n-1)+2^(n+2)` -/
def P4379941849760154194.Spec : Prop :=
  ∀ n, (P4379941849760154194.a n : ℤ) = A118415 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P4379941849760154194.correct : P4379941849760154194.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A118415, Nat.add_sub_cancel, A118415.P4379941849760154194.a, A118415.P7682616475618556844.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A118415, Nat.add_sub_cancel, A118415.P4379941849760154194.a, A118415.P7682616475618556844.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A118415

/-! ## A118415.P5529149127121569139

`A097578(2*n)`
-/

namespace A118415.P5529149127121569139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097578 (2 * n)

end

end A118415.P5529149127121569139

namespace A118415

/-- `A097578(2*n)` -/
def P5529149127121569139.Spec : Prop :=
  ∀ n, P5529149127121569139.a n = A118415 (n + 1)

end A118415

/-! ## A118415.P2641415543315893885

`A118417(n)-2^n`
-/

namespace A118415.P2641415543315893885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118417 n - (2 ^ n : ℤ)

end

end A118415.P2641415543315893885

namespace A118415

/-- `A118417(n)-2^n` -/
def P2641415543315893885.Spec : Prop :=
  ∀ n, P2641415543315893885.a n = A118415 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2641415543315893885.correct : P2641415543315893885.Spec := by
  intro n
  simp only [A118415, Nat.add_sub_cancel, A118415.P2641415543315893885.a, A118415.P7682616475618556844.a, A118417, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118415

/-! ## A118415.P15915977436105722345

`record[Δ[n²]*A077957(n)]`
-/

namespace A118415.P15915977436105722345
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) * A077957 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118415.P15915977436105722345

namespace A118415

/-- `record[Δ[n²]*A077957(n)]` -/
def P15915977436105722345.Spec : Prop :=
  ∀ n, P15915977436105722345.a n = A118415 (n + 1)

end A118415

/-! ## A118415.P14072779498826346829

`A000079(n+2)+2*a(n-1)` with `a(0)=1`
-/

namespace A118415.P14072779498826346829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000079 (n + 2) + 2 * a (n - 1)

end

end A118415.P14072779498826346829

namespace A118415

/-- `A000079(n+2)+2*a(n-1)` -/
def P14072779498826346829.Spec : Prop :=
  ∀ n, P14072779498826346829.a n = A118415 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P14072779498826346829.correct : P14072779498826346829.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A118415, Nat.add_sub_cancel, A118415.P14072779498826346829.a, A118415.P7682616475618556844.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A118415, Nat.add_sub_cancel, A118415.P14072779498826346829.a, A118415.P7682616475618556844.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A118415

/-! ## A118415.P6191911583787576944

`A131577(n+3)+2*a(n-1)` with `a(0)=1`
-/

namespace A118415.P6191911583787576944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A131577 (n + 3) + 2 * a (n - 1)

end

end A118415.P6191911583787576944

namespace A118415

/-- `A131577(n+3)+2*a(n-1)` -/
def P6191911583787576944.Spec : Prop :=
  ∀ n, P6191911583787576944.a n = A118415 (n + 1)

end A118415

/-! ## A118415.P4566946448336590625

`a(n-1)+A146541(n)+a(n-1)` with `a(0)=1`
-/

namespace A118415.P4566946448336590625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A146541 n + a (n - 1))

end

end A118415.P4566946448336590625

namespace A118415

/-- `a(n-1)+A146541(n)+a(n-1)` -/
def P4566946448336590625.Spec : Prop :=
  ∀ n, P4566946448336590625.a n = A118415 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4566946448336590625.correct : P4566946448336590625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118415] [A118415.P4566946448336590625.a, A118415.P7682616475618556844.a] [A146541, A146541.P409439072290511295.a]

end A118415

/-! ## A118415.P17904310631817044209

`A048479(n)+A000225(n)`
-/

namespace A118415.P17904310631817044209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048479 n + A000225 n

end

end A118415.P17904310631817044209

namespace A118415

/-- `A048479(n)+A000225(n)` -/
def P17904310631817044209.Spec : Prop :=
  ∀ n, P17904310631817044209.a n = A118415 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17904310631817044209.correct : P17904310631817044209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118415] [A118415.P17904310631817044209.a, A118415.P7682616475618556844.a] [A000225, A000225.P6535533121115206393.a, A048479, A048479.P1911745015479396287.a]

end A118415

/-! ## A118415.P11490541701412048482

`A087323(n)+A048477(n)`
-/

namespace A118415.P11490541701412048482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087323 n + A048477 n

end

end A118415.P11490541701412048482

namespace A118415

/-- `A087323(n)+A048477(n)` -/
def P11490541701412048482.Spec : Prop :=
  ∀ n, P11490541701412048482.a n = A118415 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11490541701412048482.correct : P11490541701412048482.Spec := by
  intro n
  simp only [A118415, Nat.add_sub_cancel, A118415.P11490541701412048482.a, A118415.P7682616475618556844.a, A048477, A048477.P4668765606070532470.a, A087323, A087323.P14968093904984587548.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118415

/-! ## A118415.P4829070140924009131

`A130129(n)+A036289(n)`
-/

namespace A118415.P4829070140924009131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130129 n + A036289 n

end

end A118415.P4829070140924009131

namespace A118415

/-- `A130129(n)+A036289(n)` -/
def P4829070140924009131.Spec : Prop :=
  ∀ n, P4829070140924009131.a n = A118415 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4829070140924009131.correct : P4829070140924009131.Spec := by
  intro n
  simp only [A118415, Nat.add_sub_cancel, A118415.P4829070140924009131.a, A118415.P7682616475618556844.a, A036289, A036289.P13525419631139213940.a, A130129, A130129.P11653450629785786375.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118415

/-! ## A118415.P5386496585331833749

`A241204(n)+A155559(n)`
-/

namespace A118415.P5386496585331833749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241204 n + A155559 n

end

end A118415.P5386496585331833749

namespace A118415

/-- `A241204(n)+A155559(n)` -/
def P5386496585331833749.Spec : Prop :=
  ∀ n, P5386496585331833749.a n = A118415 (n + 1)

end A118415

/-! ## A118415.P6432305609070760842

`xor(A007283(n), A118417(n))`
-/

namespace A118415.P6432305609070760842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A007283 n) (A118417 n)

end

end A118415.P6432305609070760842

namespace A118415

/-- `xor(A007283(n), A118417(n))` -/
def P6432305609070760842.Spec : Prop :=
  ∀ n, P6432305609070760842.a n = A118415 (n + 1)

end A118415

/-! ## A118415.P10227142095792674010

`A058922(n+1)+A014480(n)`
-/

namespace A118415.P10227142095792674010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058922 (n + 1) + A014480 n

end

end A118415.P10227142095792674010

namespace A118415

/-- `A058922(n+1)+A014480(n)` -/
def P10227142095792674010.Spec : Prop :=
  ∀ n, P10227142095792674010.a n = A118415 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10227142095792674010.correct : P10227142095792674010.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118415] [A118415.P10227142095792674010.a, A118415.P7682616475618556844.a] [A014480, A014480.P10023141099273982588.a, A058922, A058922.P3560394704057486784.a]

end A118415

/-!
# A118416: Triangle read by rows: T(n,k) = (2*k-1)*2^(n-1), 0 < k <= n.

The programs for A118416, the canonical program `A118416.P9006777836703307305` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118416 has offset 1).

The definition of A118416 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(col(n)+1)-1)*2^row(n)` (program `A118416.P9006777836703307305`, by `A118416.P9006777836703307305.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118416.P9006777836703307305

`(2*(col(n)+1)-1)*2^row(n)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118416

/-- `(2*(col(n)+1)-1)*2^row(n)` -/
def P9006777836703307305.Spec : Prop :=
  ∀ n, P9006777836703307305.a n = A118416 (n + 1)

theorem P9006777836703307305.correct : P9006777836703307305.Spec := by
  intro n
  simp only [A118416, Nat.add_sub_cancel]

end A118416

/-! ## A118416.P14832031779287052820

`(2*col(n)+1)*2^row(n)`
-/

namespace A118416.P14832031779287052820
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.triCol n + 1) * 2 ^ SequenceMachineLib.triRow n

end

end A118416.P14832031779287052820

namespace A118416

/-- `(2*col(n)+1)*2^row(n)` -/
def P14832031779287052820.Spec : Prop :=
  ∀ n, (P14832031779287052820.a n : ℤ) = A118416 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14832031779287052820.correct : P14832031779287052820.Spec := by
  intro n
  simp only [A118416, Nat.add_sub_cancel, A118416.P14832031779287052820.a, A118416.P9006777836703307305.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A118416

/-! ## A118416.P10879547222783077073

`2^row(n)*A005408(col(n))`
-/

namespace A118416.P10879547222783077073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triRow n : ℤ) * A005408 (SequenceMachineLib.triCol n)

end

end A118416.P10879547222783077073

namespace A118416

/-- `2^row(n)*A005408(col(n))` -/
def P10879547222783077073.Spec : Prop :=
  ∀ n, P10879547222783077073.a n = A118416 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10879547222783077073.correct : P10879547222783077073.Spec := by
  intro n
  simp only [A118416, Nat.add_sub_cancel, A118416.P10879547222783077073.a, A118416.P9006777836703307305.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118416

/-! ## A118416.P1861613318039831062

`(2*col(n)+1)*A137688(n)`
-/

namespace A118416.P1861613318039831062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.triCol n + 1 : ℤ) * A137688 n

end

end A118416.P1861613318039831062

namespace A118416

/-- `(2*col(n)+1)*A137688(n)` -/
def P1861613318039831062.Spec : Prop :=
  ∀ n, P1861613318039831062.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P3561905851184601663

`(A075300(n)+1)*2^col(n)`
-/

namespace A118416.P3561905851184601663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A075300 n + 1) * (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A118416.P3561905851184601663

namespace A118416

/-- `(A075300(n)+1)*2^col(n)` -/
def P3561905851184601663.Spec : Prop :=
  ∀ n, P3561905851184601663.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P10655116346181088363

`(1+2*col(n))*A000079(row(n))`
-/

namespace A118416.P10655116346181088363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + 2 * SequenceMachineLib.triCol n : ℤ) * A000079 (SequenceMachineLib.triRow n)

end

end A118416.P10655116346181088363

namespace A118416

/-- `(1+2*col(n))*A000079(row(n))` -/
def P10655116346181088363.Spec : Prop :=
  ∀ n, P10655116346181088363.a n = A118416 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10655116346181088363.correct : P10655116346181088363.Spec := by
  intro n
  simp only [A118416, Nat.add_sub_cancel, A118416.P10655116346181088363.a, A118416.P9006777836703307305.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118416

/-! ## A118416.P4774462705873737083

`2^(row(n)-col(n))*A014480(col(n))`
-/

namespace A118416.P4774462705873737083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (A014480 (SequenceMachineLib.triCol n) : ℚ)

end

end A118416.P4774462705873737083

namespace A118416

/-- `2^(row(n)-col(n))*A014480(col(n))` -/
def P4774462705873737083.Spec : Prop :=
  ∀ n, P4774462705873737083.a n = (A118416 (n + 1) : ℚ)

end A118416

/-! ## A118416.P17695903883508484901

`A054582(n)*A059268(n)`
-/

namespace A118416.P17695903883508484901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054582 n * A059268 n

end

end A118416.P17695903883508484901

namespace A118416

/-- `A054582(n)*A059268(n)` -/
def P17695903883508484901.Spec : Prop :=
  ∀ n, P17695903883508484901.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P5246773537246551092

`lcm(A054582(n), A137688(n))`
-/

namespace A118416.P5246773537246551092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A054582 n) (A137688 n)

end

end A118416.P5246773537246551092

namespace A118416

/-- `lcm(A054582(n), A137688(n))` -/
def P5246773537246551092.Spec : Prop :=
  ∀ n, (P5246773537246551092.a n : ℤ) = A118416 (n + 1)

end A118416

/-! ## A118416.P3413088609323683996

`A137688(n)*A158405(n+1)`
-/

namespace A118416.P3413088609323683996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137688 n * A158405 (n + 1)

end

end A118416.P3413088609323683996

namespace A118416

/-- `A137688(n)*A158405(n+1)` -/
def P3413088609323683996.Spec : Prop :=
  ∀ n, P3413088609323683996.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P7042329690833759324

`(A288870(n)-1)*A059268(n)`
-/

namespace A118416.P7042329690833759324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A288870 n - 1) * A059268 n

end

end A118416.P7042329690833759324

namespace A118416

/-- `(A288870(n)-1)*A059268(n)` -/
def P7042329690833759324.Spec : Prop :=
  ∀ n, P7042329690833759324.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P30661620810498429

`A123002(n+1)+A118413(n+1)`
-/

namespace A118416.P30661620810498429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123002 (n + 1) + A118413 (n + 1)

end

end A118416.P30661620810498429

namespace A118416

/-- `A123002(n+1)+A118413(n+1)` -/
def P30661620810498429.Spec : Prop :=
  ∀ n, P30661620810498429.a n = A118416 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P30661620810498429.correct : P30661620810498429.Spec := by
  intro n
  simp only [A118416, Nat.add_sub_cancel, A118416.P30661620810498429.a, A118416.P9006777836703307305.a, A118413, A118413.P5278517520903194411.a, A123002, A123002.P8678046357304303956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118416

/-! ## A118416.P12353049958063135660

`2*A130124(n+1)-A137688(n)`
-/

namespace A118416.P12353049958063135660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A130124 (n + 1) - A137688 n

end

end A118416.P12353049958063135660

namespace A118416

/-- `2*A130124(n+1)-A137688(n)` -/
def P12353049958063135660.Spec : Prop :=
  ∀ n, P12353049958063135660.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P4717032756336723347

`A158405(n+1)/2*A140513(n)`
-/

namespace A118416.P4717032756336723347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158405 (n + 1) : ℚ) / 2 * (A140513 n : ℚ)

end

end A118416.P4717032756336723347

namespace A118416

/-- `A158405(n+1)/2*A140513(n)` -/
def P4717032756336723347.Spec : Prop :=
  ∀ n, P4717032756336723347.a n = (A118416 (n + 1) : ℚ)

end A118416

/-! ## A118416.P13904770906184103509

`2^A003056(n)*A158405(n+1)`
-/

namespace A118416.P13904770906184103509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A003056 n : ℤ) * (A158405 (n + 1) : ℚ)

end

end A118416.P13904770906184103509

namespace A118416

/-- `2^A003056(n)*A158405(n+1)` -/
def P13904770906184103509.Spec : Prop :=
  ∀ n, P13904770906184103509.a n = (A118416 (n + 1) : ℚ)

end A118416

/-! ## A118416.P4262927321453074348

`A005408(A002262(n))*A137688(n)`
-/

namespace A118416.P4262927321453074348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A002262 n).toNat * A137688 n

end

end A118416.P4262927321453074348

namespace A118416

/-- `A005408(A002262(n))*A137688(n)` -/
def P4262927321453074348.Spec : Prop :=
  ∀ n, P4262927321453074348.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P4762355728659286748

`A054582(n)*A054582(A112367(n))`
-/

namespace A118416.P4762355728659286748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054582 n * A054582 (A112367 n).toNat

end

end A118416.P4762355728659286748

namespace A118416

/-- `A054582(n)*A054582(A112367(n))` -/
def P4762355728659286748.Spec : Prop :=
  ∀ n, P4762355728659286748.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P8113867612743472599

`Δ[A007664(n)]*A005408(A002262(n))`
-/

namespace A118416.P8113867612743472599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A005408 (A002262 n).toNat

end

end A118416.P8113867612743472599

namespace A118416

/-- `Δ[A007664(n)]*A005408(A002262(n))` -/
def P8113867612743472599.Spec : Prop :=
  ∀ n, P8113867612743472599.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P4779280262236195800

`(A000051(A002262(n))-1)*A054582(n)`
-/

namespace A118416.P4779280262236195800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000051 (A002262 n).toNat - 1) * A054582 n

end

end A118416.P4779280262236195800

namespace A118416

/-- `(A000051(A002262(n))-1)*A054582(n)` -/
def P4779280262236195800.Spec : Prop :=
  ∀ n, P4779280262236195800.a n = A118416 (n + 1)

end A118416

/-! ## A118416.P18386717271160731204

`A000079(A002260(n+1)-1)*A054582(n)`
-/

namespace A118416.P18386717271160731204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002260 (n + 1) - 1).toNat * A054582 n

end

end A118416.P18386717271160731204

namespace A118416

/-- `A000079(A002260(n+1)-1)*A054582(n)` -/
def P18386717271160731204.Spec : Prop :=
  ∀ n, P18386717271160731204.a n = A118416 (n + 1)

end A118416

/-!
# A118417: a(n) = (2*n + 1) * 2^(n + 1).

The programs for A118417, the canonical program `A118417.P9530151106302004125` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118417 has offset 0).

The definition of A118417 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*2^(n+1)` (program `A118417.P9530151106302004125`, by `A118417.P9530151106302004125.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118417.P9530151106302004125

`(2*n+1)*2^(n+1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118417

/-- `(2*n+1)*2^(n+1)` -/
def P9530151106302004125.Spec : Prop :=
  ∀ n, (P9530151106302004125.a n : ℤ) = A118417 n

theorem P9530151106302004125.correct : P9530151106302004125.Spec := by
  intro n
  simp only [A118417]

end A118417

/-! ## A118417.P14550758778505746261

`ogf((2-6x^2+4x^3)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A118417.P14550758778505746261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -6, 4] [1, -6, 13, -12, 4] n

end

end A118417.P14550758778505746261

namespace A118417

/-- `ogf((2-6x^2+4x^3)/(1-6x+13x^2-12x^3+4x^4))` -/
def P14550758778505746261.Spec : Prop :=
  ∀ n, P14550758778505746261.a n = A118417 n

/-- Found by the tactic `generating_function`. -/
theorem P14550758778505746261.correct : P14550758778505746261.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118417, Nat.add_sub_cancel, A118417.P14550758778505746261.a, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A118417

/-! ## A118417.P14913011019775504240

`or(2, 4*n)*2^n`
-/

namespace A118417.P14913011019775504240
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (4 * n) * 2 ^ n

end

end A118417.P14913011019775504240

namespace A118417

/-- `or(2, 4*n)*2^n` -/
def P14913011019775504240.Spec : Prop :=
  ∀ n, (P14913011019775504240.a n : ℤ) = A118417 n

end A118417

/-! ## A118417.P5835338708969809160

`xor(2, 4*n)*2^n`
-/

namespace A118417.P5835338708969809160
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (4 * n) * 2 ^ n

end

end A118417.P5835338708969809160

namespace A118417

/-- `xor(2, 4*n)*2^n` -/
def P5835338708969809160.Spec : Prop :=
  ∀ n, (P5835338708969809160.a n : ℤ) = A118417 n

end A118417

/-! ## A118417.P9034571472730022

`lcm(2^(1+n), Δ[n²])`
-/

namespace A118417.P9034571472730022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ (1 + n) : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A118417.P9034571472730022

namespace A118417

/-- `lcm(2^(1+n), Δ[n²])` -/
def P9034571472730022.Spec : Prop :=
  ∀ n, (P9034571472730022.a n : ℤ) = A118417 n

end A118417

/-! ## A118417.P14116821314569177362

`record[lcm(2, n+1)]*2^n`
-/

namespace A118417.P14116821314569177362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * 2 ^ n

end

end A118417.P14116821314569177362

namespace A118417

/-- `record[lcm(2, n+1)]*2^n` -/
def P14116821314569177362.Spec : Prop :=
  ∀ n, (P14116821314569177362.a n : ℤ) = A118417 n

end A118417

/-! ## A118417.P17904735309836823400

`4*(a(n-1)-a(n-2))` with `a(0)=2, a(1)=12`
-/

namespace A118417.P17904735309836823400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 12] fun n a =>
  4 * (a (n - 1) - a (n - 2))

end

end A118417.P17904735309836823400

namespace A118417

/-- `4*(a(n-1)-a(n-2))` -/
def P17904735309836823400.Spec : Prop :=
  ∀ n, P17904735309836823400.a n = A118417 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17904735309836823400.correct : P17904735309836823400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A118417, Nat.add_sub_cancel, A118417.P17904735309836823400.a, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A118417, Nat.add_sub_cancel, A118417.P17904735309836823400.a, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A118417

/-! ## A118417.P14572545314585897493

`(a(n-1)-a(n-2))/(1/2)²` with `a(0)=2, a(1)=12`
-/

namespace A118417.P14572545314585897493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 12] fun n a =>
  (a (n - 1) - a (n - 2)) / ((1 : ℚ) / 2) ^ 2

end

end A118417.P14572545314585897493

namespace A118417

/-- `(a(n-1)-a(n-2))/(1/2)²` -/
def P14572545314585897493.Spec : Prop :=
  ∀ n, P14572545314585897493.a n = (A118417 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14572545314585897493.correct : P14572545314585897493.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A118417, Nat.add_sub_cancel, A118417.P14572545314585897493.a, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A118417, Nat.add_sub_cancel, A118417.P14572545314585897493.a, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A118417

/-! ## A118417.P2134471301059673651

`a(n-1)+a(n-1)+2^(n+2)` with `a(0)=2`
-/

namespace A118417.P2134471301059673651
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (a (n - 1) + 2 ^ (n + 2))

end

end A118417.P2134471301059673651

namespace A118417

/-- `a(n-1)+a(n-1)+2^(n+2)` -/
def P2134471301059673651.Spec : Prop :=
  ∀ n, (P2134471301059673651.a n : ℤ) = A118417 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2134471301059673651.correct : P2134471301059673651.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A118417, Nat.add_sub_cancel, A118417.P2134471301059673651.a, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A118417, Nat.add_sub_cancel, A118417.P2134471301059673651.a, A118417.P9530151106302004125.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A118417

/-! ## A118417.P14598918995673181180

`A075554(Δ[n²])`
-/

namespace A118417.P14598918995673181180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075554 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A118417.P14598918995673181180

namespace A118417

/-- `A075554(Δ[n²])` -/
def P14598918995673181180.Spec : Prop :=
  ∀ n, P14598918995673181180.a n = A118417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14598918995673181180.correct : P14598918995673181180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118417] [A118417.P14598918995673181180.f1, A118417.P14598918995673181180.a, A118417.P9530151106302004125.a] [A075554, A075554.P13325017565573494726.a]

end A118417

/-! ## A118417.P6555746609055376216

`A132314(Δ[n²])`
-/

namespace A118417.P6555746609055376216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132314 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A118417.P6555746609055376216

namespace A118417

/-- `A132314(Δ[n²])` -/
def P6555746609055376216.Spec : Prop :=
  ∀ n, P6555746609055376216.a n = A118417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6555746609055376216.correct : P6555746609055376216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118417] [A118417.P6555746609055376216.f1, A118417.P6555746609055376216.a, A118417.P9530151106302004125.a] [A132314, A132314.P2744517062766010455.a]

end A118417

/-! ## A118417.P7351862017386933313

`A187272(Δ[n²])`
-/

namespace A118417.P7351862017386933313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187272 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A118417.P7351862017386933313

namespace A118417

/-- `A187272(Δ[n²])` -/
def P7351862017386933313.Spec : Prop :=
  ∀ n, P7351862017386933313.a n = A118417 n

end A118417

/-! ## A118417.P15597856340460299626

`∑[2*A052951(n)]`
-/

namespace A118417.P15597856340460299626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118417.P15597856340460299626

namespace A118417

/-- `∑[2*A052951(n)]` -/
def P15597856340460299626.Spec : Prop :=
  ∀ n, P15597856340460299626.a n = A118417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15597856340460299626.correct : P15597856340460299626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118417] [A118417.P15597856340460299626.f1, A118417.P15597856340460299626.a, A118417.P9530151106302004125.a] [A052951, A052951.P1560363449655335714.a]

end A118417

/-! ## A118417.P12287156815628223897

`A392083(n+1)-1`
-/

namespace A118417.P12287156815628223897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392083 (n + 1) - 1

end

end A118417.P12287156815628223897

namespace A118417

/-- `A392083(n+1)-1` -/
def P12287156815628223897.Spec : Prop :=
  ∀ n, P12287156815628223897.a n = A118417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12287156815628223897.correct : P12287156815628223897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118417] [A118417.P12287156815628223897.a, A118417.P9530151106302004125.a] [A392083, A392083.P6764457592341736571.a]

end A118417

/-! ## A118417.P4779229939613256287

`A059673(n+1)+n`
-/

namespace A118417.P4779229939613256287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059673 (n + 1) + (n : ℤ)

end

end A118417.P4779229939613256287

namespace A118417

/-- `A059673(n+1)+n` -/
def P4779229939613256287.Spec : Prop :=
  ∀ n, P4779229939613256287.a n = A118417 n

/-- Found by the tactic `unfold_references`. -/
theorem P4779229939613256287.correct : P4779229939613256287.Spec := by
  intro n
  simp only [A118417, Nat.add_sub_cancel, A118417.P4779229939613256287.a, A118417.P9530151106302004125.a, A059673, A059673.P1135629432888691762.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118417

/-! ## A118417.P455479497867102995

`∑[A128135(n+2)]-1`
-/

namespace A118417.P455479497867102995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A118417.P455479497867102995

namespace A118417

/-- `∑[A128135(n+2)]-1` -/
def P455479497867102995.Spec : Prop :=
  ∀ n, P455479497867102995.a n = A118417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P455479497867102995.correct : P455479497867102995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118417] [A118417.P455479497867102995.f1, A118417.P455479497867102995.a, A118417.P9530151106302004125.a] [A128135, A128135.P17280713247428981015.a]

end A118417

/-! ## A118417.P17884761634148214702

`record[(n+1)*A135530(n)]`
-/

namespace A118417.P17884761634148214702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A135530 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118417.P17884761634148214702

namespace A118417

/-- `record[(n+1)*A135530(n)]` -/
def P17884761634148214702.Spec : Prop :=
  ∀ n, P17884761634148214702.a n = A118417 n

end A118417

/-! ## A118417.P785915234803481758

`A118415(n+1)+2^n`
-/

namespace A118417.P785915234803481758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118415 (n + 1) + (2 ^ n : ℤ)

end

end A118417.P785915234803481758

namespace A118417

/-- `A118415(n+1)+2^n` -/
def P785915234803481758.Spec : Prop :=
  ∀ n, P785915234803481758.a n = A118417 n

/-- Found by the tactic `unfold_references`. -/
theorem P785915234803481758.correct : P785915234803481758.Spec := by
  intro n
  simp only [A118417, Nat.add_sub_cancel, A118417.P785915234803481758.a, A118417.P9530151106302004125.a, A118415, A118415.P7682616475618556844.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118417

/-! ## A118417.P9425343903202920503

`A118414(n+1)+Δ[n²]`
-/

namespace A118417.P9425343903202920503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118414 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A118417.P9425343903202920503

namespace A118417

/-- `A118414(n+1)+Δ[n²]` -/
def P9425343903202920503.Spec : Prop :=
  ∀ n, P9425343903202920503.a n = A118417 n

/-- Found by the tactic `unfold_references`. -/
theorem P9425343903202920503.correct : P9425343903202920503.Spec := by
  intro n
  simp only [A118417, Nat.add_sub_cancel, A118417.P9425343903202920503.f1, A118417.P9425343903202920503.a, A118417.P9530151106302004125.a, A118414, A118414.P17819982263612519796.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A118417

/-! ## A118417.P12503422024749454589

`A014480(n)+A014480(n)`
-/

namespace A118417.P12503422024749454589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014480 n + A014480 n

end

end A118417.P12503422024749454589

namespace A118417

/-- `A014480(n)+A014480(n)` -/
def P12503422024749454589.Spec : Prop :=
  ∀ n, P12503422024749454589.a n = A118417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12503422024749454589.correct : P12503422024749454589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118417] [A118417.P12503422024749454589.a, A118417.P9530151106302004125.a] [A014480, A014480.P10023141099273982588.a]

end A118417

/-!
# A118421: Number of integer solutions to n = x^2 + (2y)^2 + z(z+1)/2.

The programs for A118421, there is no canonical definition to state claims against.
-/

/-! ## A118421.P16201511715023112884

`A072069(4*n+5)`
-/

namespace A118421.P16201511715023112884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072069 (4 * n + 5)

end

end A118421.P16201511715023112884

/-! ## A118421.P719898955723818924

`A080918(8*n+9)`
-/

namespace A118421.P719898955723818924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080918 (8 * n + 9)

end

end A118421.P719898955723818924

/-!
# A118422: High-water marks of A118421.

The programs for A118422, there is no canonical definition to state claims against.
-/

/-! ## A118422.P10125753369447239247

`record[A072069(2*n+5)]`
-/

namespace A118422.P10125753369447239247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072069 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118422.P10125753369447239247

/-! ## A118422.P5243524954604869443

`record[A072069(n+5)/A072078(n+1)]`
-/

namespace A118422.P5243524954604869443
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072069 (n + 5) : ℚ) / (A072078 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118422.P5243524954604869443

/-! ## A118422.P130944253022009424

`record[A072069(n+5)/A072079(n+1)]`
-/

namespace A118422.P130944253022009424
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072069 (n + 5) : ℚ) / (A072079 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118422.P130944253022009424

/-! ## A118422.P8375535685423918081

`record[A080918(8*n+9)]`
-/

namespace A118422.P8375535685423918081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080918 (8 * n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118422.P8375535685423918081

/-! ## A118422.P16032727313854398544

`record[lcm(2, A080918(A004768(n)))]`
-/

namespace A118422.P16032727313854398544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A080918 (A004768 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118422.P16032727313854398544

/-!
# A118423: Positions of high-water marks of A118421.

The programs for A118423, there is no canonical definition to state claims against.
-/

/-! ## A118423.P1410709534695312463

`∑[gcd(A070971(3*(n+1)), A071010(n+3))]`
-/

namespace A118423.P1410709534695312463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A070971 (3 * (n + 1))) (A071010 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118423.P1410709534695312463

/-!
# A118425: Number of binary sequences of length n containing exactly one subsequence 001.

The programs for A118425, the canonical program `A118425.P11488403813007551376` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118425 has offset 0).

The definition of A118425 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 467 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118425.P11488403813007551376

`∑[A006478(n)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A118425

/-- `∑[A006478(n)]` -/
def P11488403813007551376.Spec : Prop :=
  ∀ n, P11488403813007551376.a n = A118425 n

theorem P11488403813007551376.correct : P11488403813007551376.Spec := by
  intro n
  simp only [A118425]

end A118425

/-! ## A118425.P13325701390737633391

`∑[∑[A001629(abs(1-n))]]`
-/

namespace A118425.P13325701390737633391
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001629 |1 - (n : ℤ)|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P13325701390737633391

namespace A118425

/-- `∑[∑[A001629(abs(1-n))]]` -/
def P13325701390737633391.Spec : Prop :=
  ∀ n, P13325701390737633391.a n = A118425 n

end A118425

/-! ## A118425.P2215863380956810661

`∑[A001629(n-1)+a(n-1)]` with `a(0)=0`
-/

namespace A118425.P2215863380956810661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A001629 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P2215863380956810661

namespace A118425

/-- `∑[A001629(n-1)+a(n-1)]` -/
def P2215863380956810661.Spec : Prop :=
  ∀ n, P2215863380956810661.a n = A118425 n

end A118425

/-! ## A118425.P3377861124231542267

`∑[a(n-1)+a(n-2)+A000045(n)-1]` with `a(0)=0, a(1)=0`
-/

namespace A118425.P3377861124231542267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) + f1 (n - 2) + A000045 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P3377861124231542267

namespace A118425

/-- `∑[a(n-1)+a(n-2)+A000045(n)-1]` -/
def P3377861124231542267.Spec : Prop :=
  ∀ n, P3377861124231542267.a n = A118425 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3377861124231542267.correct : P3377861124231542267.Spec := by
  sequence_tactic Tactics.offset_window_closers [A118425] [A118425.P3377861124231542267.f1, A118425.P3377861124231542267.a, A118425.P11488403813007551376.f1, A118425.P11488403813007551376.a] []

end A118425

/-! ## A118425.P5112458890167126653

`∑[∑[(n-2)*A000045(n-2)-a(n-2)]]` with `a(0)=0, a(1)=0`
-/

namespace A118425.P5112458890167126653
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  ((n : ℤ) - 2) * A000045 (n - 2) - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P5112458890167126653

namespace A118425

/-- `∑[∑[(n-2)*A000045(n-2)-a(n-2)]]` -/
def P5112458890167126653.Spec : Prop :=
  ∀ n, P5112458890167126653.a n = A118425 n

end A118425

/-! ## A118425.P18248100161789193661

`A113684(n)-A001891(n)`
-/

namespace A118425.P18248100161789193661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113684 n - A001891 n

end

end A118425.P18248100161789193661

namespace A118425

/-- `A113684(n)-A001891(n)` -/
def P18248100161789193661.Spec : Prop :=
  ∀ n, P18248100161789193661.a n = A118425 n

end A118425

/-! ## A118425.P10272768364009675823

`∑[A055244(n)-A001595(n)]`
-/

namespace A118425.P10272768364009675823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055244 n - A001595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P10272768364009675823

namespace A118425

/-- `∑[A055244(n)-A001595(n)]` -/
def P10272768364009675823.Spec : Prop :=
  ∀ n, P10272768364009675823.a n = A118425 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10272768364009675823.correct : P10272768364009675823.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A118425] [A118425.P10272768364009675823.f1, A118425.P10272768364009675823.a, A118425.P11488403813007551376.f1, A118425.P11488403813007551376.a] [A001595, A001595.P7415644279485961533.a, A006478, A006478.P12481983628482939867.a, A055244, A055244.P11683237438383247767.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a]

end A118425

/-! ## A118425.P17184952710425948677

`A023610(n)-Δ[A014162(n)]`
-/

namespace A118425.P17184952710425948677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023610 n - (f1 (n + 1) - f1 n)

end

end A118425.P17184952710425948677

namespace A118425

/-- `A023610(n)-Δ[A014162(n)]` -/
def P17184952710425948677.Spec : Prop :=
  ∀ n, P17184952710425948677.a n = A118425 n

end A118425

/-! ## A118425.P5929192956760389332

`∑[∑[A001629(n)]-A001629(n)]`
-/

namespace A118425.P5929192956760389332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001629 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A001629 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P5929192956760389332

namespace A118425

/-- `∑[∑[A001629(n)]-A001629(n)]` -/
def P5929192956760389332.Spec : Prop :=
  ∀ n, P5929192956760389332.a n = A118425 n

end A118425

/-! ## A118425.P4415676649691558203

`∑[∑[A010049(n)-A000045(n)]]`
-/

namespace A118425.P4415676649691558203
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 n - A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P4415676649691558203

namespace A118425

/-- `∑[∑[A010049(n)-A000045(n)]]` -/
def P4415676649691558203.Spec : Prop :=
  ∀ n, P4415676649691558203.a n = A118425 n

end A118425

/-! ## A118425.P15198559151068525974

`∑[A055244(n)-∑[A006355(n)]]`
-/

namespace A118425.P15198559151068525974
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055244 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P15198559151068525974

namespace A118425

/-- `∑[A055244(n)-∑[A006355(n)]]` -/
def P15198559151068525974.Spec : Prop :=
  ∀ n, P15198559151068525974.a n = A118425 n

end A118425

/-! ## A118425.P6401350758309916660

`A023610(n)+∑[1-A020695(n)]`
-/

namespace A118425.P6401350758309916660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A020695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023610 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P6401350758309916660

namespace A118425

/-- `A023610(n)+∑[1-A020695(n)]` -/
def P6401350758309916660.Spec : Prop :=
  ∀ n, P6401350758309916660.a n = A118425 n

end A118425

/-! ## A118425.P5398737022872971797

`∑[∑[A208354(n)-A000045(n+1)]]`
-/

namespace A118425.P5398737022872971797
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208354 n - A000045 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P5398737022872971797

namespace A118425

/-- `∑[∑[A208354(n)-A000045(n+1)]]` -/
def P5398737022872971797.Spec : Prop :=
  ∀ n, P5398737022872971797.a n = A118425 n

end A118425

/-! ## A118425.P13691820206958404792

`∑[A029907(n+1)-∑[A000045(n+1)]]`
-/

namespace A118425.P13691820206958404792
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 (n + 1) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118425.P13691820206958404792

namespace A118425

/-- `∑[A029907(n+1)-∑[A000045(n+1)]]` -/
def P13691820206958404792.Spec : Prop :=
  ∀ n, P13691820206958404792.a n = A118425 n

end A118425

/-! ## A118425.P1641421732674318852

`∑{#}[n+1, A000071(#+1)*A000071(n-#+2)]`
-/

namespace A118425.P1641421732674318852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000071 (k + 1) * A000071 ((n : ℤ) - (k : ℤ) + 2).toNat

end

end A118425.P1641421732674318852

namespace A118425

/-- `∑{#}[n+1, A000071(#+1)*A000071(n-#+2)]` -/
def P1641421732674318852.Spec : Prop :=
  ∀ n, P1641421732674318852.a n = A118425 n

end A118425

/-! ## A118425.P10433862024675577631

`A002940(n+1)-A113684(n+1)`
-/

namespace A118425.P10433862024675577631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002940 (n + 1) - A113684 (n + 1)

end

end A118425.P10433862024675577631

namespace A118425

/-- `A002940(n+1)-A113684(n+1)` -/
def P10433862024675577631.Spec : Prop :=
  ∀ n, P10433862024675577631.a n = A118425 n

end A118425

/-! ## A118425.P11501881924795695291

`A001629(n+1)+A014286(n+1)-A113684(n+1)`
-/

namespace A118425.P11501881924795695291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001629 (n + 1) + (A014286 (n + 1) - A113684 (n + 1))

end

end A118425.P11501881924795695291

namespace A118425

/-- `A001629(n+1)+A014286(n+1)-A113684(n+1)` -/
def P11501881924795695291.Spec : Prop :=
  ∀ n, P11501881924795695291.a n = A118425 n

end A118425

/-! ## A118425.P6377933760833678835

`(∑[A178523(n)]-A178523(n))/2`
-/

namespace A118425.P6377933760833678835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178523 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - A178523 n : ℤ) : ℚ) / 2

end

end A118425.P6377933760833678835

namespace A118425

/-- `(∑[A178523(n)]-A178523(n))/2` -/
def P6377933760833678835.Spec : Prop :=
  ∀ n, P6377933760833678835.a n = (A118425 n : ℚ)

end A118425

/-!
# A118430: Number of binary sequences of length n containing exactly one subsequence 010.

The programs for A118430, the canonical program `A118430.P1656725586426241276` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118430 has offset 0).

The definition of A118430 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 399 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118430.P4986665048506815574

`∑[A136444(n)]`
-/

namespace A118430.P4986665048506815574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118430.P4986665048506815574

namespace A118430

/-- `∑[A136444(n)]` -/
def P4986665048506815574.Spec : Prop :=
  ∀ n, P4986665048506815574.a n = A118430 n

end A118430

/-! ## A118430.P5840627505500464022

`∑{#}[n, A136444(n-#)]`
-/

namespace A118430.P5840627505500464022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A136444 (n - k)

end

end A118430.P5840627505500464022

namespace A118430

/-- `∑{#}[n, A136444(n-#)]` -/
def P5840627505500464022.Spec : Prop :=
  ∀ n, P5840627505500464022.a n = A118430 n

end A118430

/-! ## A118430.P8143104711453186810

`A136444(n)+a(A023443(n))` with `a(0)=0`
-/

namespace A118430.P8143104711453186810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A136444 n + a (A023443 n).toNat

end

end A118430.P8143104711453186810

namespace A118430

/-- `A136444(n)+a(A023443(n))` -/
def P8143104711453186810.Spec : Prop :=
  ∀ n, P8143104711453186810.a n = A118430 n

end A118430

/-! ## A118430.P11534606000499669958

`A079662(n+1)-record[A124745(n)]`
-/

namespace A118430.P11534606000499669958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124745 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079662 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118430.P11534606000499669958

namespace A118430

/-- `A079662(n+1)-record[A124745(n)]` -/
def P11534606000499669958.Spec : Prop :=
  ∀ n, P11534606000499669958.a n = A118430 n

end A118430

/-! ## A118430.P10469161299105560744

`A079662(1+n)-A005314(n+1)`
-/

namespace A118430.P10469161299105560744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079662 (1 + n) - A005314 (n + 1)

end

end A118430.P10469161299105560744

namespace A118430

/-- `A079662(1+n)-A005314(n+1)` -/
def P10469161299105560744.Spec : Prop :=
  ∀ n, P10469161299105560744.a n = A118430 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10469161299105560744.correct : P10469161299105560744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118430] [A118430.P10469161299105560744.a, A118430.P1656725586426241276.a] [A005314, A005314.P13927224431633830111.a, A079662, A079662.P8062691922964598358.a, A134816, A134816.P8825365697420007670.a, A228364, A228364.P514550158594810868.a]

end A118430

/-! ## A118430.P12136439080719126833

`∑[A275443(n)+Δ[A275443(n)/2]]`
-/

namespace A118430.P12136439080719126833
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275443 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275443 n : ℚ) + (f2 (n + 1) - f2 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118430.P12136439080719126833

namespace A118430

/-- `∑[A275443(n)+Δ[A275443(n)/2]]` -/
def P12136439080719126833.Spec : Prop :=
  ∀ n, P12136439080719126833.a n = (A118430 n : ℚ)

end A118430

/-! ## A118430.P16339130113388149074

`A391962(n)-A079662(n+1)`
-/

namespace A118430.P16339130113388149074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391962 n - A079662 (n + 1)

end

end A118430.P16339130113388149074

namespace A118430

/-- `A391962(n)-A079662(n+1)` -/
def P16339130113388149074.Spec : Prop :=
  ∀ n, P16339130113388149074.a n = A118430 n

end A118430

/-! ## A118430.P10398967160278168149

`Δ[A136444(n+2)]-A005314(n+1)`
-/

namespace A118430.P10398967160278168149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136444 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A005314 (n + 1)

end

end A118430.P10398967160278168149

namespace A118430

/-- `Δ[A136444(n+2)]-A005314(n+1)` -/
def P10398967160278168149.Spec : Prop :=
  ∀ n, P10398967160278168149.a n = A118430 n

end A118430

/-! ## A118430.P11039208058762847525

`Δ[A136444(n+2)-A005251(n+3)]`
-/

namespace A118430.P11039208058762847525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136444 (n + 2) - A005251 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118430.P11039208058762847525

namespace A118430

/-- `Δ[A136444(n+2)-A005251(n+3)]` -/
def P11039208058762847525.Spec : Prop :=
  ∀ n, P11039208058762847525.a n = A118430 n

end A118430

/-! ## A118430.P4824710013032913752

`Δ[A136444(n+2)]-A000931(2*(n+3))`
-/

namespace A118430.P4824710013032913752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136444 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000931 (2 * (n + 3))

end

end A118430.P4824710013032913752

namespace A118430

/-- `Δ[A136444(n+2)]-A000931(2*(n+3))` -/
def P4824710013032913752.Spec : Prop :=
  ∀ n, P4824710013032913752.a n = A118430 n

end A118430

/-! ## A118430.P104535588187928765

`(A228577(2*n+1)-A134816(2*(n+1)))/2`
-/

namespace A118430.P104535588187928765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228577 (2 * n + 1) - A134816 (2 * (n + 1)) : ℚ) / 2

end

end A118430.P104535588187928765

namespace A118430

/-- `(A228577(2*n+1)-A134816(2*(n+1)))/2` -/
def P104535588187928765.Spec : Prop :=
  ∀ n, P104535588187928765.a n = (A118430 n : ℚ)

end A118430

/-! ## A118430.P3777208514406359209

`A259966(n)-(A136444(n+1)+A136444(n+1))`
-/

namespace A118430.P3777208514406359209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259966 n - (A136444 (n + 1) + A136444 (n + 1))

end

end A118430.P3777208514406359209

namespace A118430

/-- `A259966(n)-(A136444(n+1)+A136444(n+1))` -/
def P3777208514406359209.Spec : Prop :=
  ∀ n, P3777208514406359209.a n = A118430 n

end A118430

/-! ## A118430.P1656725586426241276

`n*A134816(2*(n+1))-A228364(2*n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A118430

/-- `n*A134816(2*(n+1))-A228364(2*n+1)` -/
def P1656725586426241276.Spec : Prop :=
  ∀ n, P1656725586426241276.a n = A118430 n

theorem P1656725586426241276.correct : P1656725586426241276.Spec := by
  intro n
  simp only [A118430]

end A118430

/-!
# A118431: Numerator of sum of reciprocals of first n 5-simplex numbers A000389.

The programs for A118431, there is no canonical definition to state claims against.
-/

/-! ## A118431.P15496967836347194273

`A299149(C(C(n+5, 4)-1, A124766(2*n)))`
-/

namespace A118431.P15496967836347194273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299149 (Nat.choose ((Nat.choose (n + 5) 4 : ℤ) - 1).toNat (A124766 (2 * n)).toNat)

end

end A118431.P15496967836347194273

/-! ## A118431.P9425869986165486135

`A000265(A063258(n)*A248137(3*n+1))`
-/

namespace A118431.P9425869986165486135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A063258 n * A248137 (3 * n + 1)).toNat

end

end A118431.P9425869986165486135

/-! ## A118431.P3150515627475604971

`A106609(A063258(n)*A174109(n))`
-/

namespace A118431.P3150515627475604971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106609 (A063258 n * A174109 n).toNat

end

end A118431.P3150515627475604971

/-!
# A118432: Denominator of sum of reciprocals of first n 5-simplex numbers A000389.

The programs for A118432, there is no canonical definition to state claims against.
-/

/-! ## A118432.P13158984715861597724

`A340512(A234042(n+1))`
-/

namespace A118432.P13158984715861597724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340512 (A234042 (n + 1)).toNat

end

end A118432.P13158984715861597724

/-! ## A118432.P16632877737051143318

`A234042(n+1)*A348001(A180036(n))`
-/

namespace A118432.P16632877737051143318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234042 (n + 1) * A348001 (A180036 n).toNat

end

end A118432.P16632877737051143318

/-!
# A118433: Self-inverse triangle H, read by rows; a nontrivial matrix square-root of identity: H^2 = I, where H(n,k) = C(n,k)*(-1)^(floor((n+1)/2) - floor(k/2) + n - k) for n >= k >= 0.

The programs for A118433, the canonical program `A118433.P14242427755727928732` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118433 has offset 0).

The definition of A118433 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118433.P14242427755727928732

`C(row(n), col(n))*(-1)^(floor((row(n)+1)/2)-floor(col(n)/2)+row(n)-col(n))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118433

/-- `C(row(n), col(n))*(-1)^(floor((row(n)+1)/2)-floor(col(n)/2)+row(n)-col(n))` -/
def P14242427755727928732.Spec : Prop :=
  ∀ n, P14242427755727928732.a n = (A118433 n : ℚ)

end A118433

/-! ## A118433.P176904068300865403

`A014451(A003986(n))*A108086(n)`
-/

namespace A118433.P176904068300865403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014451 (A003986 n).toNat * A108086 n

end

end A118433.P176904068300865403

namespace A118433

/-- `A014451(A003986(n))*A108086(n)` -/
def P176904068300865403.Spec : Prop :=
  ∀ n, P176904068300865403.a n = A118433 n

end A118433

/-! ## A118433.P8690601906599580663

`A007318(n)*A062157(A130266(n))`
-/

namespace A118433.P8690601906599580663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A062157 (A130266 n).toNat

end

end A118433.P8690601906599580663

namespace A118433

/-- `A007318(n)*A062157(A130266(n))` -/
def P8690601906599580663.Spec : Prop :=
  ∀ n, P8690601906599580663.a n = A118433 n

end A118433

/-! ## A118433.P13785508538336430567

`A033999(A059036(n))*A108086(n)`
-/

namespace A118433.P13785508538336430567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A059036 n).toNat * A108086 n

end

end A118433.P13785508538336430567

namespace A118433

/-- `A033999(A059036(n))*A108086(n)` -/
def P13785508538336430567.Spec : Prop :=
  ∀ n, P13785508538336430567.a n = A118433 n

end A118433

/-! ## A118433.P8271511226250880003

`A014451(A080099(n))*A117440(n)`
-/

namespace A118433.P8271511226250880003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014451 (A080099 n).toNat * A117440 n

end

end A118433.P8271511226250880003

namespace A118433

/-- `A014451(A080099(n))*A117440(n)` -/
def P8271511226250880003.Spec : Prop :=
  ∀ n, P8271511226250880003.a n = A118433 n

end A118433

/-! ## A118433.P6954889874394888756

`A033999(A073254(n))*A108086(n)`
-/

namespace A118433.P6954889874394888756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A073254 n).toNat * A108086 n

end

end A118433.P6954889874394888756

namespace A118433

/-- `A033999(A073254(n))*A108086(n)` -/
def P6954889874394888756.Spec : Prop :=
  ∀ n, P6954889874394888756.a n = A118433 n

end A118433

/-! ## A118433.P569108615066256498

`A007318(n)*A014451(A332104(n))`
-/

namespace A118433.P569108615066256498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A014451 (A332104 n).toNat

end

end A118433.P569108615066256498

namespace A118433

/-- `A007318(n)*A014451(A332104(n))` -/
def P569108615066256498.Spec : Prop :=
  ∀ n, P569108615066256498.a n = A118433 n

end A118433

/-! ## A118433.P16125728497680079002

`sqrt(A008459(n))*A062157(A130266(n))`
-/

namespace A118433.P16125728497680079002
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A062157 (A130266 n).toNat : ℝ)

end

end A118433.P16125728497680079002

namespace A118433

/-- `sqrt(A008459(n))*A062157(A130266(n))` -/
def P16125728497680079002.Spec : Prop :=
  ∀ n, P16125728497680079002.a n = (A118433 n : ℝ)

end A118433

/-! ## A118433.P12777957577619710139

`sqrt(A008459(n))*A014955(A332104(n))`
-/

namespace A118433.P12777957577619710139
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A014955 (A332104 n).toNat : ℝ)

end

end A118433.P12777957577619710139

namespace A118433

/-- `sqrt(A008459(n))*A014955(A332104(n))` -/
def P12777957577619710139.Spec : Prop :=
  ∀ n, P12777957577619710139.a n = (A118433 n : ℝ)

end A118433

/-! ## A118433.P10116011144119703698

`A007318(n)*A062157(A049777(n+1))`
-/

namespace A118433.P10116011144119703698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A062157 (A049777 (n + 1)).toNat

end

end A118433.P10116011144119703698

namespace A118433

/-- `A007318(n)*A062157(A049777(n+1))` -/
def P10116011144119703698.Spec : Prop :=
  ∀ n, P10116011144119703698.a n = A118433 n

end A118433

/-!
# A118434: Row sums of self-inverse triangle A118433.

The programs for A118434, the canonical program `A118434.P10248743878990152003` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118434 has offset 0).

The definition of A118434 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118434.P10248743878990152003

`ogf((1+2x^2+4x^3)/(1+4x^4))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118434

/-- `ogf((1+2x^2+4x^3)/(1+4x^4))` -/
def P10248743878990152003.Spec : Prop :=
  ∀ n, P10248743878990152003.a n = A118434 n

theorem P10248743878990152003.correct : P10248743878990152003.Spec := by
  intro n
  simp only [A118434]

end A118434

/-! ## A118434.P14249828286649860411

`-(4*a(n-4))` with `a(0)=1, a(1)=0, a(2)=2, a(3)=4`
-/

namespace A118434.P14249828286649860411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 4] fun n a =>
  -(4 * a (n - 4))

end

end A118434.P14249828286649860411

namespace A118434

/-- `-(4*a(n-4))` -/
def P14249828286649860411.Spec : Prop :=
  ∀ n, P14249828286649860411.a n = A118434 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14249828286649860411.correct : P14249828286649860411.Spec := by
  sequence_tactic Tactics.keepers_merged [A118434] [A118434.P14249828286649860411.a, A118434.P10248743878990152003.a] []

end A118434

/-! ## A118434.P17324269324673171670

`a(n-4)-5*a(n-4)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=4`
-/

namespace A118434.P17324269324673171670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 4] fun n a =>
  a (n - 4) - 5 * a (n - 4)

end

end A118434.P17324269324673171670

namespace A118434

/-- `a(n-4)-5*a(n-4)` -/
def P17324269324673171670.Spec : Prop :=
  ∀ n, P17324269324673171670.a n = A118434 n

/-- Found by the tactic `generating_function`. -/
theorem P17324269324673171670.correct : P17324269324673171670.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118434, Nat.add_sub_cancel, A118434.P17324269324673171670.a, A118434.P10248743878990152003.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118434

/-! ## A118434.P9316327421255922042

`(and(2, n+2)-1)*Δ[A099087(n)]`
-/

namespace A118434.P9316327421255922042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 2 (n + 2) : ℤ) - 1) * (f1 (n + 1) - f1 n)

end

end A118434.P9316327421255922042

namespace A118434

/-- `(and(2, n+2)-1)*Δ[A099087(n)]` -/
def P9316327421255922042.Spec : Prop :=
  ∀ n, P9316327421255922042.a n = A118434 n

end A118434

/-! ## A118434.P6569631385950705302

`A009545(n)+A009116(n)`
-/

namespace A118434.P6569631385950705302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009545 n + A009116 n

end

end A118434.P6569631385950705302

namespace A118434

/-- `A009545(n)+A009116(n)` -/
def P6569631385950705302.Spec : Prop :=
  ∀ n, P6569631385950705302.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6569631385950705302.correct : P6569631385950705302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P6569631385950705302.a, A118434.P10248743878990152003.a] [A009116, A009116.P721434042884447878.a, A009545, A009545.P3649878572304201088.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-! ## A118434.P339099907310504172

`A009116(n)-Δ[A146559(n)]`
-/

namespace A118434.P339099907310504172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 n - (f1 (n + 1) - f1 n)

end

end A118434.P339099907310504172

namespace A118434

/-- `A009116(n)-Δ[A146559(n)]` -/
def P339099907310504172.Spec : Prop :=
  ∀ n, P339099907310504172.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P339099907310504172.correct : P339099907310504172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P339099907310504172.f1, A118434.P339099907310504172.a, A118434.P10248743878990152003.a] [A009116, A009116.P721434042884447878.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-! ## A118434.P4619840102434478159

`A146559(n+1)*A057077(n)`
-/

namespace A118434.P4619840102434478159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146559 (n + 1) * A057077 n

end

end A118434.P4619840102434478159

namespace A118434

/-- `A146559(n+1)*A057077(n)` -/
def P4619840102434478159.Spec : Prop :=
  ∀ n, P4619840102434478159.a n = A118434 n

end A118434

/-! ## A118434.P2638795860227668721

`A009116(A219977(n+1)+n+1)`
-/

namespace A118434.P2638795860227668721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 (A219977 (n + 1) + (n + 1 : ℤ)).toNat

end

end A118434.P2638795860227668721

namespace A118434

/-- `A009116(A219977(n+1)+n+1)` -/
def P2638795860227668721.Spec : Prop :=
  ∀ n, P2638795860227668721.a n = A118434 n

end A118434

/-! ## A118434.P3356218713740708398

`A009116(n+1)*A057077(n+3)`
-/

namespace A118434.P3356218713740708398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 (n + 1) * A057077 (n + 3)

end

end A118434.P3356218713740708398

namespace A118434

/-- `A009116(n+1)*A057077(n+3)` -/
def P3356218713740708398.Spec : Prop :=
  ∀ n, P3356218713740708398.a n = A118434 n

end A118434

/-! ## A118434.P11209455369061266762

`A075553(2*n+1)*A146559(n+1)`
-/

namespace A118434.P11209455369061266762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075553 (2 * n + 1) * A146559 (n + 1)

end

end A118434.P11209455369061266762

namespace A118434

/-- `A075553(2*n+1)*A146559(n+1)` -/
def P11209455369061266762.Spec : Prop :=
  ∀ n, P11209455369061266762.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11209455369061266762.correct : P11209455369061266762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P11209455369061266762.a, A118434.P10248743878990152003.a] [A075553, A075553.P1697496914360159627.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-! ## A118434.P1295319479141944091

`2*A099087(A052928(n))-A099087(n)`
-/

namespace A118434.P1295319479141944091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A099087 (A052928 n).toNat - A099087 n

end

end A118434.P1295319479141944091

namespace A118434

/-- `2*A099087(A052928(n))-A099087(n)` -/
def P1295319479141944091.Spec : Prop :=
  ∀ n, P1295319479141944091.a n = A118434 n

end A118434

/-! ## A118434.P10994308815154942840

`(A146559(n)-A009545(n))*A057077(n)`
-/

namespace A118434.P10994308815154942840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A146559 n - A009545 n) * A057077 n

end

end A118434.P10994308815154942840

namespace A118434

/-- `(A146559(n)-A009545(n))*A057077(n)` -/
def P10994308815154942840.Spec : Prop :=
  ∀ n, P10994308815154942840.a n = A118434 n

end A118434

/-! ## A118434.P2157447434350331395

`A099087(n)-A010673(n)*A146559(n)`
-/

namespace A118434.P2157447434350331395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099087 n - A010673 n * A146559 n

end

end A118434.P2157447434350331395

namespace A118434

/-- `A099087(n)-A010673(n)*A146559(n)` -/
def P2157447434350331395.Spec : Prop :=
  ∀ n, P2157447434350331395.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2157447434350331395.correct : P2157447434350331395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P2157447434350331395.a, A118434.P10248743878990152003.a] [A010673, A010673.P315411129155871031.a, A099087, A099087.P2365621033626007359.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-! ## A118434.P8376869361546089569

`A009116(n)+A146559(n)-A146559(n+1)`
-/

namespace A118434.P8376869361546089569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009116 n + (A146559 n - A146559 (n + 1))

end

end A118434.P8376869361546089569

namespace A118434

/-- `A009116(n)+A146559(n)-A146559(n+1)` -/
def P8376869361546089569.Spec : Prop :=
  ∀ n, P8376869361546089569.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8376869361546089569.correct : P8376869361546089569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P8376869361546089569.a, A118434.P10248743878990152003.a] [A009116, A009116.P721434042884447878.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-! ## A118434.P8655668229399141210

`A099087(n)-A000035(n)*A099087(n+1)`
-/

namespace A118434.P8655668229399141210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099087 n - A000035 n * A099087 (n + 1)

end

end A118434.P8655668229399141210

namespace A118434

/-- `A099087(n)-A000035(n)*A099087(n+1)` -/
def P8655668229399141210.Spec : Prop :=
  ∀ n, P8655668229399141210.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8655668229399141210.correct : P8655668229399141210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P8655668229399141210.a, A118434.P10248743878990152003.a] [A000035, A000035.P2023072528413494694.a, A099087, A099087.P2365621033626007359.a]

end A118434

/-! ## A118434.P17755712603448670464

`(A099087(n+1)-A099087(n))*A057077(n)`
-/

namespace A118434.P17755712603448670464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A099087 (n + 1) - A099087 n) * A057077 n

end

end A118434.P17755712603448670464

namespace A118434

/-- `(A099087(n+1)-A099087(n))*A057077(n)` -/
def P17755712603448670464.Spec : Prop :=
  ∀ n, P17755712603448670464.a n = A118434 n

end A118434

/-! ## A118434.P15421198422252817294

`(A101455(n+1)+A101455(n))*A146559(n+1)`
-/

namespace A118434.P15421198422252817294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A101455 (n + 1) + A101455 n) * A146559 (n + 1)

end

end A118434.P15421198422252817294

namespace A118434

/-- `(A101455(n+1)+A101455(n))*A146559(n+1)` -/
def P15421198422252817294.Spec : Prop :=
  ∀ n, P15421198422252817294.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15421198422252817294.correct : P15421198422252817294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P15421198422252817294.a, A118434.P10248743878990152003.a] [A101455, A101455.P5149011412417872844.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-! ## A118434.P13374413857419634951

`(A056594(n)-A056594(n+1))*A146559(n+1)`
-/

namespace A118434.P13374413857419634951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056594 n - A056594 (n + 1)) * A146559 (n + 1)

end

end A118434.P13374413857419634951

namespace A118434

/-- `(A056594(n)-A056594(n+1))*A146559(n+1)` -/
def P13374413857419634951.Spec : Prop :=
  ∀ n, P13374413857419634951.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13374413857419634951.correct : P13374413857419634951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P13374413857419634951.a, A118434.P10248743878990152003.a] [A056594, A056594.P16236062631889685808.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-! ## A118434.P9788016758273586497

`A010673(n+1)*A146559(n)-A146559(n+1)`
-/

namespace A118434.P9788016758273586497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 (n + 1) * A146559 n - A146559 (n + 1)

end

end A118434.P9788016758273586497

namespace A118434

/-- `A010673(n+1)*A146559(n)-A146559(n+1)` -/
def P9788016758273586497.Spec : Prop :=
  ∀ n, P9788016758273586497.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9788016758273586497.correct : P9788016758273586497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P9788016758273586497.a, A118434.P10248743878990152003.a] [A010673, A010673.P315411129155871031.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-! ## A118434.P3340912803525349173

`A084099(n+1)*A146559(n)-A146559(n+1)`
-/

namespace A118434.P3340912803525349173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084099 (n + 1) * A146559 n - A146559 (n + 1)

end

end A118434.P3340912803525349173

namespace A118434

/-- `A084099(n+1)*A146559(n)-A146559(n+1)` -/
def P3340912803525349173.Spec : Prop :=
  ∀ n, P3340912803525349173.a n = A118434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3340912803525349173.correct : P3340912803525349173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118434] [A118434.P3340912803525349173.a, A118434.P10248743878990152003.a] [A084099, A084099.P11286755585527120616.a, A146559, A146559.P10823798363315330489.a]

end A118434

/-!
# A118436: Column 0 of triangle A118435.

The programs for A118436, the canonical program `A118436.P14112605817159605748` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118436 has offset 0).

The definition of A118436 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118436.P14112605817159605748

`ogf((1+x+2x^2-6x^3+29x^4+5x^5)/(1+5x^2+19x^4-25x^6))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118436

/-- `ogf((1+x+2x^2-6x^3+29x^4+5x^5)/(1+5x^2+19x^4-25x^6))` -/
def P14112605817159605748.Spec : Prop :=
  ∀ n, P14112605817159605748.a n = A118436 n

theorem P14112605817159605748.correct : P14112605817159605748.Spec := by
  intro n
  simp only [A118436]

end A118436

/-! ## A118436.P11470931041363998921

`(-1)^n+1-A118439(n)`
-/

namespace A118436.P11470931041363998921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n + (1 - A118439 n)

end

end A118436.P11470931041363998921

namespace A118436

/-- `(-1)^n+1-A118439(n)` -/
def P11470931041363998921.Spec : Prop :=
  ∀ n, P11470931041363998921.a n = A118436 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11470931041363998921.correct : P11470931041363998921.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118436, Nat.add_sub_cancel, A118436.P11470931041363998921.a, A118436.P14112605817159605748.a, A118439, A118439.P18071443580478423884.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 2, -6, 29, 5] [1, 0, 5, 0, 19, 0, -25] [1] [1, 0, 5, 0, 19, 0, -25] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 10, 6, 21, -5] [1, 0, 5, 0, 19, 0, -25] [1] [1, 0, 5, 0, 19, 0, -25] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A118436

/-! ## A118436.P15272664823234363716

`A010673(n+1)-A118439(n)`
-/

namespace A118436.P15272664823234363716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 (n + 1) - A118439 n

end

end A118436.P15272664823234363716

namespace A118436

/-- `A010673(n+1)-A118439(n)` -/
def P15272664823234363716.Spec : Prop :=
  ∀ n, P15272664823234363716.a n = A118436 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15272664823234363716.correct : P15272664823234363716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118436] [A118436.P15272664823234363716.a, A118436.P14112605817159605748.a] [A010673, A010673.P315411129155871031.a, A118439, A118439.P18071443580478423884.a]

end A118436

/-! ## A118436.P2205342202641492148

`A033999(n)-A118439(n)+1`
-/

namespace A118436.P2205342202641492148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n - A118439 n + 1

end

end A118436.P2205342202641492148

namespace A118436

/-- `A033999(n)-A118439(n)+1` -/
def P2205342202641492148.Spec : Prop :=
  ∀ n, P2205342202641492148.a n = A118436 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2205342202641492148.correct : P2205342202641492148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118436, Nat.add_sub_cancel, A118436.P2205342202641492148.a, A118436.P14112605817159605748.a, A033999, A033999.P17703899380244199787.a, A118439, A118439.P18071443580478423884.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 2, -6, 29, 5] [1, 0, 5, 0, 19, 0, -25] [1] [1, 0, 5, 0, 19, 0, -25] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 10, 6, 21, -5] [1, 0, 5, 0, 19, 0, -25] [1] [1, 0, 5, 0, 19, 0, -25] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A118436

/-! ## A118436.P12064799393695640072

`2-A010673(n)-A118439(n)`
-/

namespace A118436.P12064799393695640072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A010673 n - A118439 n

end

end A118436.P12064799393695640072

namespace A118436

/-- `2-A010673(n)-A118439(n)` -/
def P12064799393695640072.Spec : Prop :=
  ∀ n, P12064799393695640072.a n = A118436 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12064799393695640072.correct : P12064799393695640072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118436] [A118436.P12064799393695640072.a, A118436.P14112605817159605748.a] [A010673, A010673.P315411129155871031.a, A118439, A118439.P18071443580478423884.a]

end A118436

/-! ## A118436.P11800653906466357256

`1-A118439(n)+A004442(n)-n`
-/

namespace A118436.P11800653906466357256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A118439 n + (A004442 n - (n : ℤ))

end

end A118436.P11800653906466357256

namespace A118436

/-- `1-A118439(n)+A004442(n)-n` -/
def P11800653906466357256.Spec : Prop :=
  ∀ n, P11800653906466357256.a n = A118436 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11800653906466357256.correct : P11800653906466357256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118436, Nat.add_sub_cancel, A118436.P11800653906466357256.a, A118436.P14112605817159605748.a, A004442, A004442.P2439415777187857398.a, A118439, A118439.P18071443580478423884.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 2, -6, 29, 5] [1, 0, 5, 0, 19, 0, -25] [1] [1, 0, 5, 0, 19, 0, -25] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 10, 6, 21, -5] [1, 0, 5, 0, 19, 0, -25] [1] [1, 0, 5, 0, 19, 0, -25] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A118436

/-! ## A118436.P4710100812079694719

`xor(1, A033999(n²)-A118439(n))`
-/

namespace A118436.P4710100812079694719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A033999 (n ^ 2) - A118439 n)

end

end A118436.P4710100812079694719

namespace A118436

/-- `xor(1, A033999(n²)-A118439(n))` -/
def P4710100812079694719.Spec : Prop :=
  ∀ n, P4710100812079694719.a n = A118436 n

end A118436

/-!
# A118437: Row sums of triangle A118435.

The programs for A118437, the canonical program `A118437.P8888703925118900954` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118437 has offset 0).

The definition of A118437 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118437.P8888703925118900954

`ogf((1+8x^3-32x^5+384x^6-256x^7)/(1-2x+4x^2-8x^3+64x^4-128x^5+256x^6-512x^7))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118437

/-- `ogf((1+8x^3-32x^5+384x^6-256x^7)/(1-2x+4x^2-8x^3+64x^4-128x^5+256x^6-512x^7))` -/
def P8888703925118900954.Spec : Prop :=
  ∀ n, P8888703925118900954.a n = A118437 n

theorem P8888703925118900954.correct : P8888703925118900954.Spec := by
  intro n
  simp only [A118437]

end A118437

/-! ## A118437.P850334267504329632

`A255047(n)+1-A118440(n)`
-/

namespace A118437.P850334267504329632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + (1 - A118440 n)

end

end A118437.P850334267504329632

namespace A118437

/-- `A255047(n)+1-A118440(n)` -/
def P850334267504329632.Spec : Prop :=
  ∀ n, P850334267504329632.a n = A118437 n

/-- Found by the tactic `common_recurrence`. -/
theorem P850334267504329632.correct : P850334267504329632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118437, Nat.add_sub_cancel, A118437.P850334267504329632.a, A118437.P8888703925118900954.a, A118440, A118440.P10326422793793765247.a, A255047, A255047.P15151361186674472798.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, 0, 0, 8, 0, -32, 384, -256] [1, -2, 4, -8, 64, -128, 256, -512] [1, -3, 2] [1, -5, 12, -24, 96, -336, 768, -1536, 2048, -1024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -2, 2] [1, -3, 2] [1, -2, 4, -8, 64, -128, 256, -512] [1, -5, 12, -24, 96, -336, 768, -1536, 2048, -1024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -2, 8, -16, 128, -96, 128, -256] [1, -2, 4, -8, 64, -128, 256, -512] [1, -3, 2] [1, -5, 12, -24, 96, -336, 768, -1536, 2048, -1024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A118437

/-! ## A118437.P5722355289544319425

`2*A011782(n)-A118440(n)`
-/

namespace A118437.P5722355289544319425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011782 n - A118440 n

end

end A118437.P5722355289544319425

namespace A118437

/-- `2*A011782(n)-A118440(n)` -/
def P5722355289544319425.Spec : Prop :=
  ∀ n, P5722355289544319425.a n = A118437 n

end A118437

/-! ## A118437.P11510146502859282244

`lcm(2, A000079(n))-A118440(n)`
-/

namespace A118437.P11510146502859282244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A000079 n) : ℤ) - A118440 n

end

end A118437.P11510146502859282244

namespace A118437

/-- `lcm(2, A000079(n))-A118440(n)` -/
def P11510146502859282244.Spec : Prop :=
  ∀ n, P11510146502859282244.a n = A118437 n

end A118437

/-! ## A118437.P10271981606201767913

`A000079(n)-A118440(A028310(n))`
-/

namespace A118437.P10271981606201767913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A118440 (A028310 n).toNat

end

end A118437.P10271981606201767913

namespace A118437

/-- `A000079(n)-A118440(A028310(n))` -/
def P10271981606201767913.Spec : Prop :=
  ∀ n, P10271981606201767913.a n = A118437 n

end A118437

/-! ## A118437.P8878720531242856838

`A171449(A028310(n))-A118440(n)`
-/

namespace A118437.P8878720531242856838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171449 (A028310 n).toNat - A118440 n

end

end A118437.P8878720531242856838

namespace A118437

/-- `A171449(A028310(n))-A118440(n)` -/
def P8878720531242856838.Spec : Prop :=
  ∀ n, P8878720531242856838.a n = A118437 n

end A118437

/-! ## A118437.P16823614594775824735

`Δ[A000918(n)]-A118440(A028310(n))`
-/

namespace A118437.P16823614594775824735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A118440 (A028310 n).toNat

end

end A118437.P16823614594775824735

namespace A118437

/-- `Δ[A000918(n)]-A118440(A028310(n))` -/
def P16823614594775824735.Spec : Prop :=
  ∀ n, P16823614594775824735.a n = A118437 n

end A118437

/-! ## A118437.P6529386218719958305

`Δ[A062709(n)]-A118440(A028310(n))`
-/

namespace A118437.P6529386218719958305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A118440 (A028310 n).toNat

end

end A118437.P6529386218719958305

namespace A118437

/-- `Δ[A062709(n)]-A118440(A028310(n))` -/
def P6529386218719958305.Spec : Prop :=
  ∀ n, P6529386218719958305.a n = A118437 n

end A118437

/-!
# A118438: Triangle T, read by rows, equal to the matrix product T = H*C*H, where H is the self-inverse triangle A118433 and C is Pascal's triangle.

The programs for A118438, there is no canonical definition to state claims against.
-/

/-! ## A118438.P4798451682614087949

`A005843(A119467(n))-A118435(n)`
-/

namespace A118438.P4798451682614087949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A119467 n).toNat - A118435 n

end

end A118438.P4798451682614087949

/-!
# A118439: Column 0 of triangle A118438.

The programs for A118439, the canonical program `A118439.P18071443580478423884` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118439 has offset 0).

The definition of A118439 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118439.P18071443580478423884

`ogf((1-x+10x^2+6x^3+21x^4-5x^5)/(1+5x^2+19x^4-25x^6))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118439

/-- `ogf((1-x+10x^2+6x^3+21x^4-5x^5)/(1+5x^2+19x^4-25x^6))` -/
def P18071443580478423884.Spec : Prop :=
  ∀ n, P18071443580478423884.a n = A118439 n

theorem P18071443580478423884.correct : P18071443580478423884.Spec := by
  intro n
  simp only [A118439]

end A118439

/-! ## A118439.P709069680577350944

`and(2, n²-1)-A118436(n)`
-/

namespace A118439.P709069680577350944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 ((n ^ 2 : ℤ) - 1) - A118436 n

end

end A118439.P709069680577350944

namespace A118439

/-- `and(2, n²-1)-A118436(n)` -/
def P709069680577350944.Spec : Prop :=
  ∀ n, P709069680577350944.a n = A118439 n

end A118439

/-! ## A118439.P18099680281300266582

`A010673(1+n)-A118436(n)`
-/

namespace A118439.P18099680281300266582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 (1 + n) - A118436 n

end

end A118439.P18099680281300266582

namespace A118439

/-- `A010673(1+n)-A118436(n)` -/
def P18099680281300266582.Spec : Prop :=
  ∀ n, P18099680281300266582.a n = A118439 n

end A118439

/-! ## A118439.P7012519002990130147

`A033999(n)+1-A118436(n)`
-/

namespace A118439.P7012519002990130147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + (1 - A118436 n)

end

end A118439.P7012519002990130147

namespace A118439

/-- `A033999(n)+1-A118436(n)` -/
def P7012519002990130147.Spec : Prop :=
  ∀ n, P7012519002990130147.a n = A118439 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7012519002990130147.correct : P7012519002990130147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118439, Nat.add_sub_cancel, A118439.P7012519002990130147.a, A118439.P18071443580478423884.a, A033999, A033999.P17703899380244199787.a, A118436, A118436.P14112605817159605748.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 10, 6, 21, -5] [1, 0, 5, 0, 19, 0, -25] [1] [1, 0, 5, 0, 19, 0, -25] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 2, -6, 29, 5] [1, 0, 5, 0, 19, 0, -25] [1] [1, 0, 5, 0, 19, 0, -25] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A118439

/-! ## A118439.P18311961199427801163

`2-A010673(n)-A118436(n)`
-/

namespace A118439.P18311961199427801163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A010673 n - A118436 n

end

end A118439.P18311961199427801163

namespace A118439

/-- `2-A010673(n)-A118436(n)` -/
def P18311961199427801163.Spec : Prop :=
  ∀ n, P18311961199427801163.a n = A118439 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18311961199427801163.correct : P18311961199427801163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118439] [A118439.P18311961199427801163.a, A118439.P18071443580478423884.a] [A010673, A010673.P315411129155871031.a, A118436, A118436.P14112605817159605748.a]

end A118439

/-! ## A118439.P15042135158489642559

`A000122(∑[A008619(n)])-A118436(n)`
-/

namespace A118439.P15042135158489642559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A118436 n

end

end A118439.P15042135158489642559

namespace A118439

/-- `A000122(∑[A008619(n)])-A118436(n)` -/
def P15042135158489642559.Spec : Prop :=
  ∀ n, P15042135158489642559.a n = A118439 n

end A118439

/-!
# A118440: Row sums of triangle A118438.

The programs for A118440, the canonical program `A118440.P10326422793793765247` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118440 has offset 0).

The definition of A118440 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118440.P10326422793793765247

`ogf((1-2x+8x^2-16x^3+128x^4-96x^5+128x^6-256x^7)/(1-2x+4x^2-8x^3+64x^4-128x^5+256x^6-512x^7))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118440

/-- `ogf((1-2x+8x^2-16x^3+128x^4-96x^5+128x^6-256x^7)/(1-2x+4x^2-8x^3+64x^4-128x^5+256x^6-512x^7))` -/
def P10326422793793765247.Spec : Prop :=
  ∀ n, P10326422793793765247.a n = A118440 n

theorem P10326422793793765247.correct : P10326422793793765247.Spec := by
  intro n
  simp only [A118440]

end A118440

/-! ## A118440.P2812384180096779519

`A255047(n)+1-A118437(n)`
-/

namespace A118440.P2812384180096779519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + (1 - A118437 n)

end

end A118440.P2812384180096779519

namespace A118440

/-- `A255047(n)+1-A118437(n)` -/
def P2812384180096779519.Spec : Prop :=
  ∀ n, P2812384180096779519.a n = A118440 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2812384180096779519.correct : P2812384180096779519.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118440, Nat.add_sub_cancel, A118440.P2812384180096779519.a, A118440.P10326422793793765247.a, A118437, A118437.P8888703925118900954.a, A255047, A255047.P15151361186674472798.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -2, 8, -16, 128, -96, 128, -256] [1, -2, 4, -8, 64, -128, 256, -512] [1, -3, 2] [1, -5, 12, -24, 96, -336, 768, -1536, 2048, -1024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -2, 2] [1, -3, 2] [1, -2, 4, -8, 64, -128, 256, -512] [1, -5, 12, -24, 96, -336, 768, -1536, 2048, -1024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, 0, 0, 8, 0, -32, 384, -256] [1, -2, 4, -8, 64, -128, 256, -512] [1, -3, 2] [1, -5, 12, -24, 96, -336, 768, -1536, 2048, -1024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A118440

/-! ## A118440.P4010413346865835709

`2*A011782(n)-A118437(n)`
-/

namespace A118440.P4010413346865835709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011782 n - A118437 n

end

end A118440.P4010413346865835709

namespace A118440

/-- `2*A011782(n)-A118437(n)` -/
def P4010413346865835709.Spec : Prop :=
  ∀ n, P4010413346865835709.a n = A118440 n

end A118440

/-! ## A118440.P16738995368144559196

`lcm(2, A000079(n))-A118437(n)`
-/

namespace A118440.P16738995368144559196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A000079 n) : ℤ) - A118437 n

end

end A118440.P16738995368144559196

namespace A118440

/-- `lcm(2, A000079(n))-A118437(n)` -/
def P16738995368144559196.Spec : Prop :=
  ∀ n, P16738995368144559196.a n = A118440 n

end A118440

/-! ## A118440.P9028709680625833045

`2^n-A118437(A000038(n)+n)`
-/

namespace A118440.P9028709680625833045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A118437 (A000038 n + (n : ℤ)).toNat

end

end A118440.P9028709680625833045

namespace A118440

/-- `2^n-A118437(A000038(n)+n)` -/
def P9028709680625833045.Spec : Prop :=
  ∀ n, P9028709680625833045.a n = A118440 n

end A118440

/-! ## A118440.P5144273283799322973

`2^n-A118437(abs(n-A000038(n)))`
-/

namespace A118440.P5144273283799322973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A118437 |(n : ℤ) - A000038 n|.toNat

end

end A118440.P5144273283799322973

namespace A118440

/-- `2^n-A118437(abs(n-A000038(n)))` -/
def P5144273283799322973.Spec : Prop :=
  ∀ n, P5144273283799322973.a n = A118440 n

end A118440

/-!
# A118441: Triangle L, read by rows, equal to the matrix log of A118435, with the property that L^2 consists of a single diagonal (two rows down from the main diagonal).

The programs for A118441, there is no canonical definition to state claims against.
-/

/-! ## A118441.P8150172902800531583

`A001787(row(n)-col(n))*A118433(n)`
-/

namespace A118441.P8150172902800531583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) * A118433 n

end

end A118441.P8150172902800531583

/-! ## A118441.P979563250131840463

`A001787(A025581(n))*A118433(n)`
-/

namespace A118441.P979563250131840463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (A025581 n).toNat * A118433 n

end

end A118441.P979563250131840463

/-! ## A118441.P14654841234367600262

`A003415(A130321(n))*A118433(n)`
-/

namespace A118441.P14654841234367600262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A130321 n).toNat * A118433 n

end

end A118441.P14654841234367600262

/-! ## A118441.P2828476407975887511

`A097067(A004736(n+1))*A118433(n)`
-/

namespace A118441.P2828476407975887511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097067 (A004736 (n + 1)).toNat * A118433 n

end

end A118441.P2828476407975887511

/-!
# A118442: Column 0 of triangle A118441, which is the matrix log of triangle A118435.

The programs for A118442, the canonical program `A118442.P8928152030291331860` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118442 has offset 0).

The definition of A118442 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118442.P8928152030291331860

`(-1)^floor(n/2)*n*2^(n-1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118442

/-- `(-1)^floor(n/2)*n*2^(n-1)` -/
def P8928152030291331860.Spec : Prop :=
  ∀ n, P8928152030291331860.a n = (A118442 n : ℚ)

end A118442

/-! ## A118442.P4127134337720842506

`ogf((x-4x^2-4x^3)/(1+8x^2+16x^4))`
-/

namespace A118442.P4127134337720842506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -4, -4] [1, 0, 8, 0, 16] n

end

end A118442.P4127134337720842506

namespace A118442

/-- `ogf((x-4x^2-4x^3)/(1+8x^2+16x^4))` -/
def P4127134337720842506.Spec : Prop :=
  ∀ n, P4127134337720842506.a n = A118442 n

end A118442

/-! ## A118442.P11368750796318945848

`A001787(n)/(-1)^C(n, 2)`
-/

namespace A118442.P11368750796318945848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001787 n : ℚ) / ((-1) ^ Nat.choose n 2 : ℚ)

end

end A118442.P11368750796318945848

namespace A118442

/-- `A001787(n)/(-1)^C(n, 2)` -/
def P11368750796318945848.Spec : Prop :=
  ∀ n, P11368750796318945848.a n = (A118442 n : ℚ)

end A118442

/-! ## A118442.P12722899062903244680

`2^(n-1)*n/A057077(n)`
-/

namespace A118442.P12722899062903244680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n : ℚ) / (A057077 n : ℚ)

end

end A118442.P12722899062903244680

namespace A118442

/-- `2^(n-1)*n/A057077(n)` -/
def P12722899062903244680.Spec : Prop :=
  ∀ n, P12722899062903244680.a n = (A118442 n : ℚ)

end A118442

/-! ## A118442.P11859930071573265858

`A001787(n)/A087960(n+3)`
-/

namespace A118442.P11859930071573265858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001787 n : ℚ) / (A087960 (n + 3) : ℚ)

end

end A118442.P11859930071573265858

namespace A118442

/-- `A001787(n)/A087960(n+3)` -/
def P11859930071573265858.Spec : Prop :=
  ∀ n, P11859930071573265858.a n = (A118442 n : ℚ)

end A118442

/-! ## A118442.P14720750386183214273

`n*A106664(2*(n+1))/4`
-/

namespace A118442.P14720750386183214273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A106664 (2 * (n + 1)) : ℚ) / 4

end

end A118442.P14720750386183214273

namespace A118442

/-- `n*A106664(2*(n+1))/4` -/
def P14720750386183214273.Spec : Prop :=
  ∀ n, P14720750386183214273.a n = (A118442 n : ℚ)

end A118442

/-!
# A118443: Row sums of triangle A118441, which is the matrix log of triangle A118435.

The programs for A118443, the canonical program `A118443.P12975164418989984588` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118443 has offset 0).

The definition of A118443 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118443.P12975164418989984588

`ogf((1-2x+15x^2-60x^3-33x^4-130x^5-175x^6)/(1+12x^2+86x^4+300x^6+625x^8))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118443

/-- `ogf((1-2x+15x^2-60x^3-33x^4-130x^5-175x^6)/(1+12x^2+86x^4+300x^6+625x^8))` -/
def P12975164418989984588.Spec : Prop :=
  ∀ n, P12975164418989984588.a n = A118443 n

theorem P12975164418989984588.correct : P12975164418989984588.Spec := by
  intro n
  simp only [A118443]

end A118443

/-! ## A118443.P12587425181031912138

`(1+n)*A118444(n)`
-/

namespace A118443.P12587425181031912138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A118444 n

end

end A118443.P12587425181031912138

namespace A118443

/-- `(1+n)*A118444(n)` -/
def P12587425181031912138.Spec : Prop :=
  ∀ n, P12587425181031912138.a n = A118443 n

end A118443

/-! ## A118443.P14312269919389274676

`(-1)^∑[n]*Δ[A139011(n)]*(n+1)`
-/

namespace A118443.P14312269919389274676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n) * (n + 1 : ℤ)

end

end A118443.P14312269919389274676

namespace A118443

/-- `(-1)^∑[n]*Δ[A139011(n)]*(n+1)` -/
def P14312269919389274676.Spec : Prop :=
  ∀ n, P14312269919389274676.a n = A118443 n

end A118443

/-! ## A118443.P15892759836789255540

`(n+1)*Δ[A139011(n)]*A087960(n)`
-/

namespace A118443.P15892759836789255540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((f1 (n + 1) - f1 n) * A087960 n)

end

end A118443.P15892759836789255540

namespace A118443

/-- `(n+1)*Δ[A139011(n)]*A087960(n)` -/
def P15892759836789255540.Spec : Prop :=
  ∀ n, P15892759836789255540.a n = A118443 n

end A118443

/-! ## A118443.P4222340895744241333

`A118444(n)*A208521(A000124(n))`
-/

namespace A118443.P4222340895744241333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118444 n * A208521 (A000124 n).toNat

end

end A118443.P4222340895744241333

namespace A118443

/-- `A118444(n)*A208521(A000124(n))` -/
def P4222340895744241333.Spec : Prop :=
  ∀ n, P4222340895744241333.a n = A118443 n

end A118443

/-! ## A118443.P5449937229506666549

`A118444(n)*A132813(A000096(n))`
-/

namespace A118443.P5449937229506666549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118444 n * A132813 (A000096 n).toNat

end

end A118443.P5449937229506666549

namespace A118443

/-- `A118444(n)*A132813(A000096(n))` -/
def P5449937229506666549.Spec : Prop :=
  ∀ n, P5449937229506666549.a n = A118443 n

end A118443

/-!
# A118444: a(n) = A118443(n)/(n+1), where A118443 is the row sums of triangle A118441.

The programs for A118444, the canonical program `A118444.P13603770497566065766` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118444 has offset 0).

The definition of A118444 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118444.P1636186534073072321

`ogf((1-x+13x^2-21x^3+67x^4-115x^5+175x^6-375x^7)/(1+12x^2+86x^4+300x^6+625x^8))`
-/

namespace A118444.P1636186534073072321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 13, -21, 67, -115, 175, -375] [1, 0, 12, 0, 86, 0, 300, 0, 625] n

end

end A118444.P1636186534073072321

namespace A118444

/-- `ogf((1-x+13x^2-21x^3+67x^4-115x^5+175x^6-375x^7)/(1+12x^2+86x^4+300x^6+625x^8))` -/
def P1636186534073072321.Spec : Prop :=
  ∀ n, P1636186534073072321.a n = A118444 n

end A118444

/-! ## A118444.P13603770497566065766

`A118443(n)/(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A118444

/-- `A118443(n)/(n+1)` -/
def P13603770497566065766.Spec : Prop :=
  ∀ n, P13603770497566065766.a n = (A118444 n : ℚ)

end A118444

/-! ## A118444.P10769787671709103318

`(-1)^∑[n]*Δ[A139011(n)]`
-/

namespace A118444.P10769787671709103318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A118444.P10769787671709103318

namespace A118444

/-- `(-1)^∑[n]*Δ[A139011(n)]` -/
def P10769787671709103318.Spec : Prop :=
  ∀ n, P10769787671709103318.a n = A118444 n

end A118444

/-! ## A118444.P10626407583420558918

`Δ[A139011(n)]*A087960(n)`
-/

namespace A118444.P10626407583420558918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A087960 n

end

end A118444.P10626407583420558918

namespace A118444

/-- `Δ[A139011(n)]*A087960(n)` -/
def P10626407583420558918.Spec : Prop :=
  ∀ n, P10626407583420558918.a n = A118444 n

end A118444

/-! ## A118444.P1209742001994145153

`Δ[A139011(n)]*A057077(n+1)`
-/

namespace A118444.P1209742001994145153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A057077 (n + 1)

end

end A118444.P1209742001994145153

namespace A118444

/-- `Δ[A139011(n)]*A057077(n+1)` -/
def P1209742001994145153.Spec : Prop :=
  ∀ n, P1209742001994145153.a n = A118444 n

end A118444

/-! ## A118444.P5873548525686040435

`Δ[A139011(n)]*A046980(2*n+1)`
-/

namespace A118444.P5873548525686040435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A046980 (2 * n + 1)

end

end A118444.P5873548525686040435

namespace A118444

/-- `Δ[A139011(n)]*A046980(2*n+1)` -/
def P5873548525686040435.Spec : Prop :=
  ∀ n, P5873548525686040435.a n = A118444 n

end A118444

/-! ## A118444.P14875825013410786432

`A006496(n)+A006495(∑[A010673(n)])`
-/

namespace A118444.P14875825013410786432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006496 n + A006495 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A118444.P14875825013410786432

namespace A118444

/-- `A006496(n)+A006495(∑[A010673(n)])` -/
def P14875825013410786432.Spec : Prop :=
  ∀ n, P14875825013410786432.a n = A118444 n

end A118444

/-! ## A118444.P13477660813442560001

`A045873(n)+∑[A006495(A014681(n))]`
-/

namespace A118444.P13477660813442560001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006495 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045873 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118444.P13477660813442560001

namespace A118444

/-- `A045873(n)+∑[A006495(A014681(n))]` -/
def P13477660813442560001.Spec : Prop :=
  ∀ n, P13477660813442560001.a n = A118444 n

end A118444

/-! ## A118444.P714038791827046415

`Δ[A139011(n)]/A046980(A005408(n))`
-/

namespace A118444.P714038791827046415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139011 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A046980 (A005408 n).toNat : ℚ)

end

end A118444.P714038791827046415

namespace A118444

/-- `Δ[A139011(n)]/A046980(A005408(n))` -/
def P714038791827046415.Spec : Prop :=
  ∀ n, P714038791827046415.a n = (A118444 n : ℚ)

end A118444

/-!
# A118445: Number of tree-rooted maps of genus 1 with n edges: rooted maps on the torus with a distinguished spanning tree.

The programs for A118445, the canonical program `A118445.P9009054634593903275` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118445 has offset 2).

The definition of A118445 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118445.P9009054634593903275

`(n+2)*(n+1)*C(2*(n+2), n+2)²/(24*(n+3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118445

/-- `(n+2)*(n+1)*C(2*(n+2), n+2)²/(24*(n+3))` -/
def P9009054634593903275.Spec : Prop :=
  ∀ n, P9009054634593903275.a n = (A118445 (n + 2) : ℚ)

end A118445

/-! ## A118445.P9446617430775832858

`∑[(n+1)²]*A000356(n+1)`
-/

namespace A118445.P9446617430775832858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000356 (n + 1)

end

end A118445.P9446617430775832858

namespace A118445

/-- `∑[(n+1)²]*A000356(n+1)` -/
def P9446617430775832858.Spec : Prop :=
  ∀ n, P9446617430775832858.a n = A118445 (n + 2)

end A118445

/-! ## A118445.P13914733674675807350

`(A000108(n+2)/2)²*∑[∑[n+1]]`
-/

namespace A118445.P13914733674675807350
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A000108 (n + 2) : ℚ) / 2) ^ 2 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A118445.P13914733674675807350

namespace A118445

/-- `(A000108(n+2)/2)²*∑[∑[n+1]]` -/
def P13914733674675807350.Spec : Prop :=
  ∀ n, P13914733674675807350.a n = (A118445 (n + 2) : ℚ)

end A118445

/-! ## A118445.P5825328786153949588

`A005817(2*n+3)*C(n+3, 3)/4`
-/

namespace A118445.P5825328786153949588
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005817 (2 * n + 3) * (Nat.choose (n + 3) 3 : ℤ) : ℚ) / 4

end

end A118445.P5825328786153949588

namespace A118445

/-- `A005817(2*n+3)*C(n+3, 3)/4` -/
def P5825328786153949588.Spec : Prop :=
  ∀ n, P5825328786153949588.a n = (A118445 (n + 2) : ℚ)

end A118445

/-! ## A118445.P11052006549636594324

`A234040(n+1)*A234040(n)*∑[(n+1)²]`
-/

namespace A118445.P11052006549636594324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234040 (n + 1) * A234040 n * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A118445.P11052006549636594324

namespace A118445

/-- `A234040(n+1)*A234040(n)*∑[(n+1)²]` -/
def P11052006549636594324.Spec : Prop :=
  ∀ n, P11052006549636594324.a n = A118445 (n + 2)

end A118445

/-! ## A118445.P13645407049727669820

`∑[A085373(n)]²/∑[∑[n+1]]`
-/

namespace A118445.P13645407049727669820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085373 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ)

end

end A118445.P13645407049727669820

namespace A118445

/-- `∑[A085373(n)]²/∑[∑[n+1]]` -/
def P13645407049727669820.Spec : Prop :=
  ∀ n, P13645407049727669820.a n = (A118445 (n + 2) : ℚ)

end A118445

/-! ## A118445.P6259122502156497755

`A002802(n)²/A000292(n+1)`
-/

namespace A118445.P6259122502156497755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002802 n ^ 2 : ℚ) / (A000292 (n + 1) : ℚ)

end

end A118445.P6259122502156497755

namespace A118445

/-- `A002802(n)²/A000292(n+1)` -/
def P6259122502156497755.Spec : Prop :=
  ∀ n, P6259122502156497755.a n = (A118445 (n + 2) : ℚ)

end A118445

/-!
# A118447: Number of rooted n-edge one-vertex maps on the Klein bottle (dually: one-face maps).

The programs for A118447, the canonical program `A118447.P5913279412339352833` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118447 has offset 2).

The definition of A118447 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 160 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118447.P17127428630853793949

`A221058(2*(n+2))`
-/

namespace A118447.P17127428630853793949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221058 (2 * (n + 2))

end

end A118447.P17127428630853793949

namespace A118447

/-- `A221058(2*(n+2))` -/
def P17127428630853793949.Spec : Prop :=
  ∀ n, P17127428630853793949.a n = A118447 (n + 2)

end A118447

/-! ## A118447.P5913279412339352833

`(2+n)*A172060(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A118447

/-- `(2+n)*A172060(n+1)` -/
def P5913279412339352833.Spec : Prop :=
  ∀ n, P5913279412339352833.a n = A118447 (n + 2)

theorem P5913279412339352833.correct : P5913279412339352833.Spec := by
  intro n
  simp only [A118447, Nat.add_sub_cancel]

end A118447

/-! ## A118447.P3953743853418166293

`record[(4+n)*A194590(n+2)]`
-/

namespace A118447.P3953743853418166293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 + n : ℤ) * A194590 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118447.P3953743853418166293

namespace A118447

/-- `record[(4+n)*A194590(n+2)]` -/
def P3953743853418166293.Spec : Prop :=
  ∀ n, P3953743853418166293.a n = A118447 (n + 2)

end A118447

/-! ## A118447.P14510909705855262077

`2*(2+n)*A000531(n+1)`
-/

namespace A118447.P14510909705855262077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (2 + n) : ℤ) * A000531 (n + 1)

end

end A118447.P14510909705855262077

namespace A118447

/-- `2*(2+n)*A000531(n+1)` -/
def P14510909705855262077.Spec : Prop :=
  ∀ n, P14510909705855262077.a n = A118447 (n + 2)

end A118447

/-! ## A118447.P14481410265646293516

`(n+2)*A107373(2*(n+2))`
-/

namespace A118447.P14481410265646293516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A107373 (2 * (n + 2))

end

end A118447.P14481410265646293516

namespace A118447

/-- `(n+2)*A107373(2*(n+2))` -/
def P14481410265646293516.Spec : Prop :=
  ∀ n, P14481410265646293516.a n = A118447 (n + 2)

end A118447

/-! ## A118447.P2088800414065702770

`2*(A029887(n)+A002802(n))`
-/

namespace A118447.P2088800414065702770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A029887 n + A002802 n)

end

end A118447.P2088800414065702770

namespace A118447

/-- `2*(A029887(n)+A002802(n))` -/
def P2088800414065702770.Spec : Prop :=
  ∀ n, P2088800414065702770.a n = A118447 (n + 2)

end A118447

/-!
# A118448: Number of rooted n-edge one-vertex maps on a non-orientable genus-3 surface (dually: one-face maps).

The programs for A118448, there is no canonical definition to state claims against.
-/

/-! ## A118448.P2394314171836737793

`A214337(∑[1+n]+1)`
-/

namespace A118448.P2394314171836737793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214337 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A118448.P2394314171836737793

/-!
# A118449: Number of rooted n-edge one-vertex maps on a non-orientable genus-4 surface (dually: one-face maps).

The programs for A118449, there is no canonical definition to state claims against.
-/

/-! ## A118449.P10155338525316917138

`A214806(1+∑[n])`
-/

namespace A118449.P10155338525316917138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214806 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A118449.P10155338525316917138

/-!
# A118450: Number of rooted n-edge one-vertex one-face maps on a non-orientable surface (of genus n).

The programs for A118450, there is no canonical definition to state claims against.
-/

/-! ## A118450.P3756557636730790133

`A267180(∑[1+n])`
-/

namespace A118450.P3756557636730790133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267180 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A118450.P3756557636730790133

/-! ## A118450.P319814556892173761

`record[A267180(A133825(n))]`
-/

namespace A118450.P319814556892173761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267180 (A133825 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118450.P319814556892173761

/-! ## A118450.P613565103116011940

`record[A055141(n)*A267180(n+1)]`
-/

namespace A118450.P613565103116011940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055141 n * A267180 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118450.P613565103116011940

/-! ## A118450.P699458636711235860

`record[A103452(n)*A267180(n+1)]`
-/

namespace A118450.P699458636711235860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103452 n * A267180 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118450.P699458636711235860

/-!
# A118451: Number of rooted n-edge maps on a non-orientable genus-3 surface.

The programs for A118451, there is no canonical definition to state claims against.
-/

/-! ## A118451.P5403895986214335009

`A267180(∑[n+2]+4)`
-/

namespace A118451.P5403895986214335009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267180 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A118451.P5403895986214335009

/-!
# A118454: Algebraic degree of the onset of the logistic map n-bifurcation.

The programs for A118454, there is no canonical definition to state claims against.
-/

/-! ## A118454.P9834426665618378143

`A289997(xor(A276890(n), A323127(n)))`
-/

namespace A118454.P9834426665618378143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289997 (Int.xor (A276890 n) (A323127 (n + 10))).toNat

end

end A118454.P9834426665618378143

/-! ## A118454.P8700206700294976423

`A130211(A319271(n+4)*A321191(n))`
-/

namespace A118454.P8700206700294976423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130211 (A319271 (n + 4) * A321191 n).toNat

end

end A118454.P8700206700294976423

/-! ## A118454.P12602112738694418742

`A257651(A004250(n+1)*A216078(n+1))`
-/

namespace A118454.P12602112738694418742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257651 (A004250 (n + 1) * A216078 (n + 1)).toNat

end

end A118454.P12602112738694418742

/-!
# A118455: a(1)=1, a(n) = Product_{k=2..n} P(k), where P(k) is the largest prime <= k.

The programs for A118455, there is no canonical definition to state claims against.
-/

/-! ## A118455.P10442359430245534342

`∏[A136548(2+n)]`
-/

namespace A118455.P10442359430245534342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136548 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118455.P10442359430245534342

/-! ## A118455.P9027030135280073754

`∏[A056813((1+n)²)]`
-/

namespace A118455.P9027030135280073754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056813 ((1 + n) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118455.P9027030135280073754

/-! ## A118455.P8258828522052531513

`∏[A195183(∑[1+n])]`
-/

namespace A118455.P8258828522052531513
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195183 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118455.P8258828522052531513

/-! ## A118455.P482823086985804296

`∏[2+n-A175851(n+1)]`
-/

namespace A118455.P482823086985804296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + ((n : ℤ) - A175851 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118455.P482823086985804296

/-! ## A118455.P4069828159348694352

`A007917(n+1)*a(n-1)` with `a(0)=1`
-/

namespace A118455.P4069828159348694352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007917 (n + 1) * a (n - 1)

end

end A118455.P4069828159348694352

/-! ## A118455.P8996648663413912047

`A151799(2+n)*a(n-1)` with `a(0)=1`
-/

namespace A118455.P8996648663413912047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A151799 (2 + n) * a (n - 1)

end

end A118455.P8996648663413912047

/-! ## A118455.P10113699332370879826

`∏[A006530((n+1)*a(n-1))]` with `a(0)=1`
-/

namespace A118455.P10113699332370879826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A006530 ((n + 1 : ℤ) * f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118455.P10113699332370879826

/-! ## A118455.P16467809532716673930

`∏[A006530(lcm(n+1, a(n-1)))]` with `a(0)=1`
-/

namespace A118455.P16467809532716673930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A006530 (Int.lcm (n + 1 : ℤ) (f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118455.P16467809532716673930

/-! ## A118455.P13654155028175808366

`∏[A020639(A030664(n+1))]`
-/

namespace A118455.P13654155028175808366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A030664 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118455.P13654155028175808366

/-! ## A118455.P6394670120150341118

`∏[A006530(A342766(n+1))]`
-/

namespace A118455.P6394670120150341118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A342766 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118455.P6394670120150341118

/-!
# A118456: a(n) = Product_{k=1..n} P(k), where P(k) is the smallest prime >= k.

The programs for A118456, there is no canonical definition to state claims against.
-/

/-! ## A118456.P1265369163849206248

`∏[fp[∑{p}[n, #]]]`
-/

namespace A118456.P1265369163849206248
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P1265369163849206248

/-! ## A118456.P15859502372115056692

`∏[A151800(n)]`
-/

namespace A118456.P15859502372115056692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P15859502372115056692

/-! ## A118456.P17862423741141318746

`∏[Δ[A117842(n)]]`
-/

namespace A118456.P17862423741141318746
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117842 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P17862423741141318746

/-! ## A118456.P470370550094844830

`∏[fp[A047814(n)]]`
-/

namespace A118456.P470370550094844830
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047814 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P470370550094844830

/-! ## A118456.P2017837362222822642

`∏[fp[A331044(n)]]`
-/

namespace A118456.P2017837362222822642
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331044 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P2017837362222822642

/-! ## A118456.P8217931453683790323

`∏[fp[A331097(n)]]`
-/

namespace A118456.P8217931453683790323
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331097 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P8217931453683790323

/-! ## A118456.P6664931501907325686

`∏[fp[A331102(n)]]`
-/

namespace A118456.P6664931501907325686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331102 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P6664931501907325686

/-! ## A118456.P9209439322102784741

`∏[A007918(1+n)]`
-/

namespace A118456.P9209439322102784741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P9209439322102784741

/-! ## A118456.P7941627812907940777

`∏[n+A013632(n)]`
-/

namespace A118456.P7941627812907940777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A013632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P7941627812907940777

/-! ## A118456.P11843759623676932073

`∏[A013634(n)-n]`
-/

namespace A118456.P11843759623676932073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013634 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A118456.P11843759623676932073

/-!
# A118457: Table of partitions of n into distinct parts, in Mathematica ordering.

The programs for A118457, there is no canonical definition to state claims against.
-/

/-! ## A118457.P18046773123404685507

`A344092(lcm(n, A177849(n)))`
-/

namespace A118457.P18046773123404685507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344092 (Int.lcm (n : ℤ) (A177849 n))

end

end A118457.P18046773123404685507

/-! ## A118457.P9958096060688757639

`A344092(n)-C(n, A127817(n+1))`
-/

namespace A118457.P9958096060688757639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344092 n - (Nat.choose n (A127817 (n + 1)).toNat : ℤ)

end

end A118457.P9958096060688757639

/-! ## A118457.P2670657310397080574

`A304042(((1+n)*2)²)*A344092(n)`
-/

namespace A118457.P2670657310397080574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304042 (((1 + n) * 2) ^ 2) * A344092 n

end

end A118457.P2670657310397080574

/-! ## A118457.P3690087274531012177

`A344092(n)+A000007(A293718(n))`
-/

namespace A118457.P3690087274531012177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344092 n + A000007 (A293718 n).toNat

end

end A118457.P3690087274531012177

/-! ## A118457.P17015158138635460354

`A344092(n)+A007949(A362824(n))`
-/

namespace A118457.P17015158138635460354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344092 n + A007949 (A362824 n).toNat

end

end A118457.P17015158138635460354

/-! ## A118457.P8030887477805751384

`lcm(A115636(A000096(n)), A344092(n))`
-/

namespace A118457.P8030887477805751384
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A115636 (A000096 n).toNat) (A344092 n)

end

end A118457.P8030887477805751384

/-! ## A118457.P12975985238264840453

`and(A057428(A340940(n)), A344092(n))`
-/

namespace A118457.P12975985238264840453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 (A340940 n).toNat) (A344092 n)

end

end A118457.P12975985238264840453

/-! ## A118457.P14595388620541895083

`A014963(A268396(n+1))*A344092(n)`
-/

namespace A118457.P14595388620541895083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A268396 (n + 1)).toNat * A344092 n

end

end A118457.P14595388620541895083

/-! ## A118457.P10141877818232364750

`A344092(n*A177849(n))`
-/

namespace A118457.P10141877818232364750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344092 ((n : ℤ) * A177849 n).toNat

end

end A118457.P10141877818232364750

/-!
# A118458: Lengths of partitions into distinct parts in Abramowitz and Stegun order.

The programs for A118458, there is no canonical definition to state claims against.
-/

/-! ## A118458.P10995695313779061963

`A000120(A395306(n))`
-/

namespace A118458.P10995695313779061963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A395306 n).toNat

end

end A118458.P10995695313779061963

/-! ## A118458.P9145188706947273570

`A048881(2*A395306(n))`
-/

namespace A118458.P9145188706947273570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (2 * A395306 n).toNat

end

end A118458.P9145188706947273570

/-! ## A118458.P7041107479607038150

`A115623(A035399(1+n)-1)`
-/

namespace A118458.P7041107479607038150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115623 (A035399 (1 + n) - 1).toNat

end

end A118458.P7041107479607038150

/-! ## A118458.P7746798919807637671

`A238966(A035399(n+1)-1)`
-/

namespace A118458.P7746798919807637671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238966 (A035399 (n + 1) - 1).toNat

end

end A118458.P7746798919807637671

/-! ## A118458.P11512279249647642531

`and(A177740(n+3), A356877(n))`
-/

namespace A118458.P11512279249647642531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A177740 (n + 3)) (A356877 n)

end

end A118458.P11512279249647642531

/-!
# A118462: Decimal equivalent of binary encoding of partitions into distinct parts.

The programs for A118462, there is no canonical definition to state claims against.
-/

/-! ## A118462.P7429849307926380831

`fo[A118463(n)]`
-/

namespace A118462.P7429849307926380831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118463 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A118462.P7429849307926380831

/-! ## A118462.P12676105315847553268

`A333627(A333379(n+1))`
-/

namespace A118462.P12676105315847553268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333627 (A333379 (n + 1)).toNat

end

end A118462.P12676105315847553268

/-!
# A118463: Inverse permutation to A118462.

The programs for A118463, there is no canonical definition to state claims against.
-/

/-! ## A118463.P10580486092749670481

`fo[A118462(n)]`
-/

namespace A118463.P10580486092749670481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118462 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A118463.P10580486092749670481

/-!
# A118465: a(n) = 8*n^3 + n.

The programs for A118465, the canonical program `A118465.P10404194839924419518` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118465 has offset 0).

The definition of A118465 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*n^3+n` (program `A118465.P10404194839924419518`, by `A118465.P10404194839924419518.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118465.P10404194839924419518

`8*n^3+n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118465

/-- `8*n^3+n` -/
def P10404194839924419518.Spec : Prop :=
  ∀ n, (P10404194839924419518.a n : ℤ) = A118465 n

theorem P10404194839924419518.correct : P10404194839924419518.Spec := by
  intro n
  simp only [A118465]

end A118465

/-! ## A118465.P17344285990775923369

`ogf((9x+30x^2+9x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A118465.P17344285990775923369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 30, 9] [1, -4, 6, -4, 1] n

end

end A118465.P17344285990775923369

namespace A118465

/-- `ogf((9x+30x^2+9x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P17344285990775923369.Spec : Prop :=
  ∀ n, P17344285990775923369.a n = A118465 n

/-- Found by the tactic `generating_function`. -/
theorem P17344285990775923369.correct : P17344285990775923369.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118465, Nat.add_sub_cancel, A118465.P17344285990775923369.a, A118465.P10404194839924419518.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A118465

/-! ## A118465.P10889784461889264198

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=9, a(2)=66, a(3)=219`
-/

namespace A118465.P10889784461889264198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 9, 66, 219] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A118465.P10889784461889264198

namespace A118465

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P10889784461889264198.Spec : Prop :=
  ∀ n, P10889784461889264198.a n = A118465 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10889784461889264198.correct : P10889784461889264198.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A118465, Nat.add_sub_cancel, A118465.P10889784461889264198.a, A118465.P10404194839924419518.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A118465, Nat.add_sub_cancel, A118465.P10889784461889264198.a, A118465.P10404194839924419518.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A118465

/-! ## A118465.P5438059155711800400

`3*A143166(n)`
-/

namespace A118465.P5438059155711800400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A143166 n

end

end A118465.P5438059155711800400

namespace A118465

/-- `3*A143166(n)` -/
def P5438059155711800400.Spec : Prop :=
  ∀ n, P5438059155711800400.a n = A118465 n

end A118465

/-! ## A118465.P10615140348062500443

`n*A081585(n)`
-/

namespace A118465.P10615140348062500443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A081585 n

end

end A118465.P10615140348062500443

namespace A118465

/-- `n*A081585(n)` -/
def P10615140348062500443.Spec : Prop :=
  ∀ n, P10615140348062500443.a n = A118465 n

/-- Found by the tactic `unfold_references`. -/
theorem P10615140348062500443.correct : P10615140348062500443.Spec := by
  intro n
  simp only [A118465, Nat.add_sub_cancel, A118465.P10615140348062500443.a, A118465.P10404194839924419518.a, A081585, A081585.P16109978161650450954.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118465

/-! ## A118465.P11800990461209695074

`lcm(1+8*n², n)`
-/

namespace A118465.P11800990461209695074
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + 8 * n ^ 2) n

end

end A118465.P11800990461209695074

namespace A118465

/-- `lcm(1+8*n², n)` -/
def P11800990461209695074.Spec : Prop :=
  ∀ n, (P11800990461209695074.a n : ℤ) = A118465 n

end A118465

/-! ## A118465.P10759617873129646867

`n*or(1, 8*n²)`
-/

namespace A118465.P10759617873129646867
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.lor 1 (8 * n ^ 2)

end

end A118465.P10759617873129646867

namespace A118465

/-- `n*or(1, 8*n²)` -/
def P10759617873129646867.Spec : Prop :=
  ∀ n, (P10759617873129646867.a n : ℤ) = A118465 n

end A118465

/-! ## A118465.P7824598771429789642

`n*xor(1, 8*n²)`
-/

namespace A118465.P7824598771429789642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.xor 1 (8 * n ^ 2)

end

end A118465.P7824598771429789642

namespace A118465

/-- `n*xor(1, 8*n²)` -/
def P7824598771429789642.Spec : Prop :=
  ∀ n, (P7824598771429789642.a n : ℤ) = A118465 n

end A118465

/-! ## A118465.P18431233873549471195

`Δ[(1-2*n)²*C(n, 2)]`
-/

namespace A118465.P18431233873549471195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (2 * n : ℤ)) ^ 2 * (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118465.P18431233873549471195

namespace A118465

/-- `Δ[(1-2*n)²*C(n, 2)]` -/
def P18431233873549471195.Spec : Prop :=
  ∀ n, P18431233873549471195.a n = A118465 n

/-- Found by the tactic `unfold_references`. -/
theorem P18431233873549471195.correct : P18431233873549471195.Spec := by
  intro n
  simp only [A118465, Nat.add_sub_cancel, A118465.P18431233873549471195.f1, A118465.P18431233873549471195.a, A118465.P10404194839924419518.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A118465

/-! ## A118465.P10929688195398198778

`Δ[lcm((n-1+n)², C(n, 2))]`
-/

namespace A118465.P10929688195398198778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (((n : ℤ) - 1 + (n : ℤ)) ^ 2) (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A118465.P10929688195398198778

namespace A118465

/-- `Δ[lcm((n-1+n)², C(n, 2))]` -/
def P10929688195398198778.Spec : Prop :=
  ∀ n, P10929688195398198778.a n = A118465 n

end A118465

/-! ## A118465.P3589713352538302699

`n*∑[ogf((1+6x+9x^2)/(1-2x+x^2))]`
-/

namespace A118465.P3589713352538302699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 9] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A118465.P3589713352538302699

namespace A118465

/-- `n*∑[ogf((1+6x+9x^2)/(1-2x+x^2))]` -/
def P3589713352538302699.Spec : Prop :=
  ∀ n, P3589713352538302699.a n = A118465 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3589713352538302699.correct : P3589713352538302699.Spec := by
  sequence_tactic Tactics.offset_window_closers [A118465] [A118465.P3589713352538302699.f1, A118465.P3589713352538302699.a, A118465.P10404194839924419518.a] []

end A118465

/-! ## A118465.P8868143849473430876

`n*record[lcm(n+2, 2*n)+3]`
-/

namespace A118465.P8868143849473430876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 2) (2 * n) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118465.P8868143849473430876

namespace A118465

/-- `n*record[lcm(n+2, 2*n)+3]` -/
def P8868143849473430876.Spec : Prop :=
  ∀ n, (P8868143849473430876.a n : ℤ) = A118465 n

end A118465

/-! ## A118465.P14579408190029523366

`3*(2*C(2*n+1, 3)+n)`
-/

namespace A118465.P14579408190029523366
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (2 * Nat.choose (2 * n + 1) 3 + n)

end

end A118465.P14579408190029523366

namespace A118465

/-- `3*(2*C(2*n+1, 3)+n)` -/
def P14579408190029523366.Spec : Prop :=
  ∀ n, (P14579408190029523366.a n : ℤ) = A118465 n

/-- Found by the tactic `unfold_references`. -/
theorem P14579408190029523366.correct : P14579408190029523366.Spec := by
  intro n
  simp only [A118465, Nat.add_sub_cancel, A118465.P14579408190029523366.a, A118465.P10404194839924419518.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A118465

/-! ## A118465.P15317999561140313369

`n*(A139098(n)+1)`
-/

namespace A118465.P15317999561140313369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A139098 n + 1)

end

end A118465.P15317999561140313369

namespace A118465

/-- `n*(A139098(n)+1)` -/
def P15317999561140313369.Spec : Prop :=
  ∀ n, P15317999561140313369.a n = A118465 n

/-- Found by the tactic `unfold_references`. -/
theorem P15317999561140313369.correct : P15317999561140313369.Spec := by
  intro n
  simp only [A118465, Nat.add_sub_cancel, A118465.P15317999561140313369.a, A118465.P10404194839924419518.a, A139098, A139098.P9529922579529552041.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118465

/-! ## A118465.P6235200758589343370

`n*(A008527(n)-1)`
-/

namespace A118465.P6235200758589343370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A008527 n - 1)

end

end A118465.P6235200758589343370

namespace A118465

/-- `n*(A008527(n)-1)` -/
def P6235200758589343370.Spec : Prop :=
  ∀ n, P6235200758589343370.a n = A118465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6235200758589343370.correct : P6235200758589343370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118465] [A118465.P6235200758589343370.a, A118465.P10404194839924419518.a] [A008527, A008527.P465163722049944829.a]

end A118465

/-! ## A118465.P13050150611217153573

`n*(A108100(n)-1)`
-/

namespace A118465.P13050150611217153573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A108100 n - 1)

end

end A118465.P13050150611217153573

namespace A118465

/-- `n*(A108100(n)-1)` -/
def P13050150611217153573.Spec : Prop :=
  ∀ n, P13050150611217153573.a n = A118465 n

/-- Found by the tactic `unfold_references`. -/
theorem P13050150611217153573.correct : P13050150611217153573.Spec := by
  intro n
  simp only [A118465, Nat.add_sub_cancel, A118465.P13050150611217153573.a, A118465.P10404194839924419518.a, A108100, A108100.P3833022910287010970.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118465

/-! ## A118465.P16995233377189733171

`3*(A259110(n)+n)`
-/

namespace A118465.P16995233377189733171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A259110 n + (n : ℤ))

end

end A118465.P16995233377189733171

namespace A118465

/-- `3*(A259110(n)+n)` -/
def P16995233377189733171.Spec : Prop :=
  ∀ n, P16995233377189733171.a n = A118465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16995233377189733171.correct : P16995233377189733171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118465] [A118465.P16995233377189733171.a, A118465.P10404194839924419518.a] [A259110, A259110.P15097758536881816686.a, A000447, A000447.P17250821094733215500.a]

end A118465

/-! ## A118465.P3380298371248709256

`n*A275543(2*n)`
-/

namespace A118465.P3380298371248709256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A275543 (2 * n)

end

end A118465.P3380298371248709256

namespace A118465

/-- `n*A275543(2*n)` -/
def P3380298371248709256.Spec : Prop :=
  ∀ n, P3380298371248709256.a n = A118465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3380298371248709256.correct : P3380298371248709256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118465] [A118465.P3380298371248709256.a, A118465.P10404194839924419518.a] [A275543, A275543.P10676769887343348769.a]

end A118465

/-! ## A118465.P12931528008830801297

`n/2*A010006(n)`
-/

namespace A118465.P12931528008830801297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A010006 n : ℚ)

end

end A118465.P12931528008830801297

namespace A118465

/-- `n/2*A010006(n)` -/
def P12931528008830801297.Spec : Prop :=
  ∀ n, P12931528008830801297.a n = (A118465 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12931528008830801297.correct : P12931528008830801297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118465] [A118465.P12931528008830801297.a, A118465.P10404194839924419518.a] [A010006, A010006.P5769748677517528426.a]

end A118465

/-! ## A118465.P15015144854173550432

`n*(A247541(n)+n²)`
-/

namespace A118465.P15015144854173550432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A247541 n + (n ^ 2 : ℤ))

end

end A118465.P15015144854173550432

namespace A118465

/-- `n*(A247541(n)+n²)` -/
def P15015144854173550432.Spec : Prop :=
  ∀ n, P15015144854173550432.a n = A118465 n

/-- Found by the tactic `unfold_references`. -/
theorem P15015144854173550432.correct : P15015144854173550432.Spec := by
  intro n
  simp only [A118465, Nat.add_sub_cancel, A118465.P15015144854173550432.a, A118465.P10404194839924419518.a, A247541, A247541.P3935640903610456510.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118465

/-!
# A118467: Primes p = prime(i) of level (1,3), i.e., such that A118534(i) = prime(i-3).

The programs for A118467, there is no canonical definition to state claims against.
-/

/-! ## A118467.P8310971299763015025

`∩[A074979(n+1), A098031(n+1)]`
-/

namespace A118467.P8310971299763015025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074979 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098031 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118467.P8310971299763015025

/-! ## A118467.P2925014985222544847

`A028310(∩[A098031(n+1), A173970(n+1)])`
-/

namespace A118467.P2925014985222544847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098031 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173970 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A118467.P2925014985222544847

/-!
# A118468: Numbers n for which the sum of the digits plus the sum of the digits of the square, equals the sum of the digits of the cube.

The programs for A118468, there is no canonical definition to state claims against.
-/

/-! ## A118468.P6489383258581821535

`eq[A007953(n)+A004159(n), A004164(n)]`
-/

namespace A118468.P6489383258581821535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n + A004159 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004164 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A118468.P6489383258581821535

/-! ## A118468.P15502643426433599025

`9*eq[1, gcd(A091137(n), A141047(n))]`
-/

namespace A118468.P15502643426433599025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A091137 n) (A141047 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A118468.P15502643426433599025

/-! ## A118468.P11396202576252773797

`9*lt[A001787(n), A118679(3*(n+1))²]`
-/

namespace A118468.P11396202576252773797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118679 (3 * (n + 1)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A118468.P11396202576252773797

/-! ## A118468.P541169885244933220

`A008591(lt[A045783(n+1), A271576(n+1)])`
-/

namespace A118468.P541169885244933220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271576 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A118468.P541169885244933220

/-! ## A118468.P6868553954172101913

`filter[A232710(n), A267142(#)]`
-/

namespace A118468.P6868553954172101913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232710 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267142 (f1 j).toNat = 1) n)

end

end A118468.P6868553954172101913

/-!
# A118469: Triangle read by rows: a(n,m) = If(n = 1, then 1, else Prime(n) - 1 + Sum_{k=n..m} (Prime(k + 1) - Prime(k))/2 ).

The programs for A118469, there is no canonical definition to state claims against.
-/

/-! ## A118469.P10262138784991531991

`A219839(A339116(2+n))`
-/

namespace A118469.P10262138784991531991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219839 (A339116 (2 + n)).toNat

end

end A118469.P10262138784991531991

/-! ## A118469.P13828156525786747030

`A142150(A204890(n+1))+A000010(A037126(n+1))`
-/

namespace A118469.P13828156525786747030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A204890 (n + 1)).toNat + A000010 (A037126 (n + 1)).toNat

end

end A118469.P13828156525786747030

/-! ## A118469.P1088386745649894443

`A109129(2*A157404(n+1))`
-/

namespace A118469.P1088386745649894443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (2 * A157404 (n + 1)).toNat

end

end A118469.P1088386745649894443

/-! ## A118469.P12420949573029533938

`A134021(A002262(n)*A020712(n))`
-/

namespace A118469.P12420949573029533938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134021 (A002262 n * A020712 n).toNat

end

end A118469.P12420949573029533938

/-! ## A118469.P10766711804009789802

`A064099(A000330(n)*A180662(n))`
-/

namespace A118469.P10766711804009789802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064099 (A000330 n * A180662 n).toNat

end

end A118469.P10766711804009789802

/-!
# A118473: Records in A117831.

The programs for A118473, there is no canonical definition to state claims against.
-/

/-! ## A118473.P9435707347700623883

`record[A117831(n+1)]`
-/

namespace A118473.P9435707347700623883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117831 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118473.P9435707347700623883

/-! ## A118473.P12987374114537798042

`A117831(A118474(n+1))`
-/

namespace A118473.P12987374114537798042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117831 (A118474 (n + 1)).toNat

end

end A118473.P12987374114537798042

/-! ## A118473.P11117133814049674597

`record[A117831(A028310(n))]-A090620(n)`
-/

namespace A118473.P11117133814049674597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117831 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A090620 n

end

end A118473.P11117133814049674597

/-! ## A118473.P14762489538550604531

`record[A117831(A028310(n))]-A185284(n)`
-/

namespace A118473.P14762489538550604531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117831 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A185284 n

end

end A118473.P14762489538550604531

/-!
# A118474: Where records occur in A117831.

The programs for A118474, there is no canonical definition to state claims against.
-/

/-! ## A118474.P1076175509056720911

`A087709(or(1, A396112(2*(n+1))))`
-/

namespace A118474.P1076175509056720911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087709 (Int.lor 1 (A396112 (2 * (n + 1)))).toNat

end

end A118474.P1076175509056720911

/-! ## A118474.P10062989890275115034

`A214701(lcm(A110266(n+1), A119239(n+1)))`
-/

namespace A118474.P10062989890275115034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214701 (Int.lcm (A110266 (n + 1)) (A119239 (n + 1)))

end

end A118474.P10062989890275115034

/-!
# A118475: Write numbers from n down to 1 in decreasing order, then move the 1 to the front.

The programs for A118475, there is no canonical definition to state claims against.
-/

/-! ## A118475.P11807752537500425523

`∑[A081122(A073790(n))]`
-/

namespace A118475.P11807752537500425523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081122 (A073790 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118475.P11807752537500425523

/-! ## A118475.P15998114128091344298

`∑[A071153(∑[A068875(n)])]`
-/

namespace A118475.P15998114128091344298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068875 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071153 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118475.P15998114128091344298

/-! ## A118475.P7076812833105676536

`∑[A081122(A004881(n+1))]`
-/

namespace A118475.P7076812833105676536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081122 (A004881 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118475.P7076812833105676536

/-! ## A118475.P12648166332244499588

`∑[A209644(A329562(n)+n)]`
-/

namespace A118475.P12648166332244499588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209644 (A329562 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118475.P12648166332244499588

/-! ## A118475.P14715553803957284579

`∑[A209644(xor(n, A329562(n)))]`
-/

namespace A118475.P14715553803957284579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209644 (Int.xor (n : ℤ) (A329562 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118475.P14715553803957284579

/-!
# A118476: a(0) = 1; a(n) is least k with n prime factors and k > n*a(n-1).

The programs for A118476, there is no canonical definition to state claims against.
-/

/-! ## A118476.P14722813557971410970

`A178772(A049129(n+2))`
-/

namespace A118476.P14722813557971410970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178772 (A049129 (n + 2)).toNat

end

end A118476.P14722813557971410970

/-! ## A118476.P16661176379819284895

`A106493(A125809(n)+1)+n*a(n-1)` with `a(0)=1`
-/

namespace A118476.P16661176379819284895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A106493 (A125809 n + 1).toNat + (n : ℤ) * a (n - 1)

end

end A118476.P16661176379819284895

/-!
# A118477: Number of nonassociative rings with <= n elements.

The programs for A118477, there is no canonical definition to state claims against.
-/

/-! ## A118477.P2122275185213040002

`∑[A037292(n+1)]`
-/

namespace A118477.P2122275185213040002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037292 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118477.P2122275185213040002

/-! ## A118477.P7837321696652076698

`a(n-1)-A037292(n+1)*A107393(A151800(n))` with `a(0)=1`
-/

namespace A118477.P7837321696652076698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - A037292 (n + 1) * A107393 (A151800 n).toNat

end

end A118477.P7837321696652076698

/-! ## A118477.P6422650936602384105

`a(n-1)+A037292(n+1)*A160467(A029979(n+1))` with `a(0)=1`
-/

namespace A118477.P6422650936602384105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A037292 (n + 1) * A160467 (A029979 (n + 1)).toNat

end

end A118477.P6422650936602384105

/-!
# A118478: a(n) is the smallest m such that m*(m+1) is divisible by the first n prime numbers.

The programs for A118478, there is no canonical definition to state claims against.
-/

/-! ## A118478.P6945747044148203947

`floor(sqrt(A354411(n+1)))`
-/

namespace A118478.P6945747044148203947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A354411 (n + 1))

end

end A118478.P6945747044148203947

/-! ## A118478.P1058162990150253144

`round(sqrt(A354411(n+1)-A004273(n)))`
-/

namespace A118478.P1058162990150253144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A354411 (n + 1) - A004273 n : ℝ))

end

end A118478.P1058162990150253144

/-! ## A118478.P3395537955336083835

`round(sqrt(A354411(n+1)-A029303(n)))`
-/

namespace A118478.P3395537955336083835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A354411 (n + 1) - A029303 n : ℝ))

end

end A118478.P3395537955336083835

/-! ## A118478.P9211303091061535910

`round(sqrt(A354411(n+1)-A000027(n+1)))`
-/

namespace A118478.P9211303091061535910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A354411 (n + 1) - A000027 (n + 1) : ℝ))

end

end A118478.P9211303091061535910

/-! ## A118478.P1213362548578641585

`A179675(or(A187829(n+1), A222249(n+1)))`
-/

namespace A118478.P1213362548578641585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179675 (Int.lor (A187829 (n + 1)) (A222249 (n + 1))).toNat

end

end A118478.P1213362548578641585

/-!
# A118479: Least n-digit prime which is also a twin prime and Sophie Germain prime.

The programs for A118479, there is no canonical definition to state claims against.
-/

/-! ## A118479.P6693123365801313611

`(A348783(n)+A118580(n))^Δ[A343888(n+1)]`
-/

namespace A118479.P6693123365801313611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343888 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348783 n + A118580 n : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A118479.P6693123365801313611

/-!
# A118480: (n-th 4k+1 prime minus n-th 4k+3 prime minus two)/4.

The programs for A118480, the canonical program `A118480.P10687418935018956118` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118480 has offset 1).

The definition of A118480 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118480.P8343590674994203720

`(A002144(n+1)-A002145(n+1)-2)/4`
-/

namespace A118480.P8343590674994203720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002144 (n + 1) - A002145 (n + 1) - 2 : ℚ) / 4

end

end A118480.P8343590674994203720

namespace A118480

/-- `(A002144(n+1)-A002145(n+1)-2)/4` -/
def P8343590674994203720.Spec : Prop :=
  ∀ n, P8343590674994203720.a n = (A118480 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8343590674994203720.correct : P8343590674994203720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P8343590674994203720.a, A118480.P10687418935018956118.a] [A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A102261, A102261.P11817500884935070454.a]

end A118480

/-! ## A118480.P10687418935018956118

`floor(A102261(1+n)/4)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A118480

/-- `floor(A102261(1+n)/4)` -/
def P10687418935018956118.Spec : Prop :=
  ∀ n, P10687418935018956118.a n = A118480 (n + 1)

theorem P10687418935018956118.correct : P10687418935018956118.Spec := by
  intro n
  simp only [A118480, Nat.add_sub_cancel]

end A118480

/-! ## A118480.P980659926918929246

`(A102261(n+1)-2)/4`
-/

namespace A118480.P980659926918929246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102261 (n + 1) - 2 : ℚ) / 4

end

end A118480.P980659926918929246

namespace A118480

/-- `(A102261(n+1)-2)/4` -/
def P980659926918929246.Spec : Prop :=
  ∀ n, P980659926918929246.a n = (A118480 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P980659926918929246.correct : P980659926918929246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P980659926918929246.a, A118480.P10687418935018956118.a] [A102261, A102261.P11817500884935070454.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a]

end A118480

/-! ## A118480.P9065052716610811339

`A005098(n+1)-A005099(n+1)`
-/

namespace A118480.P9065052716610811339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1) - A005099 (n + 1)

end

end A118480.P9065052716610811339

namespace A118480

/-- `A005098(n+1)-A005099(n+1)` -/
def P9065052716610811339.Spec : Prop :=
  ∀ n, P9065052716610811339.a n = A118480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9065052716610811339.correct : P9065052716610811339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P9065052716610811339.a, A118480.P10687418935018956118.a] [A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a, A005099, A005099.P10931608205613365939.a, A102261, A102261.P11817500884935070454.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a]

end A118480

/-! ## A118480.P17322078503141141496

`A111215(n+1)-A095278(n+1)`
-/

namespace A118480.P17322078503141141496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111215 (n + 1) - A095278 (n + 1)

end

end A118480.P17322078503141141496

namespace A118480

/-- `A111215(n+1)-A095278(n+1)` -/
def P17322078503141141496.Spec : Prop :=
  ∀ n, P17322078503141141496.a n = A118480 (n + 1)

end A118480

/-! ## A118480.P446409925005734744

`A005098(n+1)-(A095278(n+1)+1)`
-/

namespace A118480.P446409925005734744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1) - (A095278 (n + 1) + 1)

end

end A118480.P446409925005734744

namespace A118480

/-- `A005098(n+1)-(A095278(n+1)+1)` -/
def P446409925005734744.Spec : Prop :=
  ∀ n, P446409925005734744.a n = A118480 (n + 1)

end A118480

/-! ## A118480.P9682276923749145026

`A111215(n+1)+1-A005099(n+1)`
-/

namespace A118480.P9682276923749145026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111215 (n + 1) + (1 - A005099 (n + 1))

end

end A118480.P9682276923749145026

namespace A118480

/-- `A111215(n+1)+1-A005099(n+1)` -/
def P9682276923749145026.Spec : Prop :=
  ∀ n, P9682276923749145026.a n = A118480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9682276923749145026.correct : P9682276923749145026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P9682276923749145026.a, A118480.P10687418935018956118.a] [A005099, A005099.P10931608205613365939.a, A102261, A102261.P11817500884935070454.a, A111215, A111215.P14583532471026945765.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a]

end A118480

/-! ## A118480.P13979009961516038649

`A005098(n+1)+1-A156287(n+1)`
-/

namespace A118480.P13979009961516038649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1) + (1 - A156287 (n + 1))

end

end A118480.P13979009961516038649

namespace A118480

/-- `A005098(n+1)+1-A156287(n+1)` -/
def P13979009961516038649.Spec : Prop :=
  ∀ n, P13979009961516038649.a n = A118480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13979009961516038649.correct : P13979009961516038649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P13979009961516038649.a, A118480.P10687418935018956118.a] [A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a, A102261, A102261.P11817500884935070454.a, A156287, A156287.P10138260496435464995.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005099, A005099.P10931608205613365939.a]

end A118480

/-! ## A118480.P14561529236680363448

`A111215(n+1)-(A089986(n+1)+1)`
-/

namespace A118480.P14561529236680363448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111215 (n + 1) - (A089986 (n + 1) + 1)

end

end A118480.P14561529236680363448

namespace A118480

/-- `A111215(n+1)-(A089986(n+1)+1)` -/
def P14561529236680363448.Spec : Prop :=
  ∀ n, P14561529236680363448.a n = A118480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14561529236680363448.correct : P14561529236680363448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P14561529236680363448.a, A118480.P10687418935018956118.a] [A089986, A089986.P3429274986940726883.a, A102261, A102261.P11817500884935070454.a, A111215, A111215.P14583532471026945765.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a, A005099, A005099.P10931608205613365939.a]

end A118480

/-! ## A118480.P7971867157464760666

`A005098(n+1)-(A089986(n+1)+2)`
-/

namespace A118480.P7971867157464760666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1) - (A089986 (n + 1) + 2)

end

end A118480.P7971867157464760666

namespace A118480

/-- `A005098(n+1)-(A089986(n+1)+2)` -/
def P7971867157464760666.Spec : Prop :=
  ∀ n, P7971867157464760666.a n = A118480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7971867157464760666.correct : P7971867157464760666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P7971867157464760666.a, A118480.P10687418935018956118.a] [A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a, A089986, A089986.P3429274986940726883.a, A102261, A102261.P11817500884935070454.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005099, A005099.P10931608205613365939.a]

end A118480

/-! ## A118480.P2074651661607350517

`A111215(n+1)+2-A156287(n+1)`
-/

namespace A118480.P2074651661607350517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111215 (n + 1) + (2 - A156287 (n + 1))

end

end A118480.P2074651661607350517

namespace A118480

/-- `A111215(n+1)+2-A156287(n+1)` -/
def P2074651661607350517.Spec : Prop :=
  ∀ n, P2074651661607350517.a n = A118480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2074651661607350517.correct : P2074651661607350517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P2074651661607350517.a, A118480.P10687418935018956118.a] [A102261, A102261.P11817500884935070454.a, A111215, A111215.P14583532471026945765.a, A156287, A156287.P10138260496435464995.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a, A005099, A005099.P10931608205613365939.a]

end A118480

/-! ## A118480.P10487181703362866302

`2*A005098(n+1)-A022758(n+1)`
-/

namespace A118480.P10487181703362866302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005098 (n + 1) - A022758 (n + 1)

end

end A118480.P10487181703362866302

namespace A118480

/-- `2*A005098(n+1)-A022758(n+1)` -/
def P10487181703362866302.Spec : Prop :=
  ∀ n, P10487181703362866302.a n = A118480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10487181703362866302.correct : P10487181703362866302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P10487181703362866302.a, A118480.P10687418935018956118.a] [A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a, A022758, A022758.P3596448552410962417.f1, A022758.P3596448552410962417.a, A102261, A102261.P11817500884935070454.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005099, A005099.P10931608205613365939.a]

end A118480

/-! ## A118480.P2000700506694525915

`A022758(n+1)-2*A005099(n+1)`
-/

namespace A118480.P2000700506694525915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022758 (n + 1) - 2 * A005099 (n + 1)

end

end A118480.P2000700506694525915

namespace A118480

/-- `A022758(n+1)-2*A005099(n+1)` -/
def P2000700506694525915.Spec : Prop :=
  ∀ n, P2000700506694525915.a n = A118480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2000700506694525915.correct : P2000700506694525915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118480] [A118480.P2000700506694525915.a, A118480.P10687418935018956118.a] [A005099, A005099.P10931608205613365939.a, A022758, A022758.P3596448552410962417.f1, A022758.P3596448552410962417.a, A102261, A102261.P11817500884935070454.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a]

end A118480

/-! ## A118480.P9447644403554179958

`A104636(n+1)-A022758(n+1)`
-/

namespace A118480.P9447644403554179958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104636 (n + 1) - A022758 (n + 1)

end

end A118480.P9447644403554179958

namespace A118480

/-- `A104636(n+1)-A022758(n+1)` -/
def P9447644403554179958.Spec : Prop :=
  ∀ n, P9447644403554179958.a n = A118480 (n + 1)

end A118480

/-!
# A118481: Primes for which the level is equal to 9 in A117563.

The programs for A118481, there is no canonical definition to state claims against.
-/

/-! ## A118481.P14687816468037903107

`A045319(eq[9, A117563(n+1)])`
-/

namespace A118481.P14687816468037903107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A118481.P14687816468037903107

/-! ## A118481.P6063731394674932524

`A045344(eq[9, A117563(n+1)])`
-/

namespace A118481.P6063731394674932524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A118481.P6063731394674932524

/-! ## A118481.P11159699246141829824

`A065091(eq[9, A117563(n+1)])`
-/

namespace A118481.P11159699246141829824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A118481.P11159699246141829824

/-! ## A118481.P13430398083076462888

`A000040(eq[9, A117563(n+1)]+1)`
-/

namespace A118481.P13430398083076462888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A118481.P13430398083076462888

/-! ## A118481.P11449434710552900639

`A008864(eq[9, A117563(n+1)]+1)-1`
-/

namespace A118481.P11449434710552900639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) - 1

end

end A118481.P11449434710552900639

/-!
# A118482: Partial sums of Chen primes (starting with 1).

The programs for A118482, there is no canonical definition to state claims against.
-/

/-! ## A118482.P9447441798950705808

`A109611(n)+a(n-1)` with `a(0)=1`
-/

namespace A118482.P9447441798950705808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A109611 n + a (n - 1)

end

end A118482.P9447441798950705808

/-! ## A118482.P9174589214797373438

`∑[A109611(abs(1-n)+1)]-2`
-/

namespace A118482.P9174589214797373438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109611 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A118482.P9174589214797373438

/-! ## A118482.P11572893594226944214

`∑[A109611(n+1)]+1-A109611(n+1)`
-/

namespace A118482.P11572893594226944214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 - A109611 (n + 1)

end

end A118482.P11572893594226944214

/-! ## A118482.P4981333417514288540

`∑[eq[A281119(n+2)², A074206(n)]]`
-/

namespace A118482.P4981333417514288540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281119 (n + 2) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118482.P4981333417514288540

/-! ## A118482.P4852272077623910615

`∑[eq[A292505(n+2)², A074206(n)]]`
-/

namespace A118482.P4852272077623910615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292505 (n + 2) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118482.P4852272077623910615

/-! ## A118482.P7282155680661129453

`∑[eq[A107463(n)², A292505(n+2)]]`
-/

namespace A118482.P7282155680661129453
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292505 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118482.P7282155680661129453

/-! ## A118482.P16329783504811047267

`∑[A109613(A109611(n+1))]-A109611(n+1)`
-/

namespace A118482.P16329783504811047267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A109611 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A109611 (n + 1)

end

end A118482.P16329783504811047267

/-! ## A118482.P6572110868811965025

`A118775(n-1)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A118482.P6572110868811965025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A118775 (n - 1) + a (n - 2)

end

end A118482.P6572110868811965025

/-! ## A118482.P8391782599635042935

`∑[A006530(a(n-1)*A109611(n))]` with `a(0)=1`
-/

namespace A118482.P8391782599635042935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A006530 (f1 (n - 1) * A109611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118482.P8391782599635042935

/-!
# A118483: Partial sums of primes that are not Chen primes (starting with 1).

The programs for A118483, the canonical program `A118483.P12141014104972374228` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118483 has offset 0).

The definition of A118483 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118483.P12141014104972374228

`A115606(n)+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A118483

/-- `A115606(n)+1` -/
def P12141014104972374228.Spec : Prop :=
  ∀ n, P12141014104972374228.a n = A118483 n

theorem P12141014104972374228.correct : P12141014104972374228.Spec := by
  intro n
  simp only [A118483]

end A118483

/-! ## A118483.P15445597398027831274

`A102540(n)+a(n-1)` with `a(0)=1`
-/

namespace A118483.P15445597398027831274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A102540 n + a (n - 1)

end

end A118483.P15445597398027831274

namespace A118483

/-- `A102540(n)+a(n-1)` -/
def P15445597398027831274.Spec : Prop :=
  ∀ n, P15445597398027831274.a n = A118483 n

end A118483

/-! ## A118483.P12298705009229070255

`∑[A102540(A028310(n))]-42`
-/

namespace A118483.P12298705009229070255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 42

end

end A118483.P12298705009229070255

namespace A118483

/-- `∑[A102540(A028310(n))]-42` -/
def P12298705009229070255.Spec : Prop :=
  ∀ n, P12298705009229070255.a n = A118483 n

end A118483

/-! ## A118483.P13753033260187902816

`abs(xor(A033999(n), A115606(n)))`
-/

namespace A118483.P13753033260187902816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (A033999 n) (A115606 n)|

end

end A118483.P13753033260187902816

namespace A118483

/-- `abs(xor(A033999(n), A115606(n)))` -/
def P13753033260187902816.Spec : Prop :=
  ∀ n, P13753033260187902816.a n = A118483 n

end A118483

/-! ## A118483.P7468877395205691743

`A000040(A118499(n))+a(n-1)` with `a(0)=1`
-/

namespace A118483.P7468877395205691743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 (A118499 n).toNat + a (n - 1)

end

end A118483.P7468877395205691743

namespace A118483

/-- `A000040(A118499(n))+a(n-1)` -/
def P7468877395205691743.Spec : Prop :=
  ∀ n, P7468877395205691743.a n = A118483 n

end A118483

/-!
# A118484: Primes p such that the nearest integer to p * gamma is prime, where gamma is Euler's constant.

The programs for A118484, there is no canonical definition to state claims against.
-/

/-! ## A118484.P1059020194099791734

`p?[∑[A283682(A187772(n+2))]]`
-/

namespace A118484.P1059020194099791734
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283682 (A187772 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A118484.P1059020194099791734

/-!
# A118486: a(n) is the smallest prime occurring in the prime factorization of n! to an odd power.

The programs for A118486, the canonical program `A118486.P5144178606512269279` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118486 has offset 2).

The definition of A118486 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118486.P5144178606512269279

`A094290(gcd(A007283(n), A336510(n+2)))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A118486

/-- `A094290(gcd(A007283(n), A336510(n+2)))` -/
def P5144178606512269279.Spec : Prop :=
  ∀ n, P5144178606512269279.a n = A118486 (n + 2)

theorem P5144178606512269279.correct : P5144178606512269279.Spec := by
  intro n
  simp only [A118486, Nat.add_sub_cancel]

end A118486

/-! ## A118486.P3413292413740649418

`A020639(gcd(A055204(n+2), A055772(n+6)))`
-/

namespace A118486.P3413292413740649418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.gcd (A055204 (n + 2)) (A055772 (n + 6)))

end

end A118486.P3413292413740649418

namespace A118486

/-- `A020639(gcd(A055204(n+2), A055772(n+6)))` -/
def P3413292413740649418.Spec : Prop :=
  ∀ n, P3413292413740649418.a n = A118486 (n + 2)

end A118486

/-! ## A118486.P697824786285932750

`A094290(A336510(n+2))`
-/

namespace A118486.P697824786285932750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094290 (A336510 (n + 2)).toNat

end

end A118486.P697824786285932750

namespace A118486

/-- `A094290(A336510(n+2))` -/
def P697824786285932750.Spec : Prop :=
  ∀ n, P697824786285932750.a n = A118486 (n + 2)

end A118486

/-!
# A118487: Least number of squares that add up to Lucas numbers L(n).

The programs for A118487, there is no canonical definition to state claims against.
-/

/-! ## A118487.P4849218117727946523

`A002828(A000032(n))`
-/

namespace A118487.P4849218117727946523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (A000032 n).toNat

end

end A118487.P4849218117727946523

/-! ## A118487.P10651940586759802029

`A002828(n-∑[a(n-1)-(1-a(n-2))])` with `a(0)=-2, a(1)=2`
-/

namespace A118487.P10651940586759802029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 ((n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A118487.P10651940586759802029

/-!
# A118488: Squares for which the sum of the digits is a triangular number.

The programs for A118488, the canonical program `A118488.P13866739444762926570` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118488 has offset 1).

The definition of A118488 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2505 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118488.P13866739444762926570

`eq[1, A059268(A004159(n))]²`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A118488

/-- `eq[1, A059268(A004159(n))]²` -/
def P13866739444762926570.Spec : Prop :=
  ∀ n, (P13866739444762926570.a n : ℤ) = A118488 (n + 1)

theorem P13866739444762926570.correct : P13866739444762926570.Spec := by
  intro n
  simp only [A118488, Nat.add_sub_cancel]

end A118488

/-! ## A118488.P10474925184023924450

`record[A000290(n)*A010054(A004159(n))]`
-/

namespace A118488.P10474925184023924450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n * A010054 (A004159 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118488.P10474925184023924450

namespace A118488

/-- `record[A000290(n)*A010054(A004159(n))]` -/
def P10474925184023924450.Spec : Prop :=
  ∀ n, P10474925184023924450.a n = A118488 (n + 1)

end A118488

/-! ## A118488.P4286914296126347495

`eq[1, A059268(A004159(n))]^A074828(2*(n+1))`
-/

namespace A118488.P4286914296126347495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (A004159 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) ^ (A074828 (2 * (n + 1)) : ℤ)

end

end A118488.P4286914296126347495

namespace A118488

/-- `eq[1, A059268(A004159(n))]^A074828(2*(n+1))` -/
def P4286914296126347495.Spec : Prop :=
  ∀ n, P4286914296126347495.a n = (A118488 (n + 1) : ℚ)

end A118488

/-! ## A118488.P6292680185956064609

`eq[1, A266213(∑{digits}[n², #])]²`
-/

namespace A118488.P6292680185956064609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266213 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A118488.P6292680185956064609

namespace A118488

/-- `eq[1, A266213(∑{digits}[n², #])]²` -/
def P6292680185956064609.Spec : Prop :=
  ∀ n, (P6292680185956064609.a n : ℤ) = A118488 (n + 1)

end A118488

/-! ## A118488.P13855464627006029979

`eq[A000007(n), A119328(A004159(n))]²`
-/

namespace A118488.P13855464627006029979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119328 (A004159 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2

end

end A118488.P13855464627006029979

namespace A118488

/-- `eq[A000007(n), A119328(A004159(n))]²` -/
def P13855464627006029979.Spec : Prop :=
  ∀ n, (P13855464627006029979.a n : ℤ) = A118488 (n + 1)

end A118488

/-!
# A118489: Squares for which the product of the digits is a triangular number.

The programs for A118489, the canonical program `A118489.P12182930602859449192` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118489 has offset 1).

The definition of A118489 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118489.P12182930602859449192

`eq[1, A074909(∏{digits}[n², #])]²`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A118489

/-- `eq[1, A074909(∏{digits}[n², #])]²` -/
def P12182930602859449192.Spec : Prop :=
  ∀ n, (P12182930602859449192.a n : ℤ) = A118489 (n + 1)

theorem P12182930602859449192.correct : P12182930602859449192.Spec := by
  intro n
  simp only [A118489, Nat.add_sub_cancel]

end A118489

/-! ## A118489.P17870874796797051117

`eq[0, A002262(A053667(n))]²`
-/

namespace A118489.P17870874796797051117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A053667 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A118489.P17870874796797051117

namespace A118489

/-- `eq[0, A002262(A053667(n))]²` -/
def P17870874796797051117.Spec : Prop :=
  ∀ n, (P17870874796797051117.a n : ℤ) = A118489 (n + 1)

end A118489

/-! ## A118489.P3687785631498796862

`eq[1, A002260(A053667(n)+1)]²`
-/

namespace A118489.P3687785631498796862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A053667 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A118489.P3687785631498796862

namespace A118489

/-- `eq[1, A002260(A053667(n)+1)]²` -/
def P3687785631498796862.Spec : Prop :=
  ∀ n, (P3687785631498796862.a n : ℤ) = A118489 (n + 1)

end A118489

/-! ## A118489.P12977170331149085773

`record[A001489(n)^A035214(A053667(n))]`
-/

namespace A118489.P12977170331149085773
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001489 n : ℚ) ^ (A035214 (A053667 n).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118489.P12977170331149085773

namespace A118489

/-- `record[A001489(n)^A035214(A053667(n))]` -/
def P12977170331149085773.Spec : Prop :=
  ∀ n, P12977170331149085773.a n = (A118489 (n + 1) : ℚ)

end A118489

/-! ## A118489.P3057459403532610060

`record[A000290(n)/A297192(A053667(n))]`
-/

namespace A118489.P3057459403532610060
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000290 n : ℚ) / (A297192 (A053667 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118489.P3057459403532610060

namespace A118489

/-- `record[A000290(n)/A297192(A053667(n))]` -/
def P3057459403532610060.Spec : Prop :=
  ∀ n, P3057459403532610060.a n = (A118489 (n + 1) : ℚ)

end A118489

/-!
# A118490: Squares for which both the sum of the digits and the product of the digits is a triangular number.

The programs for A118490, there is no canonical definition to state claims against.
-/

/-! ## A118490.P7229370993951322982

`∩[A118488(n+1), A118489(n+1)]`
-/

namespace A118490.P7229370993951322982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118489 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118490.P7229370993951322982

/-! ## A118490.P1368548890399179820

`A118488(n+5)%A110348(A000040(n+1))`
-/

namespace A118490.P1368548890399179820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A118488 (n + 5)) (A110348 (A000040 (n + 1)).toNat)

end

end A118490.P1368548890399179820

/-!
# A118491: Product of first n Chen primes.

The programs for A118491, there is no canonical definition to state claims against.
-/

/-! ## A118491.P4474445273666552370

`a(n-1)*A109611(n)` with `a(0)=1`
-/

namespace A118491.P4474445273666552370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A109611 n

end

end A118491.P4474445273666552370

/-! ## A118491.P14174117073692343897

`∏[A109611(n+1)]/A109611(n+1)`
-/

namespace A118491.P14174117073692343897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109611 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A109611 (n + 1) : ℚ)

end

end A118491.P14174117073692343897

/-!
# A118492: Number of Gaussian primes with floor(abs(p)) = n.

The programs for A118492, the canonical program `A118492.P3080246394200543970` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118492 has offset 1).

The definition of A118492 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118492.P3080246394200543970

`A077766(n+1)+A079261(n+1)+A000007(n)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A118492

/-- `A077766(n+1)+A079261(n+1)+A000007(n)` -/
def P3080246394200543970.Spec : Prop :=
  ∀ n, P3080246394200543970.a n = A118492 (n + 1)

theorem P3080246394200543970.correct : P3080246394200543970.Spec := by
  intro n
  simp only [A118492, Nat.add_sub_cancel]

end A118492

/-! ## A118492.P7211652760670224500

`A079261(n+1)+Δ[A228234(n+1)]`
-/

namespace A118492.P7211652760670224500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228234 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079261 (n + 1) + (f1 (n + 1) - f1 n)

end

end A118492.P7211652760670224500

namespace A118492

/-- `A079261(n+1)+Δ[A228234(n+1)]` -/
def P7211652760670224500.Spec : Prop :=
  ∀ n, P7211652760670224500.a n = A118492 (n + 1)

end A118492

/-! ## A118492.P2267173101457958941

`Δ[A228235(n+1)-A079261(n+1)]`
-/

namespace A118492.P2267173101457958941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228235 (n + 1) - A079261 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118492.P2267173101457958941

namespace A118492

/-- `Δ[A228235(n+1)-A079261(n+1)]` -/
def P2267173101457958941.Spec : Prop :=
  ∀ n, P2267173101457958941.a n = A118492 (n + 1)

end A118492

/-! ## A118492.P12951090018623302548

`Δ[ceil(A228233(n+1)/2)-A079261(n+1)]`
-/

namespace A118492.P12951090018623302548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A228233 (n + 1) : ℚ) / 2⌉ - A079261 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118492.P12951090018623302548

namespace A118492

/-- `Δ[ceil(A228233(n+1)/2)-A079261(n+1)]` -/
def P12951090018623302548.Spec : Prop :=
  ∀ n, P12951090018623302548.a n = A118492 (n + 1)

end A118492

/-! ## A118492.P4472654026280003043

`Δ[A228234(n+1)+A066490(A136548(n+1))]`
-/

namespace A118492.P4472654026280003043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228234 (n + 1) + A066490 (A136548 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118492.P4472654026280003043

namespace A118492

/-- `Δ[A228234(n+1)+A066490(A136548(n+1))]` -/
def P4472654026280003043.Spec : Prop :=
  ∀ n, P4472654026280003043.a n = A118492 (n + 1)

end A118492

/-! ## A118492.P17385549084968194857

`runs[floor(sqrt(A055025(n+1)))]`
-/

namespace A118492.P17385549084968194857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A055025 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A118492.P17385549084968194857

namespace A118492

/-- `runs[floor(sqrt(A055025(n+1)))]` -/
def P17385549084968194857.Spec : Prop :=
  ∀ n, (P17385549084968194857.a n : ℤ) = A118492 (n + 1)

end A118492

/-! ## A118492.P10159930543190594035

`Δ[A228235(n+1)-A055029((n+1)²)]`
-/

namespace A118492.P10159930543190594035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228235 (n + 1) - A055029 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118492.P10159930543190594035

namespace A118492

/-- `Δ[A228235(n+1)-A055029((n+1)²)]` -/
def P10159930543190594035.Spec : Prop :=
  ∀ n, P10159930543190594035.a n = A118492 (n + 1)

end A118492

/-! ## A118492.P7412786646069945002

`A055029(A086955(n))+Δ[A228234(n+1)]`
-/

namespace A118492.P7412786646069945002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228234 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055029 (A086955 n).toNat + (f1 (n + 1) - f1 n)

end

end A118492.P7412786646069945002

namespace A118492

/-- `A055029(A086955(n))+Δ[A228234(n+1)]` -/
def P7412786646069945002.Spec : Prop :=
  ∀ n, P7412786646069945002.a n = A118492 (n + 1)

end A118492

/-! ## A118492.P16596267530837792714

`runs[A000196(A055025(n+1))]`
-/

namespace A118492.P16596267530837792714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A055025 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A118492.P16596267530837792714

namespace A118492

/-- `runs[A000196(A055025(n+1))]` -/
def P16596267530837792714.Spec : Prop :=
  ∀ n, (P16596267530837792714.a n : ℤ) = A118492 (n + 1)

end A118492

/-!
# A118494: Palindromic primes that are not Chen primes.

The programs for A118494, there is no canonical definition to state claims against.
-/

/-! ## A118494.P3586221097996055445

`∩[A002113(n+1), A102540(n+1)]`
-/

namespace A118494.P3586221097996055445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P3586221097996055445

/-! ## A118494.P12660707811503772319

`∩[A002385(n+1), A102540(n+1)]`
-/

namespace A118494.P12660707811503772319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P12660707811503772319

/-! ## A118494.P7419357880195130989

`∩[A029950(n+1), A102540(n+1)]`
-/

namespace A118494.P7419357880195130989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P7419357880195130989

/-! ## A118494.P17885844545637898965

`∩[A033620(n+1), A102540(n+1)]`
-/

namespace A118494.P17885844545637898965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P17885844545637898965

/-! ## A118494.P8615950212396072588

`∩[A056525(n+1), A102540(n+1)]`
-/

namespace A118494.P8615950212396072588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056525 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P8615950212396072588

/-! ## A118494.P16100361119599722092

`∩[A061917(n+1), A102540(n+1)]`
-/

namespace A118494.P16100361119599722092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P16100361119599722092

/-! ## A118494.P2634451649499458083

`∩[A062687(n+1), A102540(n+1)]`
-/

namespace A118494.P2634451649499458083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P2634451649499458083

/-! ## A118494.P6703750961620481476

`∩[A069217(n+1), A102540(n+1)]`
-/

namespace A118494.P6703750961620481476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P6703750961620481476

/-! ## A118494.P3067999989648071688

`∩[A071251(n+1), A102540(n+1)]`
-/

namespace A118494.P3067999989648071688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P3067999989648071688

/-! ## A118494.P16557460795381341709

`∩[A072299(n+1), A102540(n+1)]`
-/

namespace A118494.P16557460795381341709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072299 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118494.P16557460795381341709

/-!
# A118495: Chen primes written backwards.

The programs for A118495, there is no canonical definition to state claims against.
-/

/-! ## A118495.P13110943324023683653

`A004086(Δ[A118482(n)])`
-/

namespace A118495.P13110943324023683653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118482 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (f1 (n + 1) - f1 n).toNat

end

end A118495.P13110943324023683653

/-! ## A118495.P1177461720205727386

`A071786(A139690(n+1)-2)`
-/

namespace A118495.P1177461720205727386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071786 (A139690 (n + 1) - 2).toNat

end

end A118495.P1177461720205727386

/-! ## A118495.P12393107665065157138

`A347400(A109611(n+1))`
-/

namespace A118495.P12393107665065157138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347400 (A109611 (n + 1)).toNat

end

end A118495.P12393107665065157138

/-!
# A118496: Reverse digits of largest Chen primes, append to sequence if result is larger Chen prime then previous one with reverse digits.

The programs for A118496, there is no canonical definition to state claims against.
-/

/-! ## A118496.P4680086540735923353

`∩[A023803(n+1), A098922(n+1)]`
-/

namespace A118496.P4680086540735923353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098922 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118496.P4680086540735923353

/-! ## A118496.P14066962606324217148

`∩[A090933(n+1), A178158(n+1)]`
-/

namespace A118496.P14066962606324217148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090933 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118496.P14066962606324217148

/-! ## A118496.P7349895151560322744

`∩[A098922(n+1), A175584(n+1)]`
-/

namespace A118496.P7349895151560322744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098922 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118496.P7349895151560322744

/-! ## A118496.P9557830546435909591

`∩[A098922(n+1), A203565(n+1)]`
-/

namespace A118496.P9557830546435909591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098922 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203565 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118496.P9557830546435909591

/-!
# A118497: Primes that are not Chen primes written backwards.

The programs for A118497, there is no canonical definition to state claims against.
-/

/-! ## A118497.P11608465936632698108

`A004086(Δ[A115606(n)])`
-/

namespace A118497.P11608465936632698108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115606 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (f1 (n + 1) - f1 n).toNat

end

end A118497.P11608465936632698108

/-! ## A118497.P904209135752292202

`A004087(A118499(n+1))`
-/

namespace A118497.P904209135752292202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004087 (A118499 (n + 1)).toNat

end

end A118497.P904209135752292202

/-! ## A118497.P9824357681612512300

`A188649(A102540(n+1))`
-/

namespace A118497.P9824357681612512300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188649 (A102540 (n + 1)).toNat

end

end A118497.P9824357681612512300

/-! ## A118497.P16611402748902075962

`A004093(5*A102540(n+1))`
-/

namespace A118497.P16611402748902075962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004093 (5 * A102540 (n + 1)).toNat

end

end A118497.P16611402748902075962

/-! ## A118497.P3199504590905096694

`A071786(or(1, A102540(n+1)))`
-/

namespace A118497.P3199504590905096694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071786 (Int.lor 1 (A102540 (n + 1))).toNat

end

end A118497.P3199504590905096694

/-!
# A118499: Numbers k such that the k-th prime number is not a Chen prime.

The programs for A118499, the canonical program `A118499.P7132595038126408983` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118499 has offset 1).

The definition of A118499 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5615 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118499.P7132595038126408983

`eq[0, A106667(1+n)]+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A118499

/-- `eq[0, A106667(1+n)]+1` -/
def P7132595038126408983.Spec : Prop :=
  ∀ n, (P7132595038126408983.a n : ℤ) = A118499 (n + 1)

theorem P7132595038126408983.correct : P7132595038126408983.Spec := by
  intro n
  simp only [A118499, Nat.add_sub_cancel]

end A118499

/-! ## A118499.P7273656529957069238

`A000720(A102540(1+n))`
-/

namespace A118499.P7273656529957069238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A102540 (1 + n)).toNat

end

end A118499.P7273656529957069238

namespace A118499

/-- `A000720(A102540(1+n))` -/
def P7273656529957069238.Spec : Prop :=
  ∀ n, P7273656529957069238.a n = A118499 (n + 1)

end A118499

/-! ## A118499.P13417467636239956563

`lt[2, A001222(A028815(n)+1)]`
-/

namespace A118499.P13417467636239956563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A028815 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118499.P13417467636239956563

namespace A118499

/-- `lt[2, A001222(A028815(n)+1)]` -/
def P13417467636239956563.Spec : Prop :=
  ∀ n, (P13417467636239956563.a n : ℤ) = A118499 (n + 1)

end A118499

/-! ## A118499.P14403865302100952364

`∑{d}[A102540(n+1), A061395(#)]`
-/

namespace A118499.P14403865302100952364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102540 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A118499.P14403865302100952364

namespace A118499

/-- `∑{d}[A102540(n+1), A061395(#)]` -/
def P14403865302100952364.Spec : Prop :=
  ∀ n, P14403865302100952364.a n = A118499 (n + 1)

end A118499

/-! ## A118499.P9261129732227975884

`lt[2, A001222(A008578(n+1)+2)]`
-/

namespace A118499.P9261129732227975884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008578 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118499.P9261129732227975884

namespace A118499

/-- `lt[2, A001222(A008578(n+1)+2)]` -/
def P9261129732227975884.Spec : Prop :=
  ∀ n, (P9261129732227975884.a n : ℤ) = A118499 (n + 1)

end A118499

/-! ## A118499.P5382785792053293684

`lt[2, A001222(A175787(n+1)+2)]`
-/

namespace A118499.P5382785792053293684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A175787 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118499.P5382785792053293684

namespace A118499

/-- `lt[2, A001222(A175787(n+1)+2)]` -/
def P5382785792053293684.Spec : Prop :=
  ∀ n, (P5382785792053293684.a n : ℤ) = A118499 (n + 1)

end A118499

/-! ## A118499.P8705051102213207878

`lt[2, A001222(A008864(n+1)+1)]+1`
-/

namespace A118499.P8705051102213207878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008864 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A118499.P8705051102213207878

namespace A118499

/-- `lt[2, A001222(A008864(n+1)+1)]+1` -/
def P8705051102213207878.Spec : Prop :=
  ∀ n, (P8705051102213207878.a n : ℤ) = A118499 (n + 1)

end A118499

/-! ## A118499.P16925397740972044003

`lt[2, A001222(A000040(n+1)+2)]+1`
-/

namespace A118499.P16925397740972044003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A000040 (n + 1) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A118499.P16925397740972044003

namespace A118499

/-- `lt[2, A001222(A000040(n+1)+2)]+1` -/
def P16925397740972044003.Spec : Prop :=
  ∀ n, (P16925397740972044003.a n : ℤ) = A118499 (n + 1)

end A118499

/-! ## A118499.P12025158033379293833

`A066328(A102540(n+1))`
-/

namespace A118499.P12025158033379293833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A102540 (n + 1)).toNat

end

end A118499.P12025158033379293833

namespace A118499

/-- `A066328(A102540(n+1))` -/
def P12025158033379293833.Spec : Prop :=
  ∀ n, P12025158033379293833.a n = A118499 (n + 1)

end A118499

/-! ## A118499.P6322494716277509436

`A061395(2*A102540(n+1))`
-/

namespace A118499.P6322494716277509436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A102540 (n + 1)).toNat

end

end A118499.P6322494716277509436

namespace A118499

/-- `A061395(2*A102540(n+1))` -/
def P6322494716277509436.Spec : Prop :=
  ∀ n, P6322494716277509436.a n = A118499 (n + 1)

end A118499

/-! ## A118499.P1352831111763234545

`lt[2, A001222(p?[A167171(n+1)]+2)]+1`
-/

namespace A118499.P1352831111763234545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167171 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A118499.P1352831111763234545

namespace A118499

/-- `lt[2, A001222(p?[A167171(n+1)]+2)]+1` -/
def P1352831111763234545.Spec : Prop :=
  ∀ n, (P1352831111763234545.a n : ℤ) = A118499 (n + 1)

end A118499

/-! ## A118499.P9129107612339264322

`A065770(A102540(n+1))`
-/

namespace A118499.P9129107612339264322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065770 (A102540 (n + 1)).toNat

end

end A118499.P9129107612339264322

namespace A118499

/-- `A065770(A102540(n+1))` -/
def P9129107612339264322.Spec : Prop :=
  ∀ n, P9129107612339264322.a n = A118499 (n + 1)

end A118499

/-! ## A118499.P18283895376386682860

`A056239(A102540(n+1))`
-/

namespace A118499.P18283895376386682860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A102540 (n + 1)).toNat

end

end A118499.P18283895376386682860

namespace A118499

/-- `A056239(A102540(n+1))` -/
def P18283895376386682860.Spec : Prop :=
  ∀ n, P18283895376386682860.a n = A118499 (n + 1)

end A118499

/-! ## A118499.P10217449304427433042

`A036234(A102540(n+1)-1)`
-/

namespace A118499.P10217449304427433042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A102540 (n + 1) - 1).toNat

end

end A118499.P10217449304427433042

namespace A118499

/-- `A036234(A102540(n+1)-1)` -/
def P10217449304427433042.Spec : Prop :=
  ∀ n, P10217449304427433042.a n = A118499 (n + 1)

end A118499

/-! ## A118499.P14889591854886850154

`A055396(or(1, A102540(n+1)))`
-/

namespace A118499.P14889591854886850154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (Int.lor 1 (A102540 (n + 1))).toNat

end

end A118499.P14889591854886850154

namespace A118499

/-- `A055396(or(1, A102540(n+1)))` -/
def P14889591854886850154.Spec : Prop :=
  ∀ n, P14889591854886850154.a n = A118499 (n + 1)

end A118499

/-! ## A118499.P6264519284095858196

`lt[2, A001222(record[A014963(n+1)]+2)]`
-/

namespace A118499.P6264519284095858196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118499.P6264519284095858196

namespace A118499

/-- `lt[2, A001222(record[A014963(n+1)]+2)]` -/
def P6264519284095858196.Spec : Prop :=
  ∀ n, (P6264519284095858196.a n : ℤ) = A118499 (n + 1)

end A118499

