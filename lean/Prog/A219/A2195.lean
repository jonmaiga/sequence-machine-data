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
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A219500: Number of n X 6 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..1 n X 6 array.

The programs for A219500, the canonical program `A219500.P11503876786623290171` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219500 has offset 1).

The definition of A219500 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219500.P11503876786623290171

`ogf((6-25x+59x^2-77x^3+46x^4-10x^6+x^7+x^8)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219500

/-- `ogf((6-25x+59x^2-77x^3+46x^4-10x^6+x^7+x^8)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P11503876786623290171.Spec : Prop :=
  ∀ n, P11503876786623290171.a n = A219500 (n + 1)

theorem P11503876786623290171.correct : P11503876786623290171.Spec := by
  intro n
  simp only [A219500, Nat.add_sub_cancel]

end A219500

/-! ## A219500.P316873577488969321

`A219502(A166136(n+4))`
-/

namespace A219500.P316873577488969321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219502 (A166136 (n + 4)).toNat

end

end A219500.P316873577488969321

namespace A219500

/-- `A219502(A166136(n+4))` -/
def P316873577488969321.Spec : Prop :=
  ∀ n, P316873577488969321.a n = A219500 (n + 1)

end A219500

/-! ## A219500.P6045624024051244785

`A219502(A374007(n+1))`
-/

namespace A219500.P6045624024051244785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219502 (A374007 (n + 1)).toNat

end

end A219500.P6045624024051244785

namespace A219500

/-- `A219502(A374007(n+1))` -/
def P6045624024051244785.Spec : Prop :=
  ∀ n, P6045624024051244785.a n = A219500 (n + 1)

end A219500

/-!
# A219501: Number of n X 7 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..1 n X 7 array.

The programs for A219501, there is no canonical definition to state claims against.
-/

/-! ## A219501.P12436560004660434410

`A219502(eq[11, A066657(n)])`
-/

namespace A219501.P12436560004660434410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219502 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219501.P12436560004660434410

/-! ## A219501.P12969005255578161833

`A219502(A374008(n+1))`
-/

namespace A219501.P12969005255578161833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219502 (A374008 (n + 1)).toNat

end

end A219501.P12969005255578161833

/-!
# A219502: T(n,k)=Number of nXk arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..1 nXk array.

The programs for A219502, there is no canonical definition to state claims against.
-/

/-! ## A219502.P6599119016047291813

`A161358(A219299(n+1))`
-/

namespace A219502.P6599119016047291813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161358 (A219299 (n + 1)).toNat

end

end A219502.P6599119016047291813

/-! ## A219502.P17430880205467380472

`A117707(A219816(n+1)+2)`
-/

namespace A219502.P17430880205467380472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A219816 (n + 1) + 2).toNat

end

end A219502.P17430880205467380472

/-! ## A219502.P1975415718689576655

`A323484(2^A219704(n+1))`
-/

namespace A219502.P1975415718689576655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323484 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A219704 (n + 1) : ℤ))).toNat

end

end A219502.P1975415718689576655

/-! ## A219502.P2449976422234013580

`A196238(A173881(n)+round(sqrt(n²+1)))`
-/

namespace A219502.P2449976422234013580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196238 (A173881 n + SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A219502.P2449976422234013580

/-! ## A219502.P17306744138248743605

`A323466(A198982(n+1))`
-/

namespace A219502.P17306744138248743605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323466 (A198982 (n + 1)).toNat

end

end A219502.P17306744138248743605

/-!
# A219503: Expansion of e.g.f. Sum_{n>=0} (n+1)^(n-1) * sinh(x)^n / n!.

The programs for A219503, there is no canonical definition to state claims against.
-/

/-! ## A219503.P8099491825439663182

`∑{#}[n, (#+1)^(#-1)*A136630(C(n+1, 2)+#)]`
-/

namespace A219503.P8099491825439663182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℚ) ^ ((k : ℤ) - 1 : ℤ) * (A136630 (Nat.choose (n + 1) 2 + k) : ℚ)

end

end A219503.P8099491825439663182

/-! ## A219503.P14496816832839155789

`A008621(∑[A052599(n)])`
-/

namespace A219503.P14496816832839155789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052599 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A219503.P14496816832839155789

/-!
# A219504: E.g.f.: Sum_{n>=0} a(n) * (cos(n*x)-sin(n*x)) * x^n/n! = 1/(1-x).

The programs for A219504, there is no canonical definition to state claims against.
-/

/-! ## A219504.P9014643802005667149

`A398503(2^∑[n])`
-/

namespace A219504.P9014643802005667149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398503 (2 ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A219504.P9014643802005667149

/-!
# A219505: Numbers that are arithmetic mean of 5 successive primes.

The programs for A219505, there is no canonical definition to state claims against.
-/

/-! ## A219505.P1982199644684455912

`A298102(1+n)+2`
-/

namespace A219505.P1982199644684455912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298102 (1 + n) + 2

end

end A219505.P1982199644684455912

/-! ## A219505.P8988392246820306969

`A009056(A298102(1+n))`
-/

namespace A219505.P8988392246820306969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A298102 (1 + n)).toNat

end

end A219505.P8988392246820306969

/-!
# A219506: Pierce expansion of 2 - sqrt(3).

The programs for A219506, there is no canonical definition to state claims against.
-/

/-! ## A219506.P411071068382565531

`A016064(3^floor(n/2))+2*n%2`
-/

namespace A219506.P411071068382565531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016064 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat + ((2 * (n % 2) : ℕ) : ℤ)

end

end A219506.P411071068382565531

/-! ## A219506.P18222135742958800656

`A003500(A108411(n))-A033999(n)`
-/

namespace A219506.P18222135742958800656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 (A108411 n).toNat - A033999 n

end

end A219506.P18222135742958800656

/-! ## A219506.P12160513950663362575

`A033999(n+1)+A003500(A108411(n))`
-/

namespace A219506.P12160513950663362575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (n + 1) + A003500 (A108411 n).toNat

end

end A219506.P12160513950663362575

/-! ## A219506.P12901839398946881621

`A309040(A166450(n+2))`
-/

namespace A219506.P12901839398946881621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309040 (A166450 (n + 2)).toNat

end

end A219506.P12901839398946881621

/-!
# A219507: Pierce expansion of (5 - sqrt(21))/2.

The programs for A219507, there is no canonical definition to state claims against.
-/

/-! ## A219507.P17153827059692148829

`A003501(A108411(n))-A033999(n)`
-/

namespace A219507.P17153827059692148829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003501 (A108411 n).toNat - A033999 n

end

end A219507.P17153827059692148829

/-!
# A219509: Pierce expansion of 40 - 16*sqrt(6).

The programs for A219509, there is no canonical definition to state claims against.
-/

/-! ## A219509.P13590055745189696006

`A106151(2*A219511(n))`
-/

namespace A219509.P13590055745189696006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106151 (2 * A219511 n).toNat

end

end A219509.P13590055745189696006

/-!
# A219510: Pierce expansion of 84 - 48*sqrt(3).

The programs for A219510, there is no canonical definition to state claims against.
-/

/-! ## A219510.P17206529841319970588

`A308301(A149794(n+1))`
-/

namespace A219510.P17206529841319970588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308301 (A149794 (n + 1)).toNat

end

end A219510.P17206529841319970588

/-!
# A219511: Pierce expansion of 144 - 64*sqrt(5).

The programs for A219511, there is no canonical definition to state claims against.
-/

/-! ## A219511.P3788510819983482321

`A256701(A255457(n))`
-/

namespace A219511.P3788510819983482321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256701 (A255457 n).toNat

end

end A219511.P3788510819983482321

/-!
# A219512: Triangle of third-order Eulerian numbers: 3-Stirling permutations enumerated by ascents.

The programs for A219512, there is no canonical definition to state claims against.
-/

/-! ## A219512.P17488399419184382782

`(3*row(n)+1-col(n))*T(n-1,k-1)+(col(n)+1)*T(n-1,k)` with `a(0)=1`
-/

namespace A219512.P17488399419184382782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((3 * SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triCol n + 1 : ℤ) * SequenceMachineLib.triUp a n

end

end A219512.P17488399419184382782

/-!
# A219513: Number of n X n arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X n array.

The programs for A219513, there is no canonical definition to state claims against.
-/

/-! ## A219513.P5468375759136077144

`A219519(∑[4*n]+1)`
-/

namespace A219513.P5468375759136077144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219513.P5468375759136077144

/-! ## A219513.P6870398299382480540

`record[A219519(Δ[A235355(n)])]`
-/

namespace A219513.P6870398299382480540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219513.P6870398299382480540

/-! ## A219513.P11201842601876124583

`record[A003982(n)*A219519(n+1)]`
-/

namespace A219513.P11201842601876124583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A219519 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219513.P11201842601876124583

/-! ## A219513.P13303888058816398425

`record[gcd(A003987(n), A219519(n+1))]`
-/

namespace A219513.P13303888058816398425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A219519 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219513.P13303888058816398425

/-!
# A219514: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 3 array.

The programs for A219514, the canonical program `A219514.P202859629153547268` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219514 has offset 1).

The definition of A219514 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219514.P14211381790245758976

`ogf((3-11x+21x^2-23x^3+17x^4-9x^5+5x^6-2x^7)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219514.P14211381790245758976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -11, 21, -23, 17, -9, 5, -2] [1, -5, 10, -10, 5, -1] n

end

end A219514.P14211381790245758976

namespace A219514

/-- `ogf((3-11x+21x^2-23x^3+17x^4-9x^5+5x^6-2x^7)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P14211381790245758976.Spec : Prop :=
  ∀ n, P14211381790245758976.a n = A219514 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14211381790245758976.correct : P14211381790245758976.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219514, Nat.add_sub_cancel, A219514.P14211381790245758976.a, A219514.P202859629153547268.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219514

/-! ## A219514.P202859629153547268

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=4, a(2)=11, a(3)=22, a(4)=42, a(5)=74, a(6)=124, a(7)=199`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219514

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P202859629153547268.Spec : Prop :=
  ∀ n, P202859629153547268.a n = A219514 (n + 1)

theorem P202859629153547268.correct : P202859629153547268.Spec := by
  intro n
  simp only [A219514, Nat.add_sub_cancel]

end A219514

/-! ## A219514.P2802920371158320411

`A219519(∑[3+n]+1)`
-/

namespace A219514.P2802920371158320411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219514.P2802920371158320411

namespace A219514

/-- `A219519(∑[3+n]+1)` -/
def P2802920371158320411.Spec : Prop :=
  ∀ n, P2802920371158320411.a n = A219514 (n + 1)

end A219514

/-!
# A219515: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 4 array.

The programs for A219515, the canonical program `A219515.P15052630686265908933` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219515 has offset 1).

The definition of A219515 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219515.P15052630686265908933

`ogf((4-31x+123x^2-304x^3+523x^4-660x^5+655x^6-528x^7+357x^8-217x^9+156x^10-128x^11+74x^12-15x^13-3x^14)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219515

/-- `ogf((4-31x+123x^2-304x^3+523x^4-660x^5+655x^6-528x^7+357x^8-217x^9+156x^10-128x^11+74x^12-15x^13-3x^14)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P15052630686265908933.Spec : Prop :=
  ∀ n, P15052630686265908933.a n = A219515 (n + 1)

theorem P15052630686265908933.correct : P15052630686265908933.Spec := by
  intro n
  simp only [A219515, Nat.add_sub_cancel]

end A219515

/-! ## A219515.P16468783663320057507

`A219519(∑[n+4]+3)`
-/

namespace A219515.P16468783663320057507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A219515.P16468783663320057507

namespace A219515

/-- `A219519(∑[n+4]+3)` -/
def P16468783663320057507.Spec : Prop :=
  ∀ n, P16468783663320057507.a n = A219515 (n + 1)

end A219515

/-!
# A219516: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX5 array.

The programs for A219516, there is no canonical definition to state claims against.
-/

/-! ## A219516.P12964765364896122585

`A219519(∑[n+6]+5-n)`
-/

namespace A219516.P12964765364896122585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (∑ j ∈ Finset.range (n + 1), f1 j + 5 - n)

end

end A219516.P12964765364896122585

/-!
# A219517: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX6 array.

The programs for A219517, there is no canonical definition to state claims against.
-/

/-! ## A219517.P12795903795647969236

`A219519(A052905(n+3))`
-/

namespace A219517.P12795903795647969236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (A052905 (n + 3)).toNat

end

end A219517.P12795903795647969236

/-!
# A219518: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX7 array.

The programs for A219518, there is no canonical definition to state claims against.
-/

/-! ## A219518.P10502109345954962015

`A219519(A055999(n+4))`
-/

namespace A219518.P10502109345954962015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (A055999 (n + 4)).toNat

end

end A219518.P10502109345954962015

/-!
# A219520: Number of 3 X n arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 3 X n array.

The programs for A219520, the canonical program `A219520.P5775065320181963062` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219520 has offset 1).

The definition of A219520 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219520.P12267717282565194935

`ogf((4-14x+21x^2-11x^3-7x^4+11x^5-4x^7+x^8)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219520.P12267717282565194935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -14, 21, -11, -7, 11, 0, -4, 1] [1, -5, 10, -10, 5, -1] n

end

end A219520.P12267717282565194935

namespace A219520

/-- `ogf((4-14x+21x^2-11x^3-7x^4+11x^5-4x^7+x^8)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12267717282565194935.Spec : Prop :=
  ∀ n, P12267717282565194935.a n = A219520 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12267717282565194935.correct : P12267717282565194935.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219520, Nat.add_sub_cancel, A219520.P12267717282565194935.a, A219520.P5775065320181963062.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219520

/-! ## A219520.P5775065320181963062

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=4, a(1)=6, a(2)=11, a(3)=24, a(4)=43, a(5)=70, a(6)=111, a(7)=172, a(8)=260`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219520

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P5775065320181963062.Spec : Prop :=
  ∀ n, P5775065320181963062.a n = A219520 (n + 1)

theorem P5775065320181963062.correct : P5775065320181963062.Spec := by
  intro n
  simp only [A219520, Nat.add_sub_cancel]

end A219520

/-! ## A219520.P8562541155654072462

`A219519(∑[n+2]+4)`
-/

namespace A219520.P8562541155654072462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219520.P8562541155654072462

namespace A219520

/-- `A219519(∑[n+2]+4)` -/
def P8562541155654072462.Spec : Prop :=
  ∀ n, P8562541155654072462.a n = A219520 (n + 1)

end A219520

/-!
# A219521: Number of 4Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 4Xn array.

The programs for A219521, there is no canonical definition to state claims against.
-/

/-! ## A219521.P8933218243555354106

`A219519(∑[n+3]+7)`
-/

namespace A219521.P8933218243555354106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219521.P8933218243555354106

/-!
# A219522: Number of 5Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 5Xn array.

The programs for A219522, there is no canonical definition to state claims against.
-/

/-! ## A219522.P5392127682819767713

`A219519(A167499(n+3))`
-/

namespace A219522.P5392127682819767713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (A167499 (n + 3)).toNat

end

end A219522.P5392127682819767713

/-!
# A219523: Number of 6Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 6Xn array.

The programs for A219523, there is no canonical definition to state claims against.
-/

/-! ## A219523.P9343700424531400690

`A219519(A166136(n+4))`
-/

namespace A219523.P9343700424531400690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (A166136 (n + 4)).toNat

end

end A219523.P9343700424531400690

/-!
# A219524: Number of 7Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 7Xn array.

The programs for A219524, there is no canonical definition to state claims against.
-/

/-! ## A219524.P12038474020505463713

`A219519(A302537(n)+27)`
-/

namespace A219524.P12038474020505463713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219519 (A302537 n + 27).toNat

end

end A219524.P12038474020505463713

/-!
# A219525: T(n,k)=Sum of neighbor maps: log base 2 of the number of nXk binary arrays indicating the locations of corresponding elements equal to the sum mod 2 of their king-move neighbors in a random 0..1 nXk array.

The programs for A219525, the canonical program `A219525.P10729600545499588284` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219525 has offset 1).

The definition of A219525 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219525.P10729600545499588284

`A003991(1+n)-A178952(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A219525

/-- `A003991(1+n)-A178952(n+1)` -/
def P10729600545499588284.Spec : Prop :=
  ∀ n, P10729600545499588284.a n = A219525 (n + 1)

theorem P10729600545499588284.correct : P10729600545499588284.Spec := by
  intro n
  simp only [A219525, Nat.add_sub_cancel]

end A219525

/-! ## A219525.P11387458527365341569

`A086416(A247714(n))-A178952(n+1)`
-/

namespace A219525.P11387458527365341569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086416 (A247714 n).toNat - A178952 (n + 1)

end

end A219525.P11387458527365341569

namespace A219525

/-- `A086416(A247714(n))-A178952(n+1)` -/
def P11387458527365341569.Spec : Prop :=
  ∀ n, P11387458527365341569.a n = A219525 (n + 1)

end A219525

/-! ## A219525.P8588974405496164198

`A002265(A098352(n+1))-A178952(n+1)`
-/

namespace A219525.P8588974405496164198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A098352 (n + 1)).toNat - A178952 (n + 1)

end

end A219525.P8588974405496164198

namespace A219525

/-- `A002265(A098352(n+1))-A178952(n+1)` -/
def P8588974405496164198.Spec : Prop :=
  ∀ n, P8588974405496164198.a n = A219525 (n + 1)

end A219525

/-! ## A219525.P10322325929872119541

`∏{e}[A036561(n), A117571(#)]`
-/

namespace A219525.P10322325929872119541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A117571 (Nat.factorization (f1 n).natAbs p)

end

end A219525.P10322325929872119541

namespace A219525

/-- `∏{e}[A036561(n), A117571(#)]` -/
def P10322325929872119541.Spec : Prop :=
  ∀ n, P10322325929872119541.a n = A219525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10322325929872119541.correct : P10322325929872119541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219525] [A219525.P10322325929872119541.f1, A219525.P10322325929872119541.a, A219525.P10729600545499588284.a] [A003991, A003991.P6365127437582401781.a, A036561, A036561.P15934191307956815672.a, A117571, A117571.P8155775988359818362.a, A178952, A178952.P16316959360273851306.f1, A178952.P16316959360273851306.a]

end A219525

/-! ## A219525.P17704523698743708112

`A181988(A054582(n))-A178952(n+1)`
-/

namespace A219525.P17704523698743708112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181988 (A054582 n).toNat - A178952 (n + 1)

end

end A219525.P17704523698743708112

namespace A219525

/-- `A181988(A054582(n))-A178952(n+1)` -/
def P17704523698743708112.Spec : Prop :=
  ∀ n, P17704523698743708112.a n = A219525 (n + 1)

end A219525

/-! ## A219525.P16091523383380330600

`∏{e}[A175840(n), A117571(#)]`
-/

namespace A219525.P16091523383380330600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175840 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A117571 (Nat.factorization (f1 n).natAbs p)

end

end A219525.P16091523383380330600

namespace A219525

/-- `∏{e}[A175840(n), A117571(#)]` -/
def P16091523383380330600.Spec : Prop :=
  ∀ n, P16091523383380330600.a n = A219525 (n + 1)

end A219525

/-! ## A219525.P9565090156851824132

`A000005(A036561(n))-A178952(n+1)`
-/

namespace A219525.P9565090156851824132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A036561 n).toNat - A178952 (n + 1)

end

end A219525.P9565090156851824132

namespace A219525

/-- `A000005(A036561(n))-A178952(n+1)` -/
def P9565090156851824132.Spec : Prop :=
  ∀ n, P9565090156851824132.a n = A219525 (n + 1)

end A219525

/-! ## A219525.P13310798675493089545

`A000005(A175840(n))-A178952(n+1)`
-/

namespace A219525.P13310798675493089545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A175840 n).toNat - A178952 (n + 1)

end

end A219525.P13310798675493089545

namespace A219525

/-- `A000005(A175840(n))-A178952(n+1)` -/
def P13310798675493089545.Spec : Prop :=
  ∀ n, P13310798675493089545.a n = A219525 (n + 1)

end A219525

/-!
# A219526: Number of 3 x 3 squares filled by 9 consecutive primes prime(n) to prime(n+8) such that sums along rows, columns and diagonals are primes.

The programs for A219526, there is no canonical definition to state claims against.
-/

/-! ## A219526.P5060792412675900238

`8*A097231(n+2)`
-/

namespace A219526.P5060792412675900238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A097231 (n + 2)

end

end A219526.P5060792412675900238

/-! ## A219526.P9406456415433162297

`A008590(A097231(2+n))`
-/

namespace A219526.P9406456415433162297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008590 (A097231 (2 + n)).toNat

end

end A219526.P9406456415433162297

/-! ## A219526.P11398714209039293926

`Δ[A004771(∑[A097231(n+1)])]`
-/

namespace A219526.P11398714209039293926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097231 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219526.P11398714209039293926

/-! ## A219526.P7265122388597420100

`Δ[A017089(∑[A097231(n+1)])]`
-/

namespace A219526.P7265122388597420100
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097231 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219526.P7265122388597420100

/-! ## A219526.P1547162745653019340

`Δ[A017137(∑[A097231(n+1)])]`
-/

namespace A219526.P1547162745653019340
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097231 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017137 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219526.P1547162745653019340

/-!
# A219527: a(n) = (6*n^2 + 7*n - 9 + 2*n^3)/12 - (-1)^n*(n+1)/4.

The programs for A219527, the canonical program `A219527.P7780001957700701600` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219527 has offset 1).

The definition of A219527 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A219527.anchor (n : ℕ) : (A219527 (n + 1) : ℚ) = ((6 * (n + 1) ^ 2 + 7 * (n + 1) : ℤ) - 9 + (2 * (n + 1) ^ 3 : ℤ) : ℚ) / 12 - ((-1) ^ (n + 1) * (n + 2 : ℤ) : ℚ) / 4` in `Proof.A219.A219527`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219527.P7780001957700701600

`(6*(n+1)²+7*(n+1)-9+2*(n+1)^3)/12-(-1)^(n+1)*(n+2)/4`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219527

/-- `(6*(n+1)²+7*(n+1)-9+2*(n+1)^3)/12-(-1)^(n+1)*(n+2)/4` -/
def P7780001957700701600.Spec : Prop :=
  ∀ n, P7780001957700701600.a n = (A219527 (n + 1) : ℚ)

end A219527

/-! ## A219527.P6728271811939764238

`∑[(or(1, n)+1)²/2]-1`
-/

namespace A219527.P6728271811939764238
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 1 n + 1) ^ 2 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A219527.P6728271811939764238

namespace A219527

/-- `∑[(or(1, n)+1)²/2]-1` -/
def P6728271811939764238.Spec : Prop :=
  ∀ n, P6728271811939764238.a n = (A219527 (n + 1) : ℚ)

end A219527

/-! ## A219527.P8674339292042652463

`∑[2*∑[log2(gcd(2, n))]²]-1`
-/

namespace A219527.P8674339292042652463
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A219527.P8674339292042652463

namespace A219527

/-- `∑[2*∑[log2(gcd(2, n))]²]-1` -/
def P8674339292042652463.Spec : Prop :=
  ∀ n, P8674339292042652463.a n = (A219527 (n + 1) : ℝ)

end A219527

/-! ## A219527.P14031885946744516641

`∑[and(n+2, -2)²/2]-1`
-/

namespace A219527.P14031885946744516641
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n + 2 : ℤ) (-2) ^ 2 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A219527.P14031885946744516641

namespace A219527

/-- `∑[and(n+2, -2)²/2]-1` -/
def P14031885946744516641.Spec : Prop :=
  ∀ n, P14031885946744516641.a n = (A219527 (n + 1) : ℚ)

end A219527

/-! ## A219527.P17322256610608338804

`∑[2*∑[(n+1)%2]²]-1`
-/

namespace A219527.P17322256610608338804
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A219527.P17322256610608338804

namespace A219527

/-- `∑[2*∑[(n+1)%2]²]-1` -/
def P17322256610608338804.Spec : Prop :=
  ∀ n, P17322256610608338804.a n = A219527 (n + 1)

end A219527

/-! ## A219527.P12682155442040498684

`or(1, a(n-2)+(n+1)²)` with `a(0)=1, a(1)=3`
-/

namespace A219527.P12682155442040498684
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.lor 1 (a (n - 2) + (n + 1) ^ 2)

end

end A219527.P12682155442040498684

namespace A219527

/-- `or(1, a(n-2)+(n+1)²)` -/
def P12682155442040498684.Spec : Prop :=
  ∀ n, (P12682155442040498684.a n : ℤ) = A219527 (n + 1)

end A219527

/-! ## A219527.P3052357513027357356

`2*∑[∑[1-a(n-1)]²]-1` with `a(0)=1`
-/

namespace A219527.P3052357513027357356
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A219527.P3052357513027357356

namespace A219527

/-- `2*∑[∑[1-a(n-1)]²]-1` -/
def P3052357513027357356.Spec : Prop :=
  ∀ n, P3052357513027357356.a n = A219527 (n + 1)

end A219527

/-! ## A219527.P18007212003620764276

`∑[∑[2-a(n-1)]²]/2-1` with `a(0)=2`
-/

namespace A219527.P18007212003620764276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  2 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2 - 1

end

end A219527.P18007212003620764276

namespace A219527

/-- `∑[∑[2-a(n-1)]²]/2-1` -/
def P18007212003620764276.Spec : Prop :=
  ∀ n, P18007212003620764276.a n = (A219527 (n + 1) : ℚ)

end A219527

/-! ## A219527.P3931559340874102866

`abs(1-A168380(n+1))`
-/

namespace A219527.P3931559340874102866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A168380 (n + 1)|

end

end A219527.P3931559340874102866

namespace A219527

/-- `abs(1-A168380(n+1))` -/
def P3931559340874102866.Spec : Prop :=
  ∀ n, P3931559340874102866.a n = A219527 (n + 1)

end A219527

/-! ## A219527.P9042220335837726063

`A093907(n)+a(n-1)` with `a(0)=1`
-/

namespace A219527.P9042220335837726063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A093907 n + a (n - 1)

end

end A219527.P9042220335837726063

namespace A219527

/-- `A093907(n)+a(n-1)` -/
def P9042220335837726063.Spec : Prop :=
  ∀ n, P9042220335837726063.a n = A219527 (n + 1)

end A219527

/-! ## A219527.P16597946062956390741

`∑[A000982(A040001(n)+n)]`
-/

namespace A219527.P16597946062956390741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 (A040001 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219527.P16597946062956390741

namespace A219527

/-- `∑[A000982(A040001(n)+n)]` -/
def P16597946062956390741.Spec : Prop :=
  ∀ n, P16597946062956390741.a n = A219527 (n + 1)

end A219527

/-! ## A219527.P5910122235241233794

`∑[fp[A056926(2*n)]]`
-/

namespace A219527.P5910122235241233794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219527.P5910122235241233794

namespace A219527

/-- `∑[fp[A056926(2*n)]]` -/
def P5910122235241233794.Spec : Prop :=
  ∀ n, (P5910122235241233794.a n : ℤ) = A219527 (n + 1)

end A219527

/-! ## A219527.P3507317523046625545

`∑[fp[A331958(2*n)]]`
-/

namespace A219527.P3507317523046625545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331958 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219527.P3507317523046625545

namespace A219527

/-- `∑[fp[A331958(2*n)]]` -/
def P3507317523046625545.Spec : Prop :=
  ∀ n, (P3507317523046625545.a n : ℤ) = A219527 (n + 1)

end A219527

/-!
# A219528: Primes neighboring a 3-smooth number.

The programs for A219528, there is no canonical definition to state claims against.
-/

/-! ## A219528.P16097428663220442342

`∪[A005105(n+1), A005109(n+1)]`
-/

namespace A219528.P16097428663220442342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005105 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A219528.P16097428663220442342

/-! ## A219528.P4087587012024117019

`p?[A382546(n+1)]`
-/

namespace A219528.P4087587012024117019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219528.P4087587012024117019

/-! ## A219528.P7704272919055324760

`filter[A382546(n+1), A010051(#)]`
-/

namespace A219528.P7704272919055324760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A219528.P7704272919055324760

/-! ## A219528.P13632306422391870933

`∩[A000040(n+1), A382546(n+1)]`
-/

namespace A219528.P13632306422391870933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219528.P13632306422391870933

/-! ## A219528.P10452860423087791362

`∩[A049561(n+1), A382546(n+1)]`
-/

namespace A219528.P10452860423087791362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049561 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219528.P10452860423087791362

/-! ## A219528.P4036573055949802405

`∩[A182986(n+1), A382546(n+1)]`
-/

namespace A219528.P4036573055949802405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219528.P4036573055949802405

/-! ## A219528.P2228927265681065453

`∩[A216883(n+1), A382546(n+1)]`
-/

namespace A219528.P2228927265681065453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216883 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219528.P2228927265681065453

/-! ## A219528.P12367735864337470427

`∩[A216884(n+1), A382546(n+1)]`
-/

namespace A219528.P12367735864337470427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219528.P12367735864337470427

/-! ## A219528.P14922295625992871928

`∩[A216885(n+1), A382546(n+1)]`
-/

namespace A219528.P14922295625992871928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216885 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219528.P14922295625992871928

/-! ## A219528.P1890134898633966524

`∩[A216886(n+1), A382546(n+1)]`
-/

namespace A219528.P1890134898633966524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216886 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219528.P1890134898633966524

/-!
# A219529: Coordination sequence for 3.3.4.3.4 Archimedean tiling.

The programs for A219529, the canonical program `A219529.P17213401734047467764` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219529 has offset 0).

The definition of A219529 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219529.P17213401734047467764

`ogf((1+4x+6x^2+4x^3+x^4)/(1-x-x^3+x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219529

/-- `ogf((1+4x+6x^2+4x^3+x^4)/(1-x-x^3+x^4))` -/
def P17213401734047467764.Spec : Prop :=
  ∀ n, P17213401734047467764.a n = A219529 n

theorem P17213401734047467764.correct : P17213401734047467764.Spec := by
  intro n
  simp only [A219529]

end A219529

/-! ## A219529.P12040680089313069264

`ceil(abs(1-16*n)/3)`
-/

namespace A219529.P12040680089313069264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(|1 - (16 * n : ℤ)| : ℚ) / 3⌉

end

end A219529.P12040680089313069264

namespace A219529

/-- `ceil(abs(1-16*n)/3)` -/
def P12040680089313069264.Spec : Prop :=
  ∀ n, P12040680089313069264.a n = A219529 n

end A219529

/-! ## A219529.P11562670573213702759

`a(n-3)+16` with `a(0)=1, a(1)=5, a(2)=11, a(3)=16`
-/

namespace A219529.P11562670573213702759
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 11, 16] fun n a =>
  a (n - 3) + 16

end

end A219529.P11562670573213702759

namespace A219529

/-- `a(n-3)+16` -/
def P11562670573213702759.Spec : Prop :=
  ∀ n, (P11562670573213702759.a n : ℤ) = A219529 n

/-- Found by the tactic `generating_function`. -/
theorem P11562670573213702759.correct : P11562670573213702759.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219529, Nat.add_sub_cancel, A219529.P11562670573213702759.a, A219529.P17213401734047467764.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219529

/-! ## A219529.P11054029331949408964

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=4, a(2)=6, a(3)=5, a(4)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A219529.P11054029331949408964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 6, 5, 5] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219529.P11054029331949408964

namespace A219529

/-- `∑[floor(a(n-3))]` -/
def P11054029331949408964.Spec : Prop :=
  ∀ n, (P11054029331949408964.a n : ℤ) = A219529 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11054029331949408964.correct : P11054029331949408964.Spec := by
  sequence_tactic Tactics.keepers_merged [A219529] [A219529.P11054029331949408964.f1, A219529.P11054029331949408964.a, A219529.P17213401734047467764.a] []

end A219529

/-! ## A219529.P4573364208589064238

`∑[a(n-3)%7]` with `a(0)=1, a(1)=4, a(2)=6, a(3)=5, a(4)=5`
-/

namespace A219529.P4573364208589064238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 6, 5, 5] fun n f1 =>
  f1 (n - 3) % 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219529.P4573364208589064238

namespace A219529

/-- `∑[a(n-3)%7]` -/
def P4573364208589064238.Spec : Prop :=
  ∀ n, (P4573364208589064238.a n : ℤ) = A219529 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4573364208589064238.correct : P4573364208589064238.Spec := by
  sequence_tactic Tactics.keepers_merged [A219529] [A219529.P4573364208589064238.f1, A219529.P4573364208589064238.a, A219529.P17213401734047467764.a] []

end A219529

/-! ## A219529.P14155619790648451178

`round(16*n/3)+C(2, n+2)`
-/

namespace A219529.P14155619790648451178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (16 * ((n : ℚ) / 3)) + (Nat.choose 2 (n + 2) : ℤ)

end

end A219529.P14155619790648451178

namespace A219529

/-- `round(16*n/3)+C(2, n+2)` -/
def P14155619790648451178.Spec : Prop :=
  ∀ n, P14155619790648451178.a n = A219529 n

end A219529

/-! ## A219529.P6766617702890123762

`∑[a(gcd(3, n+1))+1]+n` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A219529.P6766617702890123762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  f1 (Nat.gcd 3 (n + 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A219529.P6766617702890123762

namespace A219529

/-- `∑[a(gcd(3, n+1))+1]+n` -/
def P6766617702890123762.Spec : Prop :=
  ∀ n, (P6766617702890123762.a n : ℤ) = A219529 n

end A219529

/-! ## A219529.P4377131212035769301

`A298786(n)+2*n`
-/

namespace A219529.P4377131212035769301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298786 n + (2 * n : ℤ)

end

end A219529.P4377131212035769301

namespace A219529

/-- `A298786(n)+2*n` -/
def P4377131212035769301.Spec : Prop :=
  ∀ n, P4377131212035769301.a n = A219529 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4377131212035769301.correct : P4377131212035769301.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219529, Nat.add_sub_cancel, A219529.P4377131212035769301.a, A219529.P17213401734047467764.a, A298786, A298786.P14431482331037710348.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 6, 4, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 4, 2, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219529

/-! ## A219529.P688609146904897949

`A298024(n)+A004396(n)`
-/

namespace A219529.P688609146904897949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298024 n + A004396 n

end

end A219529.P688609146904897949

namespace A219529

/-- `A298024(n)+A004396(n)` -/
def P688609146904897949.Spec : Prop :=
  ∀ n, P688609146904897949.a n = A219529 n

end A219529

/-! ## A219529.P7638425467059393713

`A310525(n)+A128834(n)`
-/

namespace A219529.P7638425467059393713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310525 n + A128834 n

end

end A219529.P7638425467059393713

namespace A219529

/-- `A310525(n)+A128834(n)` -/
def P7638425467059393713.Spec : Prop :=
  ∀ n, P7638425467059393713.a n = A219529 n

/-- Found by the tactic `unfold_references`. -/
theorem P7638425467059393713.correct : P7638425467059393713.Spec := by
  intro n
  simp only [A219529, Nat.add_sub_cancel, A219529.P7638425467059393713.a, A219529.P17213401734047467764.a, A128834, A128834.P4430347604004376390.a, A310525, A310525.P5831325578290002764.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219529

/-! ## A219529.P10080741920476710149

`A008458(n)-A004396(n)`
-/

namespace A219529.P10080741920476710149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n - A004396 n

end

end A219529.P10080741920476710149

namespace A219529

/-- `A008458(n)-A004396(n)` -/
def P10080741920476710149.Spec : Prop :=
  ∀ n, P10080741920476710149.a n = A219529 n

end A219529

/-! ## A219529.P5960035810708665962

`A301694(n)-A102283(n)`
-/

namespace A219529.P5960035810708665962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301694 n - A102283 n

end

end A219529.P5960035810708665962

namespace A219529

/-- `A301694(n)-A102283(n)` -/
def P5960035810708665962.Spec : Prop :=
  ∀ n, P5960035810708665962.a n = A219529 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5960035810708665962.correct : P5960035810708665962.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219529, Nat.add_sub_cancel, A219529.P5960035810708665962.a, A219529.P17213401734047467764.a, A102283, A102283.P18218274576938374007.a, A301694, A301694.P12690927840647688650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 6, 4, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 4, 5, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219529

/-! ## A219529.P17201209675421133459

`A042965(n+1)+A008574(n)`
-/

namespace A219529.P17201209675421133459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 1) + A008574 n

end

end A219529.P17201209675421133459

namespace A219529

/-- `A042965(n+1)+A008574(n)` -/
def P17201209675421133459.Spec : Prop :=
  ∀ n, P17201209675421133459.a n = A219529 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17201209675421133459.correct : P17201209675421133459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219529] [A219529.P17201209675421133459.a, A219529.P17213401734047467764.a] [A008574, A008574.P1300280032690682112.a, A042965, A042965.P10256174339092268817.a]

end A219529

/-! ## A219529.P6561579922021028219

`A047386(n+1)+A008486(n)`
-/

namespace A219529.P6561579922021028219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047386 (n + 1) + A008486 n

end

end A219529.P6561579922021028219

namespace A219529

/-- `A047386(n+1)+A008486(n)` -/
def P6561579922021028219.Spec : Prop :=
  ∀ n, P6561579922021028219.a n = A219529 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6561579922021028219.correct : P6561579922021028219.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219529, Nat.add_sub_cancel, A219529.P6561579922021028219.a, A219529.P17213401734047467764.a, A008486, A008486.P11623131867527198563.a, A047386, A047386.P2577178386288031813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 6, 4, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 1] [1, -2, 1] [1, 1, 1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219529

/-! ## A219529.P18106481336169632595

`A047395(n+1)+A008576(n)`
-/

namespace A219529.P18106481336169632595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047395 (n + 1) + A008576 n

end

end A219529.P18106481336169632595

namespace A219529

/-- `A047395(n+1)+A008576(n)` -/
def P18106481336169632595.Spec : Prop :=
  ∀ n, P18106481336169632595.a n = A219529 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18106481336169632595.correct : P18106481336169632595.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219529, Nat.add_sub_cancel, A219529.P18106481336169632595.a, A219529.P17213401734047467764.a, A008576, A008576.P14557774928279059610.a, A047395, A047395.P2627764212287270210.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 6, 4, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219529

/-! ## A219529.P4956972368042876837

`A063093(n+1)+A051275(n)`
-/

namespace A219529.P4956972368042876837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063093 (n + 1) + A051275 n

end

end A219529.P4956972368042876837

namespace A219529

/-- `A063093(n+1)+A051275(n)` -/
def P4956972368042876837.Spec : Prop :=
  ∀ n, P4956972368042876837.a n = A219529 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4956972368042876837.correct : P4956972368042876837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219529] [A219529.P4956972368042876837.a, A219529.P17213401734047467764.a] [A051275, A051275.P10244224421728954682.a, A063093, A063093.P2165217873853411307.a]

end A219529

/-! ## A219529.P17001934787580668993

`A008574(n)+A008574(n)-A008576(n)`
-/

namespace A219529.P17001934787580668993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n + (A008574 n - A008576 n)

end

end A219529.P17001934787580668993

namespace A219529

/-- `A008574(n)+A008574(n)-A008576(n)` -/
def P17001934787580668993.Spec : Prop :=
  ∀ n, P17001934787580668993.a n = A219529 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17001934787580668993.correct : P17001934787580668993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219529] [A219529.P17001934787580668993.a, A219529.P17213401734047467764.a] [A008574, A008574.P1300280032690682112.a, A008576, A008576.P14557774928279059610.a]

end A219529

/-! ## A219529.P3367735077388998541

`A008486(n)+A008706(n)-A008576(n)`
-/

namespace A219529.P3367735077388998541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n + (A008706 n - A008576 n)

end

end A219529.P3367735077388998541

namespace A219529

/-- `A008486(n)+A008706(n)-A008576(n)` -/
def P3367735077388998541.Spec : Prop :=
  ∀ n, P3367735077388998541.a n = A219529 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3367735077388998541.correct : P3367735077388998541.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219529, Nat.add_sub_cancel, A219529.P3367735077388998541.a, A219529.P17213401734047467764.a, A008486, A008486.P11623131867527198563.a, A008576, A008576.P14557774928279059610.a, A008706, A008706.P1571514609299617601.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 6, 4, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 1] [1, -2, 1] [1, 1, 1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 1] [1, -2, 1] [1, 1, 1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219529

/-! ## A219529.P829303133011039982

`A298024(n)+A301298(n)-A008574(n)`
-/

namespace A219529.P829303133011039982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298024 n + (A301298 n - A008574 n)

end

end A219529.P829303133011039982

namespace A219529

/-- `A298024(n)+A301298(n)-A008574(n)` -/
def P829303133011039982.Spec : Prop :=
  ∀ n, P829303133011039982.a n = A219529 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P829303133011039982.correct : P829303133011039982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219529] [A219529.P829303133011039982.a, A219529.P17213401734047467764.a] [A008574, A008574.P1300280032690682112.a, A298024, A298024.P3777845383164226265.a, A301298, A301298.P17841740048100400826.a]

end A219529

/-! ## A219529.P2617512109077199757

`A298024(n)+A301694(n)-A301298(n)`
-/

namespace A219529.P2617512109077199757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298024 n + (A301694 n - A301298 n)

end

end A219529.P2617512109077199757

namespace A219529

/-- `A298024(n)+A301694(n)-A301298(n)` -/
def P2617512109077199757.Spec : Prop :=
  ∀ n, P2617512109077199757.a n = A219529 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2617512109077199757.correct : P2617512109077199757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219529, Nat.add_sub_cancel, A219529.P2617512109077199757.a, A219529.P17213401734047467764.a, A298024, A298024.P3777845383164226265.a, A301298, A301298.P17841740048100400826.a, A301694, A301694.P12690927840647688650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 6, 4, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 4, 5, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 4, 4, 4, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219529

/-!
# A219530: Number of functions f:{1,2,...,n}->{1,2,...,n} such that each component of f is a function on an interval of {1,2,...,n}.

The programs for A219530, there is no canonical definition to state claims against.
-/

/-! ## A219530.P1312721239504069780

`A380245(∑[A393741(n+1)]-n)`
-/

namespace A219530.P1312721239504069780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393741 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380245 (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)).toNat

end

end A219530.P1312721239504069780

/-! ## A219530.P1398516464910674717

`A095148(n)+A013939(A001147(n))`
-/

namespace A219530.P1398516464910674717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095148 n + A013939 (A001147 n).toNat

end

end A219530.P1398516464910674717

/-!
# A219531: a(n) = Sum_{k=0..11} C(n, k).

The programs for A219531, the canonical program `A219531.P6404569743591163638` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219531 has offset 0).

The definition of A219531 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[11, C(n, #)]` (program `A219531.P6404569743591163638`, by `A219531.P6404569743591163638.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219531.P6404569743591163638

`∑{#}[11, C(n, #)]`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219531

/-- `∑{#}[11, C(n, #)]` -/
def P6404569743591163638.Spec : Prop :=
  ∀ n, (P6404569743591163638.a n : ℤ) = A219531 n

theorem P6404569743591163638.correct : P6404569743591163638.Spec := by
  intro n
  simp only [A219531]

end A219531

/-! ## A219531.P5633640847365967817

`2*a(n-1)-C(n-1, 11)` with `a(0)=1`
-/

namespace A219531.P5633640847365967817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - (Nat.choose ((n : ℤ) - 1).toNat 11 : ℤ)

end

end A219531.P5633640847365967817

namespace A219531

/-- `2*a(n-1)-C(n-1, 11)` -/
def P5633640847365967817.Spec : Prop :=
  ∀ n, P5633640847365967817.a n = A219531 n

end A219531

/-! ## A219531.P1194213348087553708

`ogf((1-10x+46x^2-128x^3+239x^4-314x^5+296x^6-200x^7+95x^8-30x^9+6x^10)/(1-12x+66x^2-220x^3+495x^4-792x^5+924x^6-792x^7+495x^8-220x^9+66x^10-12x^11+x^12))`
-/

namespace A219531.P1194213348087553708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -10, 46, -128, 239, -314, 296, -200, 95, -30, 6] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] n

end

end A219531.P1194213348087553708

namespace A219531

/-- `ogf((1-10x+46x^2-128x^3+239x^4-314x^5+296x^6-200x^7+95x^8-30x^9+6x^10)/(1-12x+66x^2-220x^3+495x^4-792x^5+924x^6-792x^7+495x^8-220x^9+66x^10-12x^11+x^12))` -/
def P1194213348087553708.Spec : Prop :=
  ∀ n, P1194213348087553708.a n = A219531 n

end A219531

/-! ## A219531.P2826553654713780337

`∑[A008863(A028310(n)-1)]`
-/

namespace A219531.P2826553654713780337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008863 (A028310 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219531.P2826553654713780337

namespace A219531

/-- `∑[A008863(A028310(n)-1)]` -/
def P2826553654713780337.Spec : Prop :=
  ∀ n, P2826553654713780337.a n = A219531 n

end A219531

/-! ## A219531.P1534861990298360170

`Δ[A219615(n)]`
-/

namespace A219531.P1534861990298360170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219531.P1534861990298360170

namespace A219531

/-- `Δ[A219615(n)]` -/
def P1534861990298360170.Spec : Prop :=
  ∀ n, P1534861990298360170.a n = A219531 n

end A219531

/-! ## A219531.P13984727266506348668

`Δ[Δ[A219676(n)]]`
-/

namespace A219531.P13984727266506348668
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219676 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219531.P13984727266506348668

namespace A219531

/-- `Δ[Δ[A219676(n)]]` -/
def P13984727266506348668.Spec : Prop :=
  ∀ n, P13984727266506348668.a n = A219531 n

end A219531

/-! ## A219531.P2745807420755033297

`A219615(n+1)-A219615(n)`
-/

namespace A219531.P2745807420755033297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219615 (n + 1) - A219615 n

end

end A219531.P2745807420755033297

namespace A219531

/-- `A219615(n+1)-A219615(n)` -/
def P2745807420755033297.Spec : Prop :=
  ∀ n, P2745807420755033297.a n = A219531 n

end A219531

/-! ## A219531.P3344709616470878013

`Δ[Δ[Δ[A220051(n)]]]`
-/

namespace A219531.P3344709616470878013
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219531.P3344709616470878013

namespace A219531

/-- `Δ[Δ[Δ[A220051(n)]]]` -/
def P3344709616470878013.Spec : Prop :=
  ∀ n, P3344709616470878013.a n = A219531 n

end A219531

/-! ## A219531.P5195391764639827136

`A055248(∑[comp[A052875(3*(n+1))]])`
-/

namespace A219531.P5195391764639827136
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052875 (3 * (n + 1))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219531.P5195391764639827136

namespace A219531

/-- `A055248(∑[comp[A052875(3*(n+1))]])` -/
def P5195391764639827136.Spec : Prop :=
  ∀ n, P5195391764639827136.a n = A219531 n

end A219531

/-!
# A219532: O.g.f. satisfies: A(x) = Sum_{n>=0} n^n*(n+1)^(n-1) * exp(-n*(n+1)*x/A(x)) * (x/A(x))^n / n!.

The programs for A219532, there is no canonical definition to state claims against.
-/

/-! ## A219532.P313657936757120341

`A248186(∑[n!²])`
-/

namespace A219532.P313657936757120341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248186 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219532.P313657936757120341

/-!
# A219533: a(n) = smallest prime not included earlier such that a(n-4) + a(n-3) + a(n-2) + a(n-1) + a(n) is a prime, with a(1)=3, a(2)=5, a(3)=7, and a(4)=11.

The programs for A219533, there is no canonical definition to state claims against.
-/

/-! ## A219533.P11405303534459403531

`p?[A097884(2*(n+1))+A097873(2*n)]`
-/

namespace A219533.P11405303534459403531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097884 (2 * (n + 1)) + A097873 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219533.P11405303534459403531

/-!
# A219534: G.f. satisfies A(x) = 1 + x*(A(x)^2 + A(x)^4).

The programs for A219534, the canonical program `A219534.P3652259558243850362` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219534 has offset 0).

The definition of A219534 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219534.P3652259558243850362

`∑{#}[n, C(n, #)*C(2*n+2*#+1, n)/(2*n+2*#+1)]`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219534

/-- `∑{#}[n, C(n, #)*C(2*n+2*#+1, n)/(2*n+2*#+1)]` -/
def P3652259558243850362.Spec : Prop :=
  ∀ n, P3652259558243850362.a n = (A219534 n : ℚ)

end A219534

/-! ## A219534.P8865179396377213983

`A378239(∑[n+1]+n)`
-/

namespace A219534.P8865179396377213983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378239 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A219534.P8865179396377213983

namespace A219534

/-- `A378239(∑[n+1]+n)` -/
def P8865179396377213983.Spec : Prop :=
  ∀ n, P8865179396377213983.a n = A219534 n

end A219534

/-! ## A219534.P3593079735229548307

`record[A378239(A038722(n+1))]`
-/

namespace A219534.P3593079735229548307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378239 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219534.P3593079735229548307

namespace A219534

/-- `record[A378239(A038722(n+1))]` -/
def P3593079735229548307.Spec : Prop :=
  ∀ n, P3593079735229548307.a n = A219534 n

end A219534

/-! ## A219534.P6434165247342625213

`record[A378239(n)/A069269(n+2)]`
-/

namespace A219534.P6434165247342625213
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A378239 n : ℚ) / (A069269 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219534.P6434165247342625213

namespace A219534

/-- `record[A378239(n)/A069269(n+2)]` -/
def P6434165247342625213.Spec : Prop :=
  ∀ n, P6434165247342625213.a n = (A219534 n : ℚ)

end A219534

/-! ## A219534.P5485518564542767662

`record[gcd(A378238(n+1), A378239(n))]`
-/

namespace A219534.P5485518564542767662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A378238 (n + 1)) (A378239 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219534.P5485518564542767662

namespace A219534

/-- `record[gcd(A378238(n+1), A378239(n))]` -/
def P5485518564542767662.Spec : Prop :=
  ∀ n, (P5485518564542767662.a n : ℤ) = A219534 n

end A219534

/-! ## A219534.P9433764634234070234

`record[C(A378239(n), A378238(n+2))]`
-/

namespace A219534.P9433764634234070234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A378239 n).toNat (A378238 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219534.P9433764634234070234

namespace A219534

/-- `record[C(A378239(n), A378238(n+2))]` -/
def P9433764634234070234.Spec : Prop :=
  ∀ n, (P9433764634234070234.a n : ℤ) = A219534 n

end A219534

/-!
# A219535: G.f. satisfies A(x) = 1 + x*(2*A(x)^2 + A(x)^3).

The programs for A219535, the canonical program `A219535.P4445211752943513743` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219535 has offset 0).

The definition of A219535 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219535.P4445211752943513743

`∑{#}[n, 2^(n-#)*C(n, #)*C(2*n+#+1, n)/(2*n+#+1)]`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219535

/-- `∑{#}[n, 2^(n-#)*C(n, #)*C(2*n+#+1, n)/(2*n+#+1)]` -/
def P4445211752943513743.Spec : Prop :=
  ∀ n, P4445211752943513743.a n = (A219535 n : ℚ)

end A219535

/-! ## A219535.P11368894616314453275

`A336575(∑[n+3])`
-/

namespace A219535.P11368894616314453275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336575 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219535.P11368894616314453275

namespace A219535

/-- `A336575(∑[n+3])` -/
def P11368894616314453275.Spec : Prop :=
  ∀ n, P11368894616314453275.a n = A219535 n

end A219535

/-! ## A219535.P2593210056595982053

`record[A336575(A060577(n)-n)]`
-/

namespace A219535.P2593210056595982053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336575 (A060577 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219535.P2593210056595982053

namespace A219535

/-- `record[A336575(A060577(n)-n)]` -/
def P2593210056595982053.Spec : Prop :=
  ∀ n, P2593210056595982053.a n = A219535 n

end A219535

/-! ## A219535.P14968920192630147174

`record[A336575(A027379(A008616(n)))]`
-/

namespace A219535.P14968920192630147174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336575 (A027379 (A008616 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219535.P14968920192630147174

namespace A219535

/-- `record[A336575(A027379(A008616(n)))]` -/
def P14968920192630147174.Spec : Prop :=
  ∀ n, P14968920192630147174.a n = A219535 n

end A219535

/-! ## A219535.P15485621941993844554

`record[A336575(A027379(A025581(n)))]`
-/

namespace A219535.P15485621941993844554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336575 (A027379 (A025581 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219535.P15485621941993844554

namespace A219535

/-- `record[A336575(A027379(A025581(n)))]` -/
def P15485621941993844554.Spec : Prop :=
  ∀ n, P15485621941993844554.a n = A219535 n

end A219535

/-! ## A219535.P2344194362628968509

`record[A336575(A027379(A028242(n)))]`
-/

namespace A219535.P2344194362628968509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336575 (A027379 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219535.P2344194362628968509

namespace A219535

/-- `record[A336575(A027379(A028242(n)))]` -/
def P2344194362628968509.Spec : Prop :=
  ∀ n, P2344194362628968509.a n = A219535 n

end A219535

/-! ## A219535.P16045406864666572365

`record[A336575(A027379(A004736(n+1)))]`
-/

namespace A219535.P16045406864666572365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336575 (A027379 (A004736 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219535.P16045406864666572365

namespace A219535

/-- `record[A336575(A027379(A004736(n+1)))]` -/
def P16045406864666572365.Spec : Prop :=
  ∀ n, P16045406864666572365.a n = A219535 n

end A219535

/-! ## A219535.P17476529788886551276

`record[A336575(A027379(A246277(n+1)))]`
-/

namespace A219535.P17476529788886551276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336575 (A027379 (A246277 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219535.P17476529788886551276

namespace A219535

/-- `record[A336575(A027379(A246277(n+1)))]` -/
def P17476529788886551276.Spec : Prop :=
  ∀ n, P17476529788886551276.a n = A219535 n

end A219535

/-!
# A219536: G.f. satisfies A(x) = 1 + x*(A(x)^2 + 2*A(x)^3).

The programs for A219536, the canonical program `A219536.P15511370660198837533` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219536 has offset 0).

The definition of A219536 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219536.P15511370660198837533

`∑{#}[n, 2^#*C(n, #)*C(2*n+#+1, n)/(2*n+#+1)]`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219536

/-- `∑{#}[n, 2^#*C(n, #)*C(2*n+#+1, n)/(2*n+#+1)]` -/
def P15511370660198837533.Spec : Prop :=
  ∀ n, P15511370660198837533.a n = (A219536 n : ℚ)

end A219536

/-! ## A219536.P17336956144891804371

`A336574(∑[3+n])`
-/

namespace A219536.P17336956144891804371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219536.P17336956144891804371

namespace A219536

/-- `A336574(∑[3+n])` -/
def P17336956144891804371.Spec : Prop :=
  ∀ n, P17336956144891804371.a n = A219536 n

end A219536

/-! ## A219536.P2030418431978622180

`record[A336574(A060577(n)-n)]`
-/

namespace A219536.P2030418431978622180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (A060577 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219536.P2030418431978622180

namespace A219536

/-- `record[A336574(A060577(n)-n)]` -/
def P2030418431978622180.Spec : Prop :=
  ∀ n, P2030418431978622180.a n = A219536 n

end A219536

/-! ## A219536.P4971060573998888949

`record[A336574(A027379(A002262(n)))]`
-/

namespace A219536.P4971060573998888949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (A027379 (A002262 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219536.P4971060573998888949

namespace A219536

/-- `record[A336574(A027379(A002262(n)))]` -/
def P4971060573998888949.Spec : Prop :=
  ∀ n, P4971060573998888949.a n = A219536 n

end A219536

/-! ## A219536.P1196838780231720424

`record[A336574(A027379(A060145(n)))]`
-/

namespace A219536.P1196838780231720424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (A027379 (A060145 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219536.P1196838780231720424

namespace A219536

/-- `record[A336574(A027379(A060145(n)))]` -/
def P1196838780231720424.Spec : Prop :=
  ∀ n, P1196838780231720424.a n = A219536 n

end A219536

/-! ## A219536.P10008824821687612749

`record[A336574(A027379(A215090(n)))]`
-/

namespace A219536.P10008824821687612749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (A027379 (A215090 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219536.P10008824821687612749

namespace A219536

/-- `record[A336574(A027379(A215090(n)))]` -/
def P10008824821687612749.Spec : Prop :=
  ∀ n, P10008824821687612749.a n = A219536 n

end A219536

/-! ## A219536.P15987356832753757671

`record[A336574(A027379(A263275(n)))]`
-/

namespace A219536.P15987356832753757671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (A027379 (A263275 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219536.P15987356832753757671

namespace A219536

/-- `record[A336574(A027379(A263275(n)))]` -/
def P15987356832753757671.Spec : Prop :=
  ∀ n, P15987356832753757671.a n = A219536 n

end A219536

/-! ## A219536.P2939978472369626212

`record[A336574(A027379(A026233(n+1)))]`
-/

namespace A219536.P2939978472369626212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (A027379 (A026233 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219536.P2939978472369626212

namespace A219536

/-- `record[A336574(A027379(A026233(n+1)))]` -/
def P2939978472369626212.Spec : Prop :=
  ∀ n, P2939978472369626212.a n = A219536 n

end A219536

/-! ## A219536.P3742838220369833923

`record[A336574(A027379(A061395(n+1)))]`
-/

namespace A219536.P3742838220369833923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (A027379 (A061395 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219536.P3742838220369833923

namespace A219536

/-- `record[A336574(A027379(A061395(n+1)))]` -/
def P3742838220369833923.Spec : Prop :=
  ∀ n, P3742838220369833923.a n = A219536 n

end A219536

/-! ## A219536.P16551040302080916890

`record[A336574(A027379(A303757(n+1)))]`
-/

namespace A219536.P16551040302080916890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336574 (A027379 (A303757 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219536.P16551040302080916890

namespace A219536

/-- `record[A336574(A027379(A303757(n+1)))]` -/
def P16551040302080916890.Spec : Prop :=
  ∀ n, P16551040302080916890.a n = A219536 n

end A219536

/-!
# A219537: G.f. A(x) satisfies A(x) = 1 + x*(A(x)^2 - A(x)^3 + A(x)^4).

The programs for A219537, there is no canonical definition to state claims against.
-/

/-! ## A219537.P278419499753112453

`A091836(A062728(n))/(2*n+1)`
-/

namespace A219537.P278419499753112453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091836 (A062728 n).toNat : ℚ) / (2 * n + 1 : ℚ)

end

end A219537.P278419499753112453

/-! ## A219537.P1532331181112569373

`A062828(A365250(n)+A186577(n))`
-/

namespace A219537.P1532331181112569373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062828 (A365250 n + A186577 n).toNat

end

end A219537.P1532331181112569373

/-!
# A219538: G.f. satisfies A(x) = 1 + x*A(x)^2*(1 + A(x))^2/2.

The programs for A219538, there is no canonical definition to state claims against.
-/

/-! ## A219538.P8579644957322059071

`A371658(n)/2^n`
-/

namespace A219538.P8579644957322059071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371658 n : ℚ) / (2 ^ n : ℚ)

end

end A219538.P8579644957322059071

/-!
# A219540: a(n) = (n^2 + 2*(Sum_{j = 1..n} j^n)) (mod n^3).

The programs for A219540, there is no canonical definition to state claims against.
-/

/-! ## A219540.P9255386518066964869

`2*A255604(A008292(2*n+3))`
-/

namespace A219540.P9255386518066964869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A255604 (A008292 (2 * n + 3)).toNat

end

end A219540.P9255386518066964869

/-!
# A219541: Expansion of e.g.f.: Sum_{n>=0} Product_{k=1..n} log(1 + k*x).

The programs for A219541, there is no canonical definition to state claims against.
-/

/-! ## A219541.P1641674019065744409

`A135452(∑[n]+1)`
-/

namespace A219541.P1641674019065744409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135452 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219541.P1641674019065744409

/-!
# A219542: Numbers n such that n^2 is a concatenation of 3 nonzero squares, leading zeros not allowed.

The programs for A219542, there is no canonical definition to state claims against.
-/

/-! ## A219542.P2629967855374136817

`A045468(n+1)+A002262(A163071(n))`
-/

namespace A219542.P2629967855374136817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045468 (n + 1) + A002262 (A163071 n).toNat

end

end A219542.P2629967855374136817

/-!
# A219543: Denominators of Bernoulli numbers which are congruent to 3 (mod 9).

The programs for A219543, there is no canonical definition to state claims against.
-/

/-! ## A219543.P3859899075637885780

`∩[A090801(n+1), A209876(n+1)]`
-/

namespace A219543.P3859899075637885780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209876 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P3859899075637885780

/-! ## A219543.P5170548875756357336

`A090801(eq[2, dr(A090801(n+3)-1)]+3)`
-/

namespace A219543.P5170548875756357336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A090801 (n + 3) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 3)

end

end A219543.P5170548875756357336

/-! ## A219543.P2886522557599784433

`∩[2*A017233(2*n+1), A090801(n+2)]`
-/

namespace A219543.P2886522557599784433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A017233 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P2886522557599784433

/-! ## A219543.P15676238144889116499

`∩[2*A055040(n+1), A090801(n+1)]`
-/

namespace A219543.P15676238144889116499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P15676238144889116499

/-! ## A219543.P11552462561608437849

`filter[A090801(n+3), A373254(#)]`
-/

namespace A219543.P11552462561608437849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373254 (f1 j).toNat = 1) n)

end

end A219543.P11552462561608437849

/-! ## A219543.P2072482301886506991

`∩[A017197(n), A090801(n+1)]`
-/

namespace A219543.P2072482301886506991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017197 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P2072482301886506991

/-! ## A219543.P6009766250911396280

`∩[A063102(n+1), A090801(n+1)]`
-/

namespace A219543.P6009766250911396280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063102 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P6009766250911396280

/-! ## A219543.P9906089842592829627

`∩[A055041(n+1), A090801(n+1)]`
-/

namespace A219543.P9906089842592829627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055041 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P9906089842592829627

/-! ## A219543.P6483750200874880921

`∩[A090801(n+1), A155504(n+1)]`
-/

namespace A219543.P6483750200874880921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P6483750200874880921

/-! ## A219543.P6276767414785081062

`∩[A090801(n+1), A234904(n+1)]`
-/

namespace A219543.P6276767414785081062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234904 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P6276767414785081062

/-! ## A219543.P17182608120220655097

`∩[A090801(n+1), A277571(n+1)]`
-/

namespace A219543.P17182608120220655097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277571 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219543.P17182608120220655097

/-!
# A219544: Even multiply-perfect numbers divided by 2.

The programs for A219544, there is no canonical definition to state claims against.
-/

/-! ## A219544.P15038945942461206717

`A007691(n+2)/2`
-/

namespace A219544.P15038945942461206717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007691 (n + 2) : ℚ) / 2

end

end A219544.P15038945942461206717

/-! ## A219544.P13484740230676400321

`A194771(n+2)/4`
-/

namespace A219544.P13484740230676400321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A194771 (n + 2) : ℚ) / 4

end

end A219544.P13484740230676400321

/-! ## A219544.P11313284335192673700

`ratio[A007691(n+1)]*a(n-1)` with `a(0)=3`
-/

namespace A219544.P11313284335192673700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007691 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * a (n - 1)

end

end A219544.P11313284335192673700

/-! ## A219544.P2056063706813088062

`A307741(n+2)/(2*A054030(n+2))`
-/

namespace A219544.P2056063706813088062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307741 (n + 2) : ℚ) / (2 * A054030 (n + 2) : ℚ)

end

end A219544.P2056063706813088062

/-! ## A219544.P16781570807028468046

`lcm(A098204(n+2)/2, A320024(n+2))`
-/

namespace A219544.P16781570807028468046
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((A098204 (n + 2) : ℚ) / 2)) (A320024 (n + 2))

end

end A219544.P16781570807028468046

/-!
# A219545: Integer values of sigma(n)/n that are prime.

The programs for A219545, there is no canonical definition to state claims against.
-/

/-! ## A219545.P7899446967673034588

`p?[A054030(n+1)]`
-/

namespace A219545.P7899446967673034588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054030 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219545.P7899446967673034588

/-! ## A219545.P191538855109720830

`p?[and(n, -n)*A054030(A008619(n))]`
-/

namespace A219545.P191538855109720830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ)) * A054030 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219545.P191538855109720830

/-! ## A219545.P2151479716571881192

`p?[A010157(n)*A054030(A008619(n))]`
-/

namespace A219545.P2151479716571881192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010157 n * A054030 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219545.P2151479716571881192

/-! ## A219545.P1616992686710768750

`p?[A183024(eq[1, A183025(n+1)]+1)]`
-/

namespace A219545.P1616992686710768750
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183025 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183024 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219545.P1616992686710768750

/-! ## A219545.P14095700180127482898

`A055642(A380872(2*n))+1`
-/

namespace A219545.P14095700180127482898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A380872 (2 * n)).toNat + 1

end

end A219545.P14095700180127482898

/-!
# A219546: Schenker primes.

The programs for A219546, there is no canonical definition to state claims against.
-/

/-! ## A219546.P536672091419544188

`p?[p?[2*n+5]*A025851(n)]`
-/

namespace A219546.P536672091419544188
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) * A025851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219546.P536672091419544188

/-! ## A219546.P4195306748395551615

`p?[A020626(n+1)*A025851(n)]`
-/

namespace A219546.P4195306748395551615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020626 (n + 1) * A025851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219546.P4195306748395551615

/-! ## A219546.P5740331249166121500

`p?[A025851(n)*A215848(n+1)]`
-/

namespace A219546.P5740331249166121500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025851 n * A215848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219546.P5740331249166121500

/-! ## A219546.P16644099257121263992

`p?[A025851(n)*A045344(n+2)]`
-/

namespace A219546.P16644099257121263992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025851 n * A045344 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219546.P16644099257121263992

/-! ## A219546.P3781754406570209623

`lt[A107286(n), A107393(A145271(n))]`
-/

namespace A219546.P3781754406570209623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (A145271 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A219546.P3781754406570209623

/-!
# A219547: Numbers k such that 2 times the least prime factor of 2^k + 1 is not the least m > 1 that divides sigma_k(m).

The programs for A219547, there is no canonical definition to state claims against.
-/

/-! ## A219547.P7983755672035069764

`eq[3, A136176(A066135(n+1))]+1`
-/

namespace A219547.P7983755672035069764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136176 (A066135 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A219547.P7983755672035069764

/-! ## A219547.P16290456603398043194

`eq[A066135(n+1), A066284(n+1)]+1`
-/

namespace A219547.P16290456603398043194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066135 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066284 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A219547.P16290456603398043194

/-! ## A219547.P17564599743979651372

`filter[A162371(n+1), A141134(A066135(#))]`
-/

namespace A219547.P17564599743979651372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162371 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A141134 (A066135 (f1 j).toNat).toNat = 1) n)

end

end A219547.P17564599743979651372

/-! ## A219547.P15667463482739691082

`lt[A317592(A282544(n)), A317592(n+1)]`
-/

namespace A219547.P15667463482739691082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317592 (A282544 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317592 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A219547.P15667463482739691082

/-! ## A219547.P13021741222811915992

`∑[A321319(A215991(n+1)+4)]`
-/

namespace A219547.P13021741222811915992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321319 (A215991 (n + 1) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219547.P13021741222811915992

/-!
# A219548: Smallest prime factor of 2^A219547(n) + 1.

The programs for A219548, there is no canonical definition to state claims against.
-/

/-! ## A219548.P15515901894017834585

`A002586(A219547(n+1))`
-/

namespace A219548.P15515901894017834585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002586 (A219547 (n + 1)).toNat

end

end A219548.P15515901894017834585

/-! ## A219548.P8343070136406663847

`A002586(8*comp[3*(∑[and(2, n)!]-1)])`
-/

namespace A219548.P8343070136406663847
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.land 2 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002586 (8 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A219548.P8343070136406663847

/-! ## A219548.P13895953934806898390

`A366609(A219547(n+1)/2)`
-/

namespace A219548.P13895953934806898390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366609 (SequenceMachineLib.roundAway ((A219547 (n + 1) : ℚ) / 2)).toNat

end

end A219548.P13895953934806898390

/-!
# A219549: Smallest prime factor of 2^(8n) + 1.

The programs for A219549, there is no canonical definition to state claims against.
-/

/-! ## A219549.P17005233044932889818

`A002586(8*(n+1))`
-/

namespace A219549.P17005233044932889818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002586 (8 * (n + 1))

end

end A219549.P17005233044932889818

/-! ## A219549.P8169486791056550038

`A366609(4*(1+n))`
-/

namespace A219549.P8169486791056550038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366609 (4 * (1 + n))

end

end A219549.P8169486791056550038

/-! ## A219549.P10210076396830725305

`A260218(A008598(n+1))`
-/

namespace A219549.P10210076396830725305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260218 (A008598 (n + 1)).toNat

end

end A219549.P10210076396830725305

/-!
# A219550: Sum_{m=1..p-1} m^p/p as p runs through the odd primes.

The programs for A219550, there is no canonical definition to state claims against.
-/

/-! ## A219550.P15169094195886758354

`A065091(n+1)*A294507(n+1)`
-/

namespace A219550.P15169094195886758354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) * A294507 (n + 1)

end

end A219550.P15169094195886758354

/-! ## A219550.P14344748239994017312

`A000040(n+2)*A294507(n+1)`
-/

namespace A219550.P14344748239994017312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) * A294507 (n + 1)

end

end A219550.P14344748239994017312

/-! ## A219550.P3447150820090907033

`A093574(A005097(n+1))*A294507(n+1)`
-/

namespace A219550.P3447150820090907033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093574 (A005097 (n + 1)).toNat * A294507 (n + 1)

end

end A219550.P3447150820090907033

/-! ## A219550.P7761758099354241546

`A294507(n+1)/A005097(n+2)*A014303(n+2)`
-/

namespace A219550.P7761758099354241546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294507 (n + 1) : ℚ) / (A005097 (n + 2) : ℚ) * (A014303 (n + 2) : ℚ)

end

end A219550.P7761758099354241546

/-!
# A219551: Number of positive integer solutions to the equation |2^x - 3^y| = n.

The programs for A219551, there is no canonical definition to state claims against.
-/

/-! ## A219551.P4008254207790120124

`round(A350034(n)/A114393(n+1))`
-/

namespace A219551.P4008254207790120124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A350034 n : ℚ) / (A114393 (n + 1) : ℚ))

end

end A219551.P4008254207790120124

/-! ## A219551.P17355945966953554305

`A128760(n)-A128760(n*(n+2))`
-/

namespace A219551.P17355945966953554305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128760 n - A128760 (n * (n + 2))

end

end A219551.P17355945966953554305

/-! ## A219551.P10325946915541410575

`A159075(A320107(n+1))+A128760(n)`
-/

namespace A219551.P10325946915541410575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 (A320107 (n + 1)).toNat + A128760 n

end

end A219551.P10325946915541410575

/-! ## A219551.P13851005287912998127

`A007515(lcm(A106093(n+1), A134667(n)))`
-/

namespace A219551.P13851005287912998127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007515 (Int.lcm (A106093 (n + 1)) (A134667 n))

end

end A219551.P13851005287912998127

/-!
# A219552: First differences of A219303.

The programs for A219552, there is no canonical definition to state claims against.
-/

/-! ## A219552.P8449112068849787677

`Δ[A219303(n+1)]`
-/

namespace A219552.P8449112068849787677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219552.P8449112068849787677

/-! ## A219552.P11005823878755417193

`A219303(2+n)-A219303(n+1)`
-/

namespace A219552.P11005823878755417193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219303 (2 + n) - A219303 (n + 1)

end

end A219552.P11005823878755417193

/-! ## A219552.P9860231875393266226

`A219303(n+2)%A219303(n+1)`
-/

namespace A219552.P9860231875393266226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A219303 (n + 2)) (A219303 (n + 1))

end

end A219552.P9860231875393266226

/-! ## A219552.P233846496996592411

`Δ[record[A219303(A152271(n))]]`
-/

namespace A219552.P233846496996592411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219303 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219552.P233846496996592411

/-!
# A219553: Records in A219552.

The programs for A219553, there is no canonical definition to state claims against.
-/

/-! ## A219553.P1342730321058308417

`record[A219552(n+1)]`
-/

namespace A219553.P1342730321058308417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219553.P1342730321058308417

/-! ## A219553.P7785551875934013406

`record[Δ[A219303(n+1)]]`
-/

namespace A219553.P7785551875934013406
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219303 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219553.P7785551875934013406

/-! ## A219553.P13495751320453741954

`record[A219303(n+2)-A219303(n+1)]`
-/

namespace A219553.P13495751320453741954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219303 (n + 2) - A219303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219553.P13495751320453741954

/-! ## A219553.P2160569019195492999

`record[A219303(A020725(n+1))%A219303(n+1)]`
-/

namespace A219553.P2160569019195492999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A219303 (A020725 (n + 1)).toNat) (A219303 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219553.P2160569019195492999

/-! ## A219553.P3568038468923984314

`record[A219303(A000027(n+2))%A219303(n+1)]`
-/

namespace A219553.P3568038468923984314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A219303 (A000027 (n + 2)).toNat) (A219303 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219553.P3568038468923984314

/-!
# A219554: Number of bipartite partitions of (n,n) into distinct pairs.

The programs for A219554, there is no canonical definition to state claims against.
-/

/-! ## A219554.P4655706262953722518

`A201377(C(n+1, 2)+n)`
-/

namespace A219554.P4655706262953722518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201377 (Nat.choose (n + 1) 2 + n)

end

end A219554.P4655706262953722518

/-! ## A219554.P8822266041509615955

`A054242(C(2*n+1, 2)+n)`
-/

namespace A219554.P8822266041509615955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054242 (Nat.choose (2 * n + 1) 2 + n)

end

end A219554.P8822266041509615955

/-! ## A219554.P3244237830859468191

`A331317(n)+A000009(n)`
-/

namespace A219554.P3244237830859468191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331317 n + A000009 n

end

end A219554.P3244237830859468191

/-! ## A219554.P17304682135714983944

`A331317(n)+abs(A081360(n))`
-/

namespace A219554.P17304682135714983944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331317 n + |A081360 n|

end

end A219554.P17304682135714983944

/-! ## A219554.P9144931793895632787

`A331317(n)+∑[A087897(n)]`
-/

namespace A219554.P9144931793895632787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331317 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219554.P9144931793895632787

/-! ## A219554.P11058546948248645393

`A331317(n)+A035457(2*n)`
-/

namespace A219554.P11058546948248645393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331317 n + A035457 (2 * n)

end

end A219554.P11058546948248645393

/-! ## A219554.P6267181509134273829

`A239239(n)+A331317(n)+A239243(n)`
-/

namespace A219554.P6267181509134273829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239239 n + (A331317 n + A239243 n)

end

end A219554.P6267181509134273829

/-! ## A219554.P12384492227875278473

`A032303(n)+A331317(n)-A096765(n)`
-/

namespace A219554.P12384492227875278473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032303 n + (A331317 n - A096765 n)

end

end A219554.P12384492227875278473

/-! ## A219554.P6375442701455838802

`A396961(n)+A304990(n)`
-/

namespace A219554.P6375442701455838802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396961 n + A304990 n

end

end A219554.P6375442701455838802

/-! ## A219554.P4521406097513825738

`A396961(n)+A000009(n)²`
-/

namespace A219554.P4521406097513825738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396961 n + A000009 n ^ 2

end

end A219554.P4521406097513825738

/-!
# A219555: Number of bipartite partitions of (i,j) with i+j = n into distinct pairs.

The programs for A219555, there is no canonical definition to state claims against.
-/

/-! ## A219555.P17444035431978475060

`A327598(n)+A087135(n)`
-/

namespace A219555.P17444035431978475060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327598 n + A087135 n

end

end A219555.P17444035431978475060

/-! ## A219555.P15369805531332843882

`A052839(n)+A327598(n)+A111133(n)`
-/

namespace A219555.P15369805531332843882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052839 n + (A327598 n + A111133 n)

end

end A219555.P15369805531332843882

/-! ## A219555.P16983956866303509725

`A327598(n)+A000009(n)*A040000(n)`
-/

namespace A219555.P16983956866303509725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327598 n + A000009 n * A040000 n

end

end A219555.P16983956866303509725

/-! ## A219555.P15080563697102142026

`A087135(n)-A057428(n)*A327598(n)`
-/

namespace A219555.P15080563697102142026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087135 n - A057428 n * A327598 n

end

end A219555.P15080563697102142026

/-! ## A219555.P7807665688967118203

`A327598(n)+A000009(n)*A020639(A004277(n))`
-/

namespace A219555.P7807665688967118203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327598 n + A000009 n * A020639 (A004277 n).toNat

end

end A219555.P7807665688967118203

/-! ## A219555.P7664167373124745608

`A327598(n)+A000009(n)*A020639(A008458(n))`
-/

namespace A219555.P7664167373124745608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327598 n + A000009 n * A020639 (A008458 n).toNat

end

end A219555.P7664167373124745608

/-! ## A219555.P10904741918606857933

`A327598(n)+A000009(n)*A020639(A008574(n))`
-/

namespace A219555.P10904741918606857933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327598 n + A000009 n * A020639 (A008574 n).toNat

end

end A219555.P10904741918606857933

/-! ## A219555.P7320189249533177383

`A327598(n)+A000009(n)*A020639(A005893(n))`
-/

namespace A219555.P7320189249533177383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327598 n + A000009 n * A020639 (A005893 n).toNat

end

end A219555.P7320189249533177383

/-! ## A219555.P17470276099902954434

`A327116(A133263(n))+A087135(n)`
-/

namespace A219555.P17470276099902954434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327116 (A133263 n).toNat + A087135 n

end

end A219555.P17470276099902954434

/-!
# A219557: Sum of numbers of bipartite partitions of (n,k) into distinct pairs for 0<=k<=n.

The programs for A219557, there is no canonical definition to state claims against.
-/

/-! ## A219557.P16592205282220979954

`∑[A290653(n)]-A227322(n)`
-/

namespace A219557.P16592205282220979954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290653 (n + 15)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A227322 n

end

end A219557.P16592205282220979954

/-! ## A219557.P1807562247357454659

`row(A339841(A390997(n+1)))`
-/

namespace A219557.P1807562247357454659
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A339841 (A390997 (n + 1)).toNat).toNat

end

end A219557.P1807562247357454659

/-!
# A219558: Number of odd prime pairs {p,q} (p>q) such that p+(1+(n mod 2))q=n and ((p-1-(n mod 2))/q)=((q+1)/p)=1 where (-) denotes the Legendre symbol.

The programs for A219558, there is no canonical definition to state claims against.
-/

/-! ## A219558.P8849242059224694667

`A056239(A154983(n))%A001055(n+5)`
-/

namespace A219558.P8849242059224694667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056239 (A154983 n).toNat) (A001055 (n + 5))

end

end A219558.P8849242059224694667

/-! ## A219558.P2494331941884215159

`val(A057164(A325831(n+3)), A049613(n+3))`
-/

namespace A219558.P2494331941884215159
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A057164 (A325831 (n + 3)).toNat).toNat (A049613 (n + 3)).toNat

end

end A219558.P2494331941884215159

/-! ## A219558.P16508483362085129466

`n%∑{e}[∏{p}[A160562(n)+1, #], #]`
-/

namespace A219558.P16508483362085129466
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160562 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A219558.P16508483362085129466

/-! ## A219558.P15472998095045703973

`A397411(n)%A095345(n+1)`
-/

namespace A219558.P15472998095045703973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A397411 n) (A095345 (n + 1))

end

end A219558.P15472998095045703973

/-! ## A219558.P7328275215440314474

`A297537(n+1)%A095345(n+1)`
-/

namespace A219558.P7328275215440314474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A297537 (n + 1)) (A095345 (n + 1))

end

end A219558.P7328275215440314474

/-!
# A219559: Primes of the form x^3 + 2*y^3, with nonnegative x and y.

The programs for A219559, there is no canonical definition to state claims against.
-/

/-! ## A219559.P13737000858531223845

`A333200(A056441(n+2))`
-/

namespace A219559.P13737000858531223845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333200 (A056441 (n + 2)).toNat

end

end A219559.P13737000858531223845

/-! ## A219559.P8955728690727927774

`∩[A089160(n+1), A104885(n+1)]`
-/

namespace A219559.P8955728690727927774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089160 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219559.P8955728690727927774

/-!
# A219560: Number of tripartite partitions of (n,n,n) into distinct triples.

The programs for A219560, there is no canonical definition to state claims against.
-/

/-! ## A219560.P10348564204139566741

`A219585(∑[n+4]+2)`
-/

namespace A219560.P10348564204139566741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219585 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219560.P10348564204139566741

/-! ## A219560.P10281818944638848985

`record[gcd(A219585(n), A326925(n+1))]`
-/

namespace A219560.P10281818944638848985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A219585 n) (A326925 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219560.P10281818944638848985

/-!
# A219561: Number of 4-partite partitions of (n,n,n,n) into distinct quadruples.

The programs for A219561, there is no canonical definition to state claims against.
-/

/-! ## A219561.P8254578210590068299

`A219585(eq[4, A025581(n)])`
-/

namespace A219561.P8254578210590068299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219585 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219561.P8254578210590068299

/-!
# A219562: a(n) = Sum_{k=0..n} binomial(n+k,k)^4.

The programs for A219562, the canonical program `A219562.P18243605704865497449` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219562 has offset 0).

The definition of A219562 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+#, #)^4]` (program `A219562.P18243605704865497449`, by `A219562.P18243605704865497449.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219562.P18243605704865497449

`∑{#}[n, C(n+#, #)^4]`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219562

/-- `∑{#}[n, C(n+#, #)^4]` -/
def P18243605704865497449.Spec : Prop :=
  ∀ n, (P18243605704865497449.a n : ℤ) = A219562 n

theorem P18243605704865497449.correct : P18243605704865497449.Spec := by
  intro n
  simp only [A219562]

end A219562

/-! ## A219562.P435760901683158621

`∑{#}[2*n, C(#, n)²²]`
-/

namespace A219562.P435760901683158621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose k n ^ 2) ^ 2

end

end A219562.P435760901683158621

namespace A219562

/-- `∑{#}[2*n, C(#, n)²²]` -/
def P435760901683158621.Spec : Prop :=
  ∀ n, (P435760901683158621.a n : ℤ) = A219562 n

end A219562

/-! ## A219562.P3387922357941458723

`∑{#}[2*n, (C(#, n)^2)^2]`
-/

namespace A219562.P3387922357941458723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose k n ^ 2) ^ 2

end

end A219562.P3387922357941458723

namespace A219562

/-- `∑{#}[2*n, (C(#, n)^2)^2]` -/
def P3387922357941458723.Spec : Prop :=
  ∀ n, (P3387922357941458723.a n : ℤ) = A219562 n

end A219562

/-!
# A219564: Sum(binomial(n+k,k)^6, k=0..n).

The programs for A219564, there is no canonical definition to state claims against.
-/

/-! ## A219564.P16096714591005505909

`∑{#}[2*n, (C(#, n)^3)²]`
-/

namespace A219564.P16096714591005505909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose k n ^ 3) ^ 2

end

end A219564.P16096714591005505909

/-!
# A219565: Number of 5-partite partitions of (n,n,n,n,n) into distinct quintuples.

The programs for A219565, there is no canonical definition to state claims against.
-/

/-! ## A219565.P10543796348341049557

`A219585(A055999(n+3))`
-/

namespace A219565.P10543796348341049557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219585 (A055999 (n + 3)).toNat

end

end A219565.P10543796348341049557

/-! ## A219565.P8942583802098114038

`record[A219585(A055999(A008611(n)))]`
-/

namespace A219565.P8942583802098114038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219585 (A055999 (A008611 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219565.P8942583802098114038

/-! ## A219565.P11345826306485521819

`record[A219585(A055999(A028242(n)))]`
-/

namespace A219565.P11345826306485521819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219585 (A055999 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219565.P11345826306485521819

/-! ## A219565.P2393373576013277644

`record[A219585(A055999(A053260(n)))]`
-/

namespace A219565.P2393373576013277644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219585 (A055999 (A053260 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219565.P2393373576013277644

/-!
# A219566: Unmatched value maps: number of nX3 binary arrays indicating the locations of corresponding elements not equal to any king-move neighbor in a random 0..3 nX3 array.

The programs for A219566, there is no canonical definition to state claims against.
-/

/-! ## A219566.P4785495992177815082

`A219569(∑[n+2]+4)`
-/

namespace A219566.P4785495992177815082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219569 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219566.P4785495992177815082

/-! ## A219566.P1421269607684657993

`record[A219569(n+4)/A051380(n)]`
-/

namespace A219566.P1421269607684657993
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219569 (n + 4) : ℚ) / (A051380 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219566.P1421269607684657993

/-!
# A219567: Unmatched value maps: number of nX4 binary arrays indicating the locations of corresponding elements not equal to any king-move neighbor in a random 0..3 nX4 array.

The programs for A219567, there is no canonical definition to state claims against.
-/

/-! ## A219567.P14353356463122712834

`A219569(A141214(n)+7)`
-/

namespace A219567.P14353356463122712834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219569 (A141214 n + 7).toNat

end

end A219567.P14353356463122712834

/-! ## A219567.P4860653873247333585

`A219569(A020752(n+1))`
-/

namespace A219567.P4860653873247333585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219569 (A020752 (n + 1)).toNat

end

end A219567.P4860653873247333585

/-!
# A219568: Unmatched value maps: number of nX5 binary arrays indicating the locations of corresponding elements not equal to any king-move neighbor in a random 0..3 nX5 array.

The programs for A219568, there is no canonical definition to state claims against.
-/

/-! ## A219568.P10601297010273543360

`A219569(∑[n+5]+6)`
-/

namespace A219568.P10601297010273543360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219569 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A219568.P10601297010273543360

/-!
# A219570: Triangular array read by rows. T(n,k) is the number of necklaces (turning over is not allowed) of n labeled black or white beads having exactly k black beads.

The programs for A219570, the canonical program `A219570.P5022397674344438338` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219570 has offset 0).

The definition of A219570 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1975 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219570.P5022397674344438338

`(T(n-1,k-1)+T(n-1,k))*(row(n)-1)` with `a(0)=0, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219570

/-- `(T(n-1,k-1)+T(n-1,k))*(row(n)-1)` -/
def P5022397674344438338.Spec : Prop :=
  ∀ n, P5022397674344438338.a n = A219570 n

theorem P5022397674344438338.correct : P5022397674344438338.Spec := by
  intro n
  simp only [A219570]

end A219570

/-! ## A219570.P9435207159478023556

`A007318(n)*A104150(A003056(n))`
-/

namespace A219570.P9435207159478023556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A104150 (A003056 n).toNat

end

end A219570.P9435207159478023556

namespace A219570

/-- `A007318(n)*A104150(A003056(n))` -/
def P9435207159478023556.Spec : Prop :=
  ∀ n, P9435207159478023556.a n = A219570 n

end A219570

/-! ## A219570.P12053992815736561978

`abs(A104150(A003056(n))*A108086(n))`
-/

namespace A219570.P12053992815736561978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104150 (A003056 n).toNat * A108086 n|

end

end A219570.P12053992815736561978

namespace A219570

/-- `abs(A104150(A003056(n))*A108086(n))` -/
def P12053992815736561978.Spec : Prop :=
  ∀ n, P12053992815736561978.a n = A219570 n

end A219570

/-! ## A219570.P14538888066164789773

`sqrt(A008459(n))*A104150(A003056(n))`
-/

namespace A219570.P14538888066164789773
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A104150 (A003056 n).toNat : ℝ)

end

end A219570.P14538888066164789773

namespace A219570

/-- `sqrt(A008459(n))*A104150(A003056(n))` -/
def P14538888066164789773.Spec : Prop :=
  ∀ n, P14538888066164789773.a n = (A219570 n : ℝ)

end A219570

/-! ## A219570.P13159460973819007828

`Δ[A102363(n)]*A104150(A003056(n))`
-/

namespace A219570.P13159460973819007828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A104150 (A003056 n).toNat

end

end A219570.P13159460973819007828

namespace A219570

/-- `Δ[A102363(n)]*A104150(A003056(n))` -/
def P13159460973819007828.Spec : Prop :=
  ∀ n, P13159460973819007828.a n = A219570 n

end A219570

/-! ## A219570.P1770329271567781415

`(A014473(n)+1)*A104150(A003056(n))`
-/

namespace A219570.P1770329271567781415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A104150 (A003056 n).toNat

end

end A219570.P1770329271567781415

namespace A219570

/-- `(A014473(n)+1)*A104150(A003056(n))` -/
def P1770329271567781415.Spec : Prop :=
  ∀ n, P1770329271567781415.a n = A219570 n

end A219570

/-! ## A219570.P2696666686921894940

`A104150(A003056(n))/2*A028326(n)`
-/

namespace A219570.P2696666686921894940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104150 (A003056 n).toNat : ℚ) / 2 * (A028326 n : ℚ)

end

end A219570.P2696666686921894940

namespace A219570

/-- `A104150(A003056(n))/2*A028326(n)` -/
def P2696666686921894940.Spec : Prop :=
  ∀ n, P2696666686921894940.a n = (A219570 n : ℚ)

end A219570

/-!
# A219571: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X n array.

The programs for A219571, there is no canonical definition to state claims against.
-/

/-! ## A219571.P3133145998609162086

`A219578(∑[4*n]+1)`
-/

namespace A219571.P3133145998609162086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219571.P3133145998609162086

/-!
# A219572: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X 2 array.

The programs for A219572, the canonical program `A219572.P7663108707385631491` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219572 has offset 1).

The definition of A219572 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219572.P7663108707385631491

`ogf((4-23x+86x^2-218x^3+376x^4-420x^5+296x^6-127x^7+33x^8-5x^9)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219572

/-- `ogf((4-23x+86x^2-218x^3+376x^4-420x^5+296x^6-127x^7+33x^8-5x^9)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P7663108707385631491.Spec : Prop :=
  ∀ n, P7663108707385631491.a n = A219572 (n + 1)

theorem P7663108707385631491.correct : P7663108707385631491.Spec := by
  intro n
  simp only [A219572, Nat.add_sub_cancel]

end A219572

/-! ## A219572.P15473748534116238083

`A219578(∑[2+n])`
-/

namespace A219572.P15473748534116238083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219572.P15473748534116238083

namespace A219572

/-- `A219578(∑[2+n])` -/
def P15473748534116238083.Spec : Prop :=
  ∀ n, P15473748534116238083.a n = A219572 (n + 1)

end A219572

/-! ## A219572.P5645657322955148124

`A220044(∑[2+n])`
-/

namespace A219572.P5645657322955148124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220044 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219572.P5645657322955148124

namespace A219572

/-- `A220044(∑[2+n])` -/
def P5645657322955148124.Spec : Prop :=
  ∀ n, P5645657322955148124.a n = A219572 (n + 1)

end A219572

/-! ## A219572.P6610393037954846557

`record[A219578(∑[A152271(n)])]`
-/

namespace A219572.P6610393037954846557
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219572.P6610393037954846557

namespace A219572

/-- `record[A219578(∑[A152271(n)])]` -/
def P6610393037954846557.Spec : Prop :=
  ∀ n, P6610393037954846557.a n = A219572 (n + 1)

end A219572

/-! ## A219572.P14518851441248037622

`record[A219578(A117142(n+1))]`
-/

namespace A219572.P14518851441248037622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (A117142 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219572.P14518851441248037622

namespace A219572

/-- `record[A219578(A117142(n+1))]` -/
def P14518851441248037622.Spec : Prop :=
  ∀ n, P14518851441248037622.a n = A219572 (n + 1)

end A219572

/-!
# A219573: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX3 array.

The programs for A219573, there is no canonical definition to state claims against.
-/

/-! ## A219573.P5514514786890460110

`A219578(∑[n+3]+1)`
-/

namespace A219573.P5514514786890460110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219573.P5514514786890460110

/-!
# A219574: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X 4 array.

The programs for A219574, there is no canonical definition to state claims against.
-/

/-! ## A219574.P15967456825852147209

`A219578(∑[n+4]+3)`
-/

namespace A219574.P15967456825852147209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A219574.P15967456825852147209

/-!
# A219575: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX5 array.

The programs for A219575, there is no canonical definition to state claims against.
-/

/-! ## A219575.P1092168945335823219

`A219578(∑[n+5]+6)`
-/

namespace A219575.P1092168945335823219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A219575.P1092168945335823219

/-! ## A219575.P17519577079602391676

`A219578(eq[4, A193592(n)])%A145164(n+3)`
-/

namespace A219575.P17519577079602391676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A219578 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A145164 (n + 3))

end

end A219575.P17519577079602391676

/-!
# A219576: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX6 array.

The programs for A219576, there is no canonical definition to state claims against.
-/

/-! ## A219576.P13048597263533742908

`A219578(A052905(n+3))`
-/

namespace A219576.P13048597263533742908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (A052905 (n + 3)).toNat

end

end A219576.P13048597263533742908

/-!
# A219577: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX7 array.

The programs for A219577, there is no canonical definition to state claims against.
-/

/-! ## A219577.P9398917233982145161

`A219578(A055999(n+4))`
-/

namespace A219577.P9398917233982145161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (A055999 (n + 4)).toNat

end

end A219577.P9398917233982145161

/-!
# A219579: Number of 2 X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 2 X n array.

The programs for A219579, the canonical program `A219579.P17477649121507766726` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219579 has offset 1).

The definition of A219579 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219579.P17477649121507766726

`ogf((4-11x+33x^2-59x^3+50x^4-17x^5+3x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219579

/-- `ogf((4-11x+33x^2-59x^3+50x^4-17x^5+3x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P17477649121507766726.Spec : Prop :=
  ∀ n, P17477649121507766726.a n = A219579 (n + 1)

theorem P17477649121507766726.correct : P17477649121507766726.Spec := by
  intro n
  simp only [A219579, Nat.add_sub_cancel]

end A219579

/-! ## A219579.P16715612119452291194

`A219578(∑[n+1]+2)`
-/

namespace A219579.P16715612119452291194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219579.P16715612119452291194

namespace A219579

/-- `A219578(∑[n+1]+2)` -/
def P16715612119452291194.Spec : Prop :=
  ∀ n, P16715612119452291194.a n = A219579 (n + 1)

end A219579

/-! ## A219579.P14508084271139302279

`record[A010054(n)*A219578(n+2)]`
-/

namespace A219579.P14508084271139302279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A219578 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219579.P14508084271139302279

namespace A219579

/-- `record[A010054(n)*A219578(n+2)]` -/
def P14508084271139302279.Spec : Prop :=
  ∀ n, P14508084271139302279.a n = A219579 (n + 1)

end A219579

/-! ## A219579.P13259967264901659247

`record[root(A219578(n+1), A321601(n))]`
-/

namespace A219579.P13259967264901659247
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A219578 (n + 1) : ℝ) ^ (1 / (A321601 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219579.P13259967264901659247

namespace A219579

/-- `record[root(A219578(n+1), A321601(n))]` -/
def P13259967264901659247.Spec : Prop :=
  ∀ n, P13259967264901659247.a n = (A219579 (n + 1) : ℝ)

end A219579

/-!
# A219580: Number of 3 X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 3 X n array.

The programs for A219580, there is no canonical definition to state claims against.
-/

/-! ## A219580.P12221292188515654668

`A219578(∑[n+2]+4)`
-/

namespace A219580.P12221292188515654668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219580.P12221292188515654668

/-! ## A219580.P13269242802220866577

`record[A219578(n+4)/A035342(n+1)]`
-/

namespace A219580.P13269242802220866577
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219578 (n + 4) : ℚ) / (A035342 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219580.P13269242802220866577

/-!
# A219581: Number of 4Xn arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 4Xn array.

The programs for A219581, there is no canonical definition to state claims against.
-/

/-! ## A219581.P17945987611883904308

`A219578(A145018(n+4))`
-/

namespace A219581.P17945987611883904308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (A145018 (n + 4)).toNat

end

end A219581.P17945987611883904308

/-!
# A219582: Number of 5 X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 5 X n array.

The programs for A219582, there is no canonical definition to state claims against.
-/

/-! ## A219582.P8046169236839093168

`A219578(A167499(n+3))`
-/

namespace A219582.P8046169236839093168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (A167499 (n + 3)).toNat

end

end A219582.P8046169236839093168

/-!
# A219583: Number of 6Xn arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 6Xn array.

The programs for A219583, there is no canonical definition to state claims against.
-/

/-! ## A219583.P8280778163875436701

`A219578(A166136(n+4))`
-/

namespace A219583.P8280778163875436701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (A166136 (n + 4)).toNat

end

end A219583.P8280778163875436701

/-!
# A219584: Number of 7Xn arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 7Xn array.

The programs for A219584, there is no canonical definition to state claims against.
-/

/-! ## A219584.P8537642337697930614

`A219578(A167487(n+5))`
-/

namespace A219584.P8537642337697930614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219578 (A167487 (n + 5)).toNat

end

end A219584.P8537642337697930614

/-!
# A219586: Greatest prime factor of Product_{x=1..n} (x^2 + 1).

The programs for A219586, the canonical program `A219586.P8489938575540771225` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219586 has offset 1).

The definition of A219586 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219586.P8489938575540771225

`max(A014442(n+1), a(n-1))` with `a(0)=2`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A219586

/-- `max(A014442(n+1), a(n-1))` -/
def P8489938575540771225.Spec : Prop :=
  ∀ n, P8489938575540771225.a n = A219586 (n + 1)

theorem P8489938575540771225.correct : P8489938575540771225.Spec := by
  intro n
  simp only [A219586, Nat.add_sub_cancel]

end A219586

/-! ## A219586.P2321597950602076792

`max(A120294(n+1), a(n-1))` with `a(0)=2`
-/

namespace A219586.P2321597950602076792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  max (A120294 (n + 1)) (a (n - 1))

end

end A219586.P2321597950602076792

namespace A219586

/-- `max(A120294(n+1), a(n-1))` -/
def P2321597950602076792.Spec : Prop :=
  ∀ n, P2321597950602076792.a n = A219586 (n + 1)

end A219586

/-! ## A219586.P442279577474235724

`A006530(((n+1)²+1)*a(n-1))` with `a(0)=2`
-/

namespace A219586.P442279577474235724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A006530 (((n + 1) ^ 2 + 1 : ℤ) * a (n - 1)).toNat

end

end A219586.P442279577474235724

namespace A219586

/-- `A006530(((n+1)²+1)*a(n-1))` -/
def P442279577474235724.Spec : Prop :=
  ∀ n, P442279577474235724.a n = A219586 (n + 1)

end A219586

/-!
# A219587: Noncrossing, nonnesting, 2-arc-colored permutations on the set {1..n} where lower arcs even of different colors do not cross.

The programs for A219587, the canonical program `A219587.P7435029375094872280` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219587 has offset 0).

The definition of A219587 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219587.P16575693656897096884

`ogf((1-5x)/(1-7x+6x^2+4x^3))`
-/

namespace A219587.P16575693656897096884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5] [1, -7, 6, 4] n

end

end A219587.P16575693656897096884

namespace A219587

/-- `ogf((1-5x)/(1-7x+6x^2+4x^3))` -/
def P16575693656897096884.Spec : Prop :=
  ∀ n, P16575693656897096884.a n = A219587 n

/-- Found by the tactic `generating_function`. -/
theorem P16575693656897096884.correct : P16575693656897096884.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219587, Nat.add_sub_cancel, A219587.P16575693656897096884.a, A219587.P7435029375094872280.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A219587

/-! ## A219587.P7435029375094872280

`7*a(n-1)-6*a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=8`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219587

/-- `7*a(n-1)-6*a(n-2)-4*a(n-3)` -/
def P7435029375094872280.Spec : Prop :=
  ∀ n, P7435029375094872280.a n = A219587 n

theorem P7435029375094872280.correct : P7435029375094872280.Spec := by
  intro n
  simp only [A219587]

end A219587

/-! ## A219587.P13803201234886557094

`A035114(A001108(n)+n+1)`
-/

namespace A219587.P13803201234886557094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035114 (A001108 n + (n + 1 : ℤ)).toNat

end

end A219587.P13803201234886557094

namespace A219587

/-- `A035114(A001108(n)+n+1)` -/
def P13803201234886557094.Spec : Prop :=
  ∀ n, P13803201234886557094.a n = A219587 n

end A219587

/-!
# A219588: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 n X n array.

The programs for A219588, there is no canonical definition to state claims against.
-/

/-! ## A219588.P580814317826968738

`A219595(∑[4*n]+1)`
-/

namespace A219588.P580814317826968738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219588.P580814317826968738

/-! ## A219588.P7542316589236731441

`record[A219595(record[A326657(n)])]`
-/

namespace A219588.P7542316589236731441
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326657 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219588.P7542316589236731441

/-! ## A219588.P8112125823753945209

`record[A003982(n)*A219595(n+1)]`
-/

namespace A219588.P8112125823753945209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A219595 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219588.P8112125823753945209

/-!
# A219589: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 n X 2 array.

The programs for A219589, the canonical program `A219589.P14505810363358247984` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219589 has offset 1).

The definition of A219589 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219589.P2959059147713428754

`ogf((3-8x+16x^2-19x^3+12x^4-2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219589.P2959059147713428754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -8, 16, -19, 12, -2] [1, -5, 10, -10, 5, -1] n

end

end A219589.P2959059147713428754

namespace A219589

/-- `ogf((3-8x+16x^2-19x^3+12x^4-2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2959059147713428754.Spec : Prop :=
  ∀ n, P2959059147713428754.a n = A219589 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2959059147713428754.correct : P2959059147713428754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219589, Nat.add_sub_cancel, A219589.P2959059147713428754.a, A219589.P14505810363358247984.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A219589

/-! ## A219589.P14505810363358247984

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=7, a(2)=21, a(3)=46, a(4)=87, a(5)=151`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219589

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P14505810363358247984.Spec : Prop :=
  ∀ n, P14505810363358247984.a n = A219589 (n + 1)

theorem P14505810363358247984.correct : P14505810363358247984.Spec := by
  intro n
  simp only [A219589, Nat.add_sub_cancel]

end A219589

/-! ## A219589.P15153814993111460027

`A136396(round(sqrt(n²+1)))+∑[5*n]-n`
-/

namespace A219589.P15153814993111460027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136396 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ))

end

end A219589.P15153814993111460027

namespace A219589

/-- `A136396(round(sqrt(n²+1)))+∑[5*n]-n` -/
def P15153814993111460027.Spec : Prop :=
  ∀ n, P15153814993111460027.a n = A219589 (n + 1)

end A219589

/-! ## A219589.P9049468935604740968

`A219810(n+1)+A074742(n)-2`
-/

namespace A219589.P9049468935604740968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219810 (n + 1) + (A074742 n - 2)

end

end A219589.P9049468935604740968

namespace A219589

/-- `A219810(n+1)+A074742(n)-2` -/
def P9049468935604740968.Spec : Prop :=
  ∀ n, P9049468935604740968.a n = A219589 (n + 1)

end A219589

/-! ## A219589.P7917631069308026751

`A219810(n+1)+∑[A000096(n)]-n`
-/

namespace A219589.P7917631069308026751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219810 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ))

end

end A219589.P7917631069308026751

namespace A219589

/-- `A219810(n+1)+∑[A000096(n)]-n` -/
def P7917631069308026751.Spec : Prop :=
  ∀ n, P7917631069308026751.a n = A219589 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7917631069308026751.correct : P7917631069308026751.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219589] [A219589.P7917631069308026751.f1, A219589.P7917631069308026751.a, A219589.P14505810363358247984.a] [A000096, A000096.P6925830517264718723.a, A219810, A219810.P7809501357389611393.a]

end A219589

/-! ## A219589.P17555034411630043621

`A219810(n+1)-n²+A000326(n)+A000292(n)`
-/

namespace A219589.P17555034411630043621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219810 (n + 1) - (n ^ 2 : ℤ) + (A000326 n + A000292 n)

end

end A219589.P17555034411630043621

namespace A219589

/-- `A219810(n+1)-n²+A000326(n)+A000292(n)` -/
def P17555034411630043621.Spec : Prop :=
  ∀ n, P17555034411630043621.a n = A219589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17555034411630043621.correct : P17555034411630043621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219589] [A219589.P17555034411630043621.a, A219589.P14505810363358247984.a] [A000292, A000292.P18322089543142633594.a, A000326, A000326.P15785277619453972366.a, A219810, A219810.P7809501357389611393.a]

end A219589

/-! ## A219589.P13444661832241403374

`A219810(n+1)+A000292(n)+A000384(n)-A000326(n)`
-/

namespace A219589.P13444661832241403374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219810 (n + 1) + (A000292 n + (A000384 n - A000326 n))

end

end A219589.P13444661832241403374

namespace A219589

/-- `A219810(n+1)+A000292(n)+A000384(n)-A000326(n)` -/
def P13444661832241403374.Spec : Prop :=
  ∀ n, P13444661832241403374.a n = A219589 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13444661832241403374.correct : P13444661832241403374.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219589] [A219589.P13444661832241403374.a, A219589.P14505810363358247984.a] [A000292, A000292.P18322089543142633594.a, A000326, A000326.P15785277619453972366.a, A000384, A000384.P5392390561999168282.a, A219810, A219810.P7809501357389611393.a]

end A219589

/-!
# A219590: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 n X 3 array.

The programs for A219590, there is no canonical definition to state claims against.
-/

/-! ## A219590.P16104315301035392125

`A219595(∑[n+3]+1)`
-/

namespace A219590.P16104315301035392125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219590.P16104315301035392125

/-! ## A219590.P9914549665415720497

`record[A219595(A198464(n+1))]`
-/

namespace A219590.P9914549665415720497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219590.P9914549665415720497

/-!
# A219591: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 nX4 array.

The programs for A219591, there is no canonical definition to state claims against.
-/

/-! ## A219591.P13672343719404735081

`A219595(∑[n+4]+3)`
-/

namespace A219591.P13672343719404735081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A219591.P13672343719404735081

/-!
# A219592: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 nX5 array.

The programs for A219592, there is no canonical definition to state claims against.
-/

/-! ## A219592.P2995038907339948538

`A219595(Δ[A264443(n)])`
-/

namespace A219592.P2995038907339948538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (f1 (n + 1) - f1 n).toNat

end

end A219592.P2995038907339948538

/-!
# A219593: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 nX6 array.

The programs for A219593, there is no canonical definition to state claims against.
-/

/-! ## A219593.P11836628630683651045

`A219595(A052905(n+3))`
-/

namespace A219593.P11836628630683651045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (A052905 (n + 3)).toNat

end

end A219593.P11836628630683651045

/-!
# A219594: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 nX7 array.

The programs for A219594, there is no canonical definition to state claims against.
-/

/-! ## A219594.P8774951682801883481

`A219595(A055999(n+4))`
-/

namespace A219594.P8774951682801883481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (A055999 (n + 4)).toNat

end

end A219594.P8774951682801883481

/-!
# A219596: Number of 3 X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 3 X n array.

The programs for A219596, there is no canonical definition to state claims against.
-/

/-! ## A219596.P5829438482966062303

`A219595(∑[n+2]+4)`
-/

namespace A219596.P5829438482966062303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219596.P5829438482966062303

/-! ## A219596.P14309212984430473454

`record[A219595(n+4)/A109962(n)]`
-/

namespace A219596.P14309212984430473454
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219595 (n + 4) : ℚ) / (A109962 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219596.P14309212984430473454

/-! ## A219596.P14479291547361653690

`record[gcd(A025581(n), A219595(n+4))]`
-/

namespace A219596.P14479291547361653690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A219595 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219596.P14479291547361653690

/-! ## A219596.P18249113653963786972

`record[A154990(n+1)*A219595(n+4)]`
-/

namespace A219596.P18249113653963786972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154990 (n + 1) * A219595 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219596.P18249113653963786972

/-!
# A219597: Number of 4Xn arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 4Xn array.

The programs for A219597, there is no canonical definition to state claims against.
-/

/-! ## A219597.P10366459061424819595

`A219595(C(n+5, 2)-n)`
-/

namespace A219597.P10366459061424819595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (Nat.choose (n + 5) 2 - n)

end

end A219597.P10366459061424819595

/-!
# A219598: Number of 5Xn arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 5Xn array.

The programs for A219598, there is no canonical definition to state claims against.
-/

/-! ## A219598.P5983633989623383598

`A219595(A167499(3+n))`
-/

namespace A219598.P5983633989623383598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (A167499 (3 + n)).toNat

end

end A219598.P5983633989623383598

/-!
# A219599: Number of 6Xn arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 6Xn array.

The programs for A219599, there is no canonical definition to state claims against.
-/

/-! ## A219599.P18318846663110730966

`A219595(A166136(n+4))`
-/

namespace A219599.P18318846663110730966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219595 (A166136 (n + 4)).toNat

end

end A219599.P18318846663110730966

