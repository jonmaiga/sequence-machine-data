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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A259503: Numbers k such that k^2+1 is the product of a Fibonacci number and a Lucas number.

The programs for A259503, there is no canonical definition to state claims against.
-/

/-! ## A259503.P14489259095567768318

`2^floor(2^n/9)+n-1`
-/

namespace A259503.P14489259095567768318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(2 ^ n : ℚ) / 9⌋ : ℤ) + ((n : ℤ) - 1 : ℚ)

end

end A259503.P14489259095567768318

/-! ## A259503.P11448484929996889938

`record[A084376(T(n-1,k-1))]` with `a(0)=0`
-/

namespace A259503.P11448484929996889938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A084376 (SequenceMachineLib.triUpLeft f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259503.P11448484929996889938

/-! ## A259503.P9047073825416180428

`A084376(a(n-1))` with `a(0)=0`
-/

namespace A259503.P9047073825416180428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A084376 (a (n - 1)).toNat

end

end A259503.P9047073825416180428

/-!
# A259504: Numbers k such that k and k+1 are the product of exactly three (not necessarily distinct) primes.

The programs for A259504, the canonical program `A259504.P12940517379803908616` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259504 has offset 1).

The definition of A259504 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3106 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259504.P3606997898509802233

`filter[A114436(1+n), A358753(#)]`
-/

namespace A259504.P3606997898509802233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114436 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A259504.P3606997898509802233

namespace A259504

/-- `filter[A114436(1+n), A358753(#)]` -/
def P3606997898509802233.Spec : Prop :=
  ∀ n, P3606997898509802233.a n = A259504 (n + 1)

end A259504

/-! ## A259504.P12940517379803908616

`filter[A114436(1+n), A373975(#)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A259504

/-- `filter[A114436(1+n), A373975(#)]` -/
def P12940517379803908616.Spec : Prop :=
  ∀ n, P12940517379803908616.a n = A259504 (n + 1)

theorem P12940517379803908616.correct : P12940517379803908616.Spec := by
  intro n
  simp only [A259504, Nat.add_sub_cancel]

end A259504

/-! ## A259504.P6834946487152179738

`∩[A045920(n+1), A114436(n+1)]`
-/

namespace A259504.P6834946487152179738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259504.P6834946487152179738

namespace A259504

/-- `∩[A045920(n+1), A114436(n+1)]` -/
def P6834946487152179738.Spec : Prop :=
  ∀ n, (P6834946487152179738.a n : ℤ) = A259504 (n + 1)

end A259504

/-! ## A259504.P3101381735209191898

`A014612(eq[1, A114403(n+1)]+1)`
-/

namespace A259504.P3101381735209191898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A259504.P3101381735209191898

namespace A259504

/-- `A014612(eq[1, A114403(n+1)]+1)` -/
def P3101381735209191898.Spec : Prop :=
  ∀ n, P3101381735209191898.a n = A259504 (n + 1)

end A259504

/-! ## A259504.P6015519246112387534

`∩[A014612(n+1), A045920(n+1)]`
-/

namespace A259504.P6015519246112387534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045920 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259504.P6015519246112387534

namespace A259504

/-- `∩[A014612(n+1), A045920(n+1)]` -/
def P6015519246112387534.Spec : Prop :=
  ∀ n, (P6015519246112387534.a n : ℤ) = A259504 (n + 1)

end A259504

/-! ## A259504.P10586961470600976094

`∩[A014612(n+1), A114436(n+1)]`
-/

namespace A259504.P10586961470600976094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259504.P10586961470600976094

namespace A259504

/-- `∩[A014612(n+1), A114436(n+1)]` -/
def P10586961470600976094.Spec : Prop :=
  ∀ n, (P10586961470600976094.a n : ℤ) = A259504 (n + 1)

end A259504

/-! ## A259504.P8746466418988001610

`A184752(eq[1, A114403(n+1)]+1)+1`
-/

namespace A259504.P8746466418988001610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184752 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) + 1

end

end A259504.P8746466418988001610

namespace A259504

/-- `A184752(eq[1, A114403(n+1)]+1)+1` -/
def P8746466418988001610.Spec : Prop :=
  ∀ n, P8746466418988001610.a n = A259504 (n + 1)

end A259504

/-! ## A259504.P16351067972439126935

`∩[A014612(n+2)-1, A014612(n+2)]`
-/

namespace A259504.P16351067972439126935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 2) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259504.P16351067972439126935

namespace A259504

/-- `∩[A014612(n+2)-1, A014612(n+2)]` -/
def P16351067972439126935.Spec : Prop :=
  ∀ n, (P16351067972439126935.a n : ℤ) = A259504 (n + 1)

end A259504

/-! ## A259504.P16903477224693030982

`∩[A114436(n+1), A358763(n+1)]`
-/

namespace A259504.P16903477224693030982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259504.P16903477224693030982

namespace A259504

/-- `∩[A114436(n+1), A358763(n+1)]` -/
def P16903477224693030982.Spec : Prop :=
  ∀ n, (P16903477224693030982.a n : ℤ) = A259504 (n + 1)

end A259504

/-! ## A259504.P2474939219791029875

`∩[A114436(n+1), A145784(n+1)]`
-/

namespace A259504.P2474939219791029875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259504.P2474939219791029875

namespace A259504

/-- `∩[A114436(n+1), A145784(n+1)]` -/
def P2474939219791029875.Spec : Prop :=
  ∀ n, (P2474939219791029875.a n : ℤ) = A259504 (n + 1)

end A259504

/-! ## A259504.P5603087414936742607

`∩[A114436(n+1), A357077(n+1)]`
-/

namespace A259504.P5603087414936742607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259504.P5603087414936742607

namespace A259504

/-- `∩[A114436(n+1), A357077(n+1)]` -/
def P5603087414936742607.Spec : Prop :=
  ∀ n, (P5603087414936742607.a n : ℤ) = A259504 (n + 1)

end A259504

/-! ## A259504.P18184413491434217594

`filter[A045920(n+1), A101605(#)]`
-/

namespace A259504.P18184413491434217594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045920 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101605 (f1 j).toNat = 1) n)

end

end A259504.P18184413491434217594

namespace A259504

/-- `filter[A045920(n+1), A101605(#)]` -/
def P18184413491434217594.Spec : Prop :=
  ∀ n, P18184413491434217594.a n = A259504 (n + 1)

end A259504

/-! ## A259504.P6015659974695304626

`filter[A114436(n+1), A101605(#)]`
-/

namespace A259504.P6015659974695304626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114436 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101605 (f1 j).toNat = 1) n)

end

end A259504.P6015659974695304626

namespace A259504

/-- `filter[A114436(n+1), A101605(#)]` -/
def P6015659974695304626.Spec : Prop :=
  ∀ n, P6015659974695304626.a n = A259504 (n + 1)

end A259504

/-! ## A259504.P7453208477928917319

`eq[2, A101605(n+1)+A101605(A257143(n))]`
-/

namespace A259504.P7453208477928917319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101605 (n + 1) + A101605 (A257143 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A259504.P7453208477928917319

namespace A259504

/-- `eq[2, A101605(n+1)+A101605(A257143(n))]` -/
def P7453208477928917319.Spec : Prop :=
  ∀ n, (P7453208477928917319.a n : ℤ) = A259504 (n + 1)

end A259504

/-!
# A259507: Number of (n+1)X(n+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259507, there is no canonical definition to state claims against.
-/

/-! ## A259507.P8809854899868403794

`A259515(∑[4*n]+1)`
-/

namespace A259507.P8809854899868403794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A259507.P8809854899868403794

/-! ## A259507.P13882443945298913349

`record[A003982(n)*A259515(n+1)]`
-/

namespace A259507.P13882443945298913349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A259515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259507.P13882443945298913349

/-! ## A259507.P2462495795593308966

`record[gcd(A114327(n), A259515(n+1))]`
-/

namespace A259507.P2462495795593308966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A259515 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259507.P2462495795593308966

/-!
# A259508: Number of (n+1) X (1+1) 0..1 arrays with each 2 X 2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259508, the canonical program `A259508.P4171524389760513125` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259508 has offset 1).

The definition of A259508 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 221 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259508.P1379191579814085620

`ogf((11+9x-8x^2)/(1-2x-3x^2+2x^3))`
-/

namespace A259508.P1379191579814085620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, 9, -8] [1, -2, -3, 2] n

end

end A259508.P1379191579814085620

namespace A259508

/-- `ogf((11+9x-8x^2)/(1-2x-3x^2+2x^3))` -/
def P1379191579814085620.Spec : Prop :=
  ∀ n, P1379191579814085620.a n = A259508 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1379191579814085620.correct : P1379191579814085620.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259508, Nat.add_sub_cancel, A259508.P1379191579814085620.a, A259508.P4171524389760513125.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259508

/-! ## A259508.P4171524389760513125

`2*a(n-1)+3*a(n-2)-2*a(n-3)` with `a(0)=11, a(1)=31, a(2)=87`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259508

/-- `2*a(n-1)+3*a(n-2)-2*a(n-3)` -/
def P4171524389760513125.Spec : Prop :=
  ∀ n, P4171524389760513125.a n = A259508 (n + 1)

theorem P4171524389760513125.correct : P4171524389760513125.Spec := by
  intro n
  simp only [A259508, Nat.add_sub_cancel]

end A259508

/-! ## A259508.P2510534622342262648

`A251319(1+n)+A101197(n)`
-/

namespace A259508.P2510534622342262648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251319 (1 + n) + A101197 n

end

end A259508.P2510534622342262648

namespace A259508

/-- `A251319(1+n)+A101197(n)` -/
def P2510534622342262648.Spec : Prop :=
  ∀ n, P2510534622342262648.a n = A259508 (n + 1)

end A259508

/-! ## A259508.P9168807815709356058

`A054854(n+3)-Δ[A054854(n)]`
-/

namespace A259508.P9168807815709356058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054854 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054854 (n + 3) - (f1 (n + 1) - f1 n)

end

end A259508.P9168807815709356058

namespace A259508

/-- `A054854(n+3)-Δ[A054854(n)]` -/
def P9168807815709356058.Spec : Prop :=
  ∀ n, P9168807815709356058.a n = A259508 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9168807815709356058.correct : P9168807815709356058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259508] [A259508.P9168807815709356058.f1, A259508.P9168807815709356058.a, A259508.P4171524389760513125.a] [A054854, A054854.P3746837891486373270.a]

end A259508

/-! ## A259508.P3290016688792672017

`A230893(n+4)+Δ[A228501(n+1)]`
-/

namespace A259508.P3290016688792672017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228501 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230893 (n + 4) + (f1 (n + 1) - f1 n)

end

end A259508.P3290016688792672017

namespace A259508

/-- `A230893(n+4)+Δ[A228501(n+1)]` -/
def P3290016688792672017.Spec : Prop :=
  ∀ n, P3290016688792672017.a n = A259508 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3290016688792672017.correct : P3290016688792672017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259508] [A259508.P3290016688792672017.f1, A259508.P3290016688792672017.a, A259508.P4171524389760513125.a] [A228501, A228501.P7214165198873070640.a, A230893, A230893.P10344782664287852436.a]

end A259508

/-! ## A259508.P13281471756749738733

`A054854(n+3)+A054854(n)-A054854(n+1)`
-/

namespace A259508.P13281471756749738733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054854 (n + 3) + (A054854 n - A054854 (n + 1))

end

end A259508.P13281471756749738733

namespace A259508

/-- `A054854(n+3)+A054854(n)-A054854(n+1)` -/
def P13281471756749738733.Spec : Prop :=
  ∀ n, P13281471756749738733.a n = A259508 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13281471756749738733.correct : P13281471756749738733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259508] [A259508.P13281471756749738733.a, A259508.P4171524389760513125.a] [A054854, A054854.P3746837891486373270.a]

end A259508

/-!
# A259509: Number of (n+1) X (2+1) 0..1 arrays with each 2 X 2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259509, the canonical program `A259509.P16728600547791870277` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259509 has offset 1).

The definition of A259509 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 160 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259509.P16728600547791870277

`ogf((31+67x-66x^2-142x^3)/(1-2x-11x^2+4x^3+18x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259509

/-- `ogf((31+67x-66x^2-142x^3)/(1-2x-11x^2+4x^3+18x^4))` -/
def P16728600547791870277.Spec : Prop :=
  ∀ n, P16728600547791870277.a n = A259509 (n + 1)

theorem P16728600547791870277.correct : P16728600547791870277.Spec := by
  intro n
  simp only [A259509, Nat.add_sub_cancel]

end A259509

/-! ## A259509.P1629673342549972979

`A259515(∑[n+1]+2)`
-/

namespace A259509.P1629673342549972979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A259509.P1629673342549972979

namespace A259509

/-- `A259515(∑[n+1]+2)` -/
def P1629673342549972979.Spec : Prop :=
  ∀ n, P1629673342549972979.a n = A259509 (n + 1)

end A259509

/-!
# A259510: Number of (n+1)X(3+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259510, there is no canonical definition to state claims against.
-/

/-! ## A259510.P11067725490364294540

`A259515(∑[n+2]+4)`
-/

namespace A259510.P11067725490364294540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A259510.P11067725490364294540

/-!
# A259511: Number of (n+1)X(4+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259511, there is no canonical definition to state claims against.
-/

/-! ## A259511.P11950945201813856210

`A259515(A374004(n+1))`
-/

namespace A259511.P11950945201813856210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (A374004 (n + 1)).toNat

end

end A259511.P11950945201813856210

/-! ## A259511.P11312535319509565183

`A259515(A141214(n+1))`
-/

namespace A259511.P11312535319509565183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (A141214 (n + 1)).toNat

end

end A259511.P11312535319509565183

/-!
# A259512: Number of (n+1)X(5+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259512, there is no canonical definition to state claims against.
-/

/-! ## A259512.P10388048775136154672

`A259515(A374005(n+1))`
-/

namespace A259512.P10388048775136154672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (A374005 (n + 1)).toNat

end

end A259512.P10388048775136154672

/-! ## A259512.P13328261292851614334

`A259515(Δ[A264443(n)])`
-/

namespace A259512.P13328261292851614334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (f1 (n + 1) - f1 n).toNat

end

end A259512.P13328261292851614334

/-!
# A259513: Number of (n+1)X(6+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259513, there is no canonical definition to state claims against.
-/

/-! ## A259513.P8090163950896442568

`A259515(A374007(n+1))`
-/

namespace A259513.P8090163950896442568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (A374007 (n + 1)).toNat

end

end A259513.P8090163950896442568

/-!
# A259514: Number of (n+1) X (7+1) 0..1 arrays with each 2 X 2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259514, there is no canonical definition to state claims against.
-/

/-! ## A259514.P9454980209543800113

`A259515(A374008(n+1))`
-/

namespace A259514.P9454980209543800113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259515 (A374008 (n + 1)).toNat

end

end A259514.P9454980209543800113

/-!
# A259515: T(n,k)=Number of (n+1)X(k+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0101 0111.

The programs for A259515, there is no canonical definition to state claims against.
-/

/-! ## A259515.P3952034976689871999

`A183845(n+1)-A056594((n+1)^(n+1)*cosh(log(n+1)))`
-/

namespace A259515.P3952034976689871999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183845 (n + 1) - A056594 (SequenceMachineLib.roundAway (((n + 1) ^ (n + 1) : ℝ) * Real.cosh (Real.log (n + 1 : ℝ)))).toNat

end

end A259515.P3952034976689871999

/-!
# A259516: Number of (n+1)X(n+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259516, there is no canonical definition to state claims against.
-/

/-! ## A259516.P14737161586972646144

`2*A184188(n+1)`
-/

namespace A259516.P14737161586972646144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184188 (n + 1)

end

end A259516.P14737161586972646144

/-! ## A259516.P8140561866330675983

`A259524(∑[4*n]+1)`
-/

namespace A259516.P8140561866330675983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259524 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A259516.P8140561866330675983

/-! ## A259516.P5295980938014825384

`2*(A209545(n+1)-1)`
-/

namespace A259516.P5295980938014825384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209545 (n + 1) - 1)

end

end A259516.P5295980938014825384

/-! ## A259516.P11314967141905031521

`2*A184197(∑[4*n]+1)`
-/

namespace A259516.P11314967141905031521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184197 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A259516.P11314967141905031521

/-! ## A259516.P8707426561892854570

`2*(A209553(∑[4*n]+1)-1)`
-/

namespace A259516.P8707426561892854570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209553 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - 1)

end

end A259516.P8707426561892854570

/-!
# A259517: Number of (n+1) X (1+1) 0..1 arrays with each 2 X 2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259517, the canonical program `A259517.P6750808120551980904` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259517 has offset 1).

The definition of A259517 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 198 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259517.P7024890916706416867

`ogf((12-10x-8x^2)/(1-4x+2x^2+2x^3))`
-/

namespace A259517.P7024890916706416867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -10, -8] [1, -4, 2, 2] n

end

end A259517.P7024890916706416867

namespace A259517

/-- `ogf((12-10x-8x^2)/(1-4x+2x^2+2x^3))` -/
def P7024890916706416867.Spec : Prop :=
  ∀ n, P7024890916706416867.a n = A259517 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7024890916706416867.correct : P7024890916706416867.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259517, Nat.add_sub_cancel, A259517.P7024890916706416867.a, A259517.P6750808120551980904.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259517

/-! ## A259517.P6750808120551980904

`4*a(n-1)-2*a(n-2)-2*a(n-3)` with `a(0)=12, a(1)=38, a(2)=120`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259517

/-- `4*a(n-1)-2*a(n-2)-2*a(n-3)` -/
def P6750808120551980904.Spec : Prop :=
  ∀ n, P6750808120551980904.a n = A259517 (n + 1)

theorem P6750808120551980904.correct : P6750808120551980904.Spec := by
  intro n
  simp only [A259517, Nat.add_sub_cancel]

end A259517

/-! ## A259517.P11080207948273204622

`2*A184189(1+n)`
-/

namespace A259517.P11080207948273204622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184189 (1 + n)

end

end A259517.P11080207948273204622

namespace A259517

/-- `2*A184189(1+n)` -/
def P11080207948273204622.Spec : Prop :=
  ∀ n, P11080207948273204622.a n = A259517 (n + 1)

end A259517

/-! ## A259517.P14878726936846704222

`2*(A209546(1+n)-1)`
-/

namespace A259517.P14878726936846704222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209546 (1 + n) - 1)

end

end A259517.P14878726936846704222

namespace A259517

/-- `2*(A209546(1+n)-1)` -/
def P14878726936846704222.Spec : Prop :=
  ∀ n, P14878726936846704222.a n = A259517 (n + 1)

end A259517

/-! ## A259517.P8034991679960756435

`A184189(n+1)+A184189(n+1)`
-/

namespace A259517.P8034991679960756435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184189 (n + 1) + A184189 (n + 1)

end

end A259517.P8034991679960756435

namespace A259517

/-- `A184189(n+1)+A184189(n+1)` -/
def P8034991679960756435.Spec : Prop :=
  ∀ n, P8034991679960756435.a n = A259517 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8034991679960756435.correct : P8034991679960756435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259517] [A259517.P8034991679960756435.a, A259517.P6750808120551980904.a] [A184189, A184189.P8778254792380230007.a]

end A259517

/-! ## A259517.P15284193819822746251

`Δ[Δ[A302146(n+3)]]`
-/

namespace A259517.P15284193819822746251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302146 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259517.P15284193819822746251

namespace A259517

/-- `Δ[Δ[A302146(n+3)]]` -/
def P15284193819822746251.Spec : Prop :=
  ∀ n, P15284193819822746251.a n = A259517 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15284193819822746251.correct : P15284193819822746251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259517] [A259517.P15284193819822746251.f2, A259517.P15284193819822746251.f1, A259517.P15284193819822746251.a, A259517.P6750808120551980904.a] [A302146, A302146.P15923196074063982875.a]

end A259517

/-!
# A259518: Number of (n+1) X (2+1) 0..1 arrays with each 2 X 2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259518, the canonical program `A259518.P9627765089413131158` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259518 has offset 1).

The definition of A259518 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 134 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259518.P9627765089413131158

`ogf((38-58x-68x^2+82x^3+16x^4)/(1-7x+7x^2+10x^3-10x^4-2x^5))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259518

/-- `ogf((38-58x-68x^2+82x^3+16x^4)/(1-7x+7x^2+10x^3-10x^4-2x^5))` -/
def P9627765089413131158.Spec : Prop :=
  ∀ n, P9627765089413131158.a n = A259518 (n + 1)

theorem P9627765089413131158.correct : P9627765089413131158.Spec := by
  intro n
  simp only [A259518, Nat.add_sub_cancel]

end A259518

/-! ## A259518.P9104219106196671833

`2*A184190(1+n)`
-/

namespace A259518.P9104219106196671833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184190 (1 + n)

end

end A259518.P9104219106196671833

namespace A259518

/-- `2*A184190(1+n)` -/
def P9104219106196671833.Spec : Prop :=
  ∀ n, P9104219106196671833.a n = A259518 (n + 1)

end A259518

/-! ## A259518.P13857574402633708260

`2*(A209547(1+n)-1)`
-/

namespace A259518.P13857574402633708260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209547 (1 + n) - 1)

end

end A259518.P13857574402633708260

namespace A259518

/-- `2*(A209547(1+n)-1)` -/
def P13857574402633708260.Spec : Prop :=
  ∀ n, P13857574402633708260.a n = A259518 (n + 1)

end A259518

/-! ## A259518.P15476097940673805460

`record[2*A184190(A109785(n))]`
-/

namespace A259518.P15476097940673805460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184190 (A109785 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259518.P15476097940673805460

namespace A259518

/-- `record[2*A184190(A109785(n))]` -/
def P15476097940673805460.Spec : Prop :=
  ∀ n, P15476097940673805460.a n = A259518 (n + 1)

end A259518

/-! ## A259518.P9815257715499076312

`A184190(n+1)+A184190(n+1)`
-/

namespace A259518.P9815257715499076312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184190 (n + 1) + A184190 (n + 1)

end

end A259518.P9815257715499076312

namespace A259518

/-- `A184190(n+1)+A184190(n+1)` -/
def P9815257715499076312.Spec : Prop :=
  ∀ n, P9815257715499076312.a n = A259518 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9815257715499076312.correct : P9815257715499076312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259518, Nat.add_sub_cancel, A259518.P9815257715499076312.a, A259518.P9627765089413131158.a, A184190, A184190.P16463499327408553347.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [38, -58, -68, 82, 16] [1, -7, 7, 10, -10, -2] [1] [1, -7, 7, 10, -10, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [19, -29, -34, 41, 8] [1, -7, 7, 10, -10, -2] [1] [1, -7, 7, 10, -10, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A259518

/-!
# A259519: Number of (n+1)X(3+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259519, there is no canonical definition to state claims against.
-/

/-! ## A259519.P9562080361607344062

`2*A184191(1+n)`
-/

namespace A259519.P9562080361607344062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184191 (1 + n)

end

end A259519.P9562080361607344062

/-! ## A259519.P3757831978144923635

`2*(A209548(1+n)-1)`
-/

namespace A259519.P3757831978144923635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209548 (1 + n) - 1)

end

end A259519.P3757831978144923635

/-! ## A259519.P6709653279837172212

`A184191(n+1)+A184191(n+1)`
-/

namespace A259519.P6709653279837172212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184191 (n + 1) + A184191 (n + 1)

end

end A259519.P6709653279837172212

/-! ## A259519.P5063739152160458114

`A259524(A167614(n+1))`
-/

namespace A259519.P5063739152160458114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259524 (A167614 (n + 1)).toNat

end

end A259519.P5063739152160458114

/-!
# A259520: Number of (n+1)X(4+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259520, there is no canonical definition to state claims against.
-/

/-! ## A259520.P6573400282864497830

`2*A184192(1+n)`
-/

namespace A259520.P6573400282864497830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184192 (1 + n)

end

end A259520.P6573400282864497830

/-! ## A259520.P9105395682204933188

`2*(A209549(1+n)-1)`
-/

namespace A259520.P9105395682204933188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209549 (1 + n) - 1)

end

end A259520.P9105395682204933188

/-! ## A259520.P11583533329470443707

`A184192(n+1)+A184192(n+1)`
-/

namespace A259520.P11583533329470443707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184192 (n + 1) + A184192 (n + 1)

end

end A259520.P11583533329470443707

/-! ## A259520.P12068943245798707753

`A184197(A055999(n)+10)/(1-1/2)`
-/

namespace A259520.P12068943245798707753
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A184197 (A055999 n + 10).toNat : ℚ) / (1 - (1 : ℚ) / 2)

end

end A259520.P12068943245798707753

/-! ## A259520.P4940681274039501126

`A259524(A374004(n+1))`
-/

namespace A259520.P4940681274039501126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259524 (A374004 (n + 1)).toNat

end

end A259520.P4940681274039501126

/-!
# A259521: Number of (n+1)X(5+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259521, there is no canonical definition to state claims against.
-/

/-! ## A259521.P118010458632114386

`2*A184193(1+n)`
-/

namespace A259521.P118010458632114386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184193 (1 + n)

end

end A259521.P118010458632114386

/-! ## A259521.P1994849047647910167

`2*(A209550(1+n)-1)`
-/

namespace A259521.P1994849047647910167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209550 (1 + n) - 1)

end

end A259521.P1994849047647910167

/-! ## A259521.P16353097957403624442

`A184193(n+1)+A184193(n+1)`
-/

namespace A259521.P16353097957403624442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184193 (n + 1) + A184193 (n + 1)

end

end A259521.P16353097957403624442

/-! ## A259521.P3509084615623814650

`A259524(A374005(n+1))`
-/

namespace A259521.P3509084615623814650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259524 (A374005 (n + 1)).toNat

end

end A259521.P3509084615623814650

/-!
# A259522: Number of (n+1) X (6+1) 0..1 arrays with each 2 X 2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259522, there is no canonical definition to state claims against.
-/

/-! ## A259522.P6567188552707332177

`2*A184194(1+n)`
-/

namespace A259522.P6567188552707332177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184194 (1 + n)

end

end A259522.P6567188552707332177

/-! ## A259522.P17193646127669198403

`2*(A209551(1+n)-1)`
-/

namespace A259522.P17193646127669198403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209551 (1 + n) - 1)

end

end A259522.P17193646127669198403

/-! ## A259522.P13525299939658412543

`A184194(n+1)+A184194(n+1)`
-/

namespace A259522.P13525299939658412543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184194 (n + 1) + A184194 (n + 1)

end

end A259522.P13525299939658412543

/-! ## A259522.P7034040223518636130

`A259524(A374007(n+1))`
-/

namespace A259522.P7034040223518636130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259524 (A374007 (n + 1)).toNat

end

end A259522.P7034040223518636130

/-!
# A259523: Number of (n+1) X (7+1) 0..1 arrays with each 2 X 2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259523, there is no canonical definition to state claims against.
-/

/-! ## A259523.P9256853839155382527

`2*A184195(1+n)`
-/

namespace A259523.P9256853839155382527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184195 (1 + n)

end

end A259523.P9256853839155382527

/-! ## A259523.P8398259163334118975

`2*(A209552(1+n)-1)`
-/

namespace A259523.P8398259163334118975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209552 (1 + n) - 1)

end

end A259523.P8398259163334118975

/-! ## A259523.P9325492863836624073

`record[2*A184195(A128227(n))]`
-/

namespace A259523.P9325492863836624073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184195 (A128227 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259523.P9325492863836624073

/-! ## A259523.P2586518586835543512

`2*record[A209552(A324346(n))-1]`
-/

namespace A259523.P2586518586835543512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209552 (A324346 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259523.P2586518586835543512

/-! ## A259523.P6956169625053359252

`A184195(n+1)+A209552(n+1)-1`
-/

namespace A259523.P6956169625053359252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184195 (n + 1) + (A209552 (n + 1) - 1)

end

end A259523.P6956169625053359252

/-! ## A259523.P2331975207269076670

`A184195(A000027(n+1))+A184195(n+1)`
-/

namespace A259523.P2331975207269076670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184195 (A000027 (n + 1)).toNat + A184195 (n + 1)

end

end A259523.P2331975207269076670

/-!
# A259524: T(n,k)=Number of (n+1)X(k+1) 0..1 arrays with each 2X2 subblock having clockwise pattern 0000 0001 0011 0101 or 1111.

The programs for A259524, there is no canonical definition to state claims against.
-/

/-! ## A259524.P10096846897969472639

`2*A184197(1+n)`
-/

namespace A259524.P10096846897969472639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184197 (1 + n)

end

end A259524.P10096846897969472639

/-! ## A259524.P5842248581452908389

`2*(A209553(1+n)-1)`
-/

namespace A259524.P5842248581452908389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209553 (1 + n) - 1)

end

end A259524.P5842248581452908389

/-! ## A259524.P7484295551028040222

`A184197(n+1)+A184197(1+n)`
-/

namespace A259524.P7484295551028040222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184197 (n + 1) + A184197 (1 + n)

end

end A259524.P7484295551028040222

/-! ## A259524.P8966727961318313909

`A004277(A184197(n+1))`
-/

namespace A259524.P8966727961318313909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A184197 (n + 1)).toNat

end

end A259524.P8966727961318313909

/-!
# A259525: First differences of A007318, when Pascal's triangle is seen as flattened list.

The programs for A259525, the canonical program `A259525.P15603515225238104540` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259525 has offset 0).

The definition of A259525 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259525.P930129306225097133

`Δ[T(n-1,k)+T(n-1,k-1)]` with `a(0)=1`
-/

namespace A259525.P930129306225097133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A259525.P930129306225097133

namespace A259525

/-- `Δ[T(n-1,k)+T(n-1,k-1)]` -/
def P930129306225097133.Spec : Prop :=
  ∀ n, P930129306225097133.a n = A259525 n

end A259525

/-! ## A259525.P17785430125309888458

`Δ[C(row(n), col(n))]`
-/

namespace A259525.P17785430125309888458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A259525.P17785430125309888458

namespace A259525

/-- `Δ[C(row(n), col(n))]` -/
def P17785430125309888458.Spec : Prop :=
  ∀ n, P17785430125309888458.a n = A259525 n

end A259525

/-! ## A259525.P3096614954257961264

`Δ[T(n-1,k)-floor(-T(n-1,k-1))]` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A259525.P3096614954257961264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n - (-SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P3096614954257961264

namespace A259525

/-- `Δ[T(n-1,k)-floor(-T(n-1,k-1))]` -/
def P3096614954257961264.Spec : Prop :=
  ∀ n, P3096614954257961264.a n = A259525 n

end A259525

/-! ## A259525.P4620206678741214911

`-Δ[T(n-1,k-1)-abs(T(n-1,k))]` with `a(0)=-1`
-/

namespace A259525.P4620206678741214911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n - |SequenceMachineLib.triUp f1 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A259525.P4620206678741214911

namespace A259525

/-- `-Δ[T(n-1,k-1)-abs(T(n-1,k))]` -/
def P4620206678741214911.Spec : Prop :=
  ∀ n, P4620206678741214911.a n = A259525 n

end A259525

/-! ## A259525.P2265580152854762759

`Δ[abs(Δ[T(n-1,k)-T(n-1,k-1)])]` with `a(0)=1, a(1)=0`
-/

namespace A259525.P2265580152854762759
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  SequenceMachineLib.triUp f2 n - SequenceMachineLib.triUpLeft f2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P2265580152854762759

namespace A259525

/-- `Δ[abs(Δ[T(n-1,k)-T(n-1,k-1)])]` -/
def P2265580152854762759.Spec : Prop :=
  ∀ n, P2265580152854762759.a n = A259525 n

end A259525

/-! ## A259525.P15236546237758495480

`Δ[T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)]` with `a(0)=1, a(1)=1`
-/

namespace A259525.P15236546237758495480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp2 f1 n + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A259525.P15236546237758495480

namespace A259525

/-- `Δ[T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)]` -/
def P15236546237758495480.Spec : Prop :=
  ∀ n, P15236546237758495480.a n = A259525 n

end A259525

/-! ## A259525.P7668823471028044530

`Δ[2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))]` with `a(0)=1`
-/

namespace A259525.P7668823471028044530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * SequenceMachineLib.triUpLeft f1 n - (SequenceMachineLib.triUpLeft f1 n - SequenceMachineLib.triUp f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P7668823471028044530

namespace A259525

/-- `Δ[2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))]` -/
def P7668823471028044530.Spec : Prop :=
  ∀ n, P7668823471028044530.a n = A259525 n

end A259525

/-! ## A259525.P17248412565198681252

`Δ[T(row(n)-2, col(n)-2)+T(n-2,k)+2*T(n-2,k-1)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A259525.P17248412565198681252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1] fun n f1 =>
  SequenceMachineLib.triAt f1 ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) + SequenceMachineLib.triUp2 f1 n + 2 * SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A259525.P17248412565198681252

namespace A259525

/-- `Δ[T(row(n)-2, col(n)-2)+T(n-2,k)+2*T(n-2,k-1)]` -/
def P17248412565198681252.Spec : Prop :=
  ∀ n, P17248412565198681252.a n = A259525 n

end A259525

/-! ## A259525.P3465819704232139558

`Δ[A007318(n)]`
-/

namespace A259525.P3465819704232139558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P3465819704232139558

namespace A259525

/-- `Δ[A007318(n)]` -/
def P3465819704232139558.Spec : Prop :=
  ∀ n, P3465819704232139558.a n = A259525 n

end A259525

/-! ## A259525.P10196420060358074885

`Δ[Δ[A102363(n)]]`
-/

namespace A259525.P10196420060358074885
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P10196420060358074885

namespace A259525

/-- `Δ[Δ[A102363(n)]]` -/
def P10196420060358074885.Spec : Prop :=
  ∀ n, P10196420060358074885.a n = A259525 n

end A259525

/-! ## A259525.P14788848341328933551

`Δ[A028326(n)/2]`
-/

namespace A259525.P14788848341328933551
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P14788848341328933551

namespace A259525

/-- `Δ[A028326(n)/2]` -/
def P14788848341328933551.Spec : Prop :=
  ∀ n, P14788848341328933551.a n = (A259525 n : ℚ)

end A259525

/-! ## A259525.P10558370524964190181

`Δ[A109128(n)/2]`
-/

namespace A259525.P10558370524964190181
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109128 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P10558370524964190181

namespace A259525

/-- `Δ[A109128(n)/2]` -/
def P10558370524964190181.Spec : Prop :=
  ∀ n, P10558370524964190181.a n = (A259525 n : ℚ)

end A259525

/-! ## A259525.P7953704496517093831

`Δ[ceil(A124927(n)/2)]`
-/

namespace A259525.P7953704496517093831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A124927 n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P7953704496517093831

namespace A259525

/-- `Δ[ceil(A124927(n)/2)]` -/
def P7953704496517093831.Spec : Prop :=
  ∀ n, P7953704496517093831.a n = A259525 n

end A259525

/-! ## A259525.P8231963149144135170

`A023531(n)-A156644(n)`
-/

namespace A259525.P8231963149144135170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n - A156644 n

end

end A259525.P8231963149144135170

namespace A259525

/-- `A023531(n)-A156644(n)` -/
def P8231963149144135170.Spec : Prop :=
  ∀ n, P8231963149144135170.a n = A259525 n

end A259525

/-! ## A259525.P4002583277329524123

`A135278(n)-A129994(n)`
-/

namespace A259525.P4002583277329524123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135278 n - A129994 n

end

end A259525.P4002583277329524123

namespace A259525

/-- `A135278(n)-A129994(n)` -/
def P4002583277329524123.Spec : Prop :=
  ∀ n, P4002583277329524123.a n = A259525 n

end A259525

/-! ## A259525.P13893530224903976098

`A153861(n)-A132046(n)`
-/

namespace A259525.P13893530224903976098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153861 n - A132046 n

end

end A259525.P13893530224903976098

namespace A259525

/-- `A153861(n)-A132046(n)` -/
def P13893530224903976098.Spec : Prop :=
  ∀ n, P13893530224903976098.a n = A259525 n

end A259525

/-! ## A259525.P9346762390122854821

`Δ[A285118(n)+A285116(n)]`
-/

namespace A259525.P9346762390122854821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285118 n + A285116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259525.P9346762390122854821

namespace A259525

/-- `Δ[A285118(n)+A285116(n)]` -/
def P9346762390122854821.Spec : Prop :=
  ∀ n, P9346762390122854821.a n = A259525 n

end A259525

/-! ## A259525.P15603515225238104540

`Δ[A074909(n-A003056(n))]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A259525

/-- `Δ[A074909(n-A003056(n))]` -/
def P15603515225238104540.Spec : Prop :=
  ∀ n, P15603515225238104540.a n = A259525 n

theorem P15603515225238104540.correct : P15603515225238104540.Spec := by
  intro n
  simp only [A259525]

end A259525

/-! ## A259525.P15368925455002727885

`A007318(n+1)-A007318(n)`
-/

namespace A259525.P15368925455002727885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) - A007318 n

end

end A259525.P15368925455002727885

namespace A259525

/-- `A007318(n+1)-A007318(n)` -/
def P15368925455002727885.Spec : Prop :=
  ∀ n, P15368925455002727885.a n = A259525 n

end A259525

/-! ## A259525.P7440105015264084857

`A095660(n+1)-A093560(n)`
-/

namespace A259525.P7440105015264084857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095660 (n + 1) - A093560 n

end

end A259525.P7440105015264084857

namespace A259525

/-- `A095660(n+1)-A093560(n)` -/
def P7440105015264084857.Spec : Prop :=
  ∀ n, P7440105015264084857.a n = A259525 n

end A259525

/-!
# A259527: a(n) gives the number of sequences n = b_1 < b_2 < ... < b_t = A006255(n) such that b_1*b_2*...*b_t is a perfect square.

The programs for A259527, there is no canonical definition to state claims against.
-/

/-! ## A259527.P6479270801151559593

`2^A260510(1+n)`
-/

namespace A259527.P6479270801151559593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A260510 (1 + n) : ℤ)

end

end A259527.P6479270801151559593

/-! ## A259527.P11579202207996266894

`A000079(A260510(n+1))`
-/

namespace A259527.P11579202207996266894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A260510 (n + 1)).toNat

end

end A259527.P11579202207996266894

/-! ## A259527.P12124707809381683416

`A011782(A260510(1+n)+1)`
-/

namespace A259527.P12124707809381683416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A260510 (1 + n) + 1).toNat

end

end A259527.P12124707809381683416

/-! ## A259527.P17683866419003665063

`A131577(A260510(n+1)+1)`
-/

namespace A259527.P17683866419003665063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A260510 (n + 1) + 1).toNat

end

end A259527.P17683866419003665063

/-! ## A259527.P2079592874184345005

`A059268(A260510(n+1)+∑[n])`
-/

namespace A259527.P2079592874184345005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (A260510 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A259527.P2079592874184345005

/-! ## A259527.P3253096805689471889

`A059268(2*A260510(n+1)²)`
-/

namespace A259527.P3253096805689471889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (2 * A260510 (n + 1) ^ 2).toNat

end

end A259527.P3253096805689471889

/-!
# A259528: n-th number with exactly n n's in base 10.

The programs for A259528, there is no canonical definition to state claims against.
-/

/-! ## A259528.P10160250384408775167

`(9*n+n+1)*record[A127805(n)]+n`
-/

namespace A259528.P10160250384408775167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127805 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 * n + (n + 1) : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ)

end

end A259528.P10160250384408775167

/-! ## A259528.P13774204482367771970

`A105279(n)+n*record[Δ[A120449(n+1)]]+n+1`
-/

namespace A259528.P13774204482367771970
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120449 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105279 n + ((n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n + 1 : ℤ))

end

end A259528.P13774204482367771970

/-! ## A259528.P6034473555737686606

`A267327(A032559(n+1))+A105279(n)`
-/

namespace A259528.P6034473555737686606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267327 (A032559 (n + 1)).toNat + A105279 n

end

end A259528.P6034473555737686606

/-! ## A259528.P12159931773091359744

`A267327(A082217(n+1))+A105279(n)`
-/

namespace A259528.P12159931773091359744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267327 (A082217 (n + 1)).toNat + A105279 n

end

end A259528.P12159931773091359744

/-!
# A259529: Expansion of psi(-x^3)^2 / psi(-x) in powers of x where psi() is a Ramanujan theta function.

The programs for A259529, there is no canonical definition to state claims against.
-/

/-! ## A259529.P12769812188528670390

`A259538(3*n+2)`
-/

namespace A259529.P12769812188528670390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259538 (3 * n + 2)

end

end A259529.P12769812188528670390

/-!
# A259530: Numbers k such that 136^k - 135^k is prime.

The programs for A259530, there is no canonical definition to state claims against.
-/

/-! ## A259530.P11308947762934379269

`A257112(A300993(n+1))+A110440(2*(n+1))`
-/

namespace A259530.P11308947762934379269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257112 (A300993 (n + 1)).toNat + A110440 (2 * (n + 1))

end

end A259530.P11308947762934379269

/-!
# A259533: Number of restricted barred preferential arrangements of an n-set having 3 bars in which 3 fixed sections are restricted sections and 1 section is a free section.

The programs for A259533, there is no canonical definition to state claims against.
-/

/-! ## A259533.P505588438064747922

`A299404(n)-A000051(n)`
-/

namespace A259533.P505588438064747922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299404 n - A000051 n

end

end A259533.P505588438064747922

/-! ## A259533.P14062681721926700714

`A299404(n)-A271709(∑[n])`
-/

namespace A259533.P14062681721926700714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299404 n - A271709 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A259533.P14062681721926700714

/-! ## A259533.P4227554300238396847

`A299404(n)-record[A271709(n)]`
-/

namespace A259533.P4227554300238396847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299404 n - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259533.P4227554300238396847

/-! ## A259533.P6607939870361711831

`2*A007047(n)-A000079(n)`
-/

namespace A259533.P6607939870361711831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007047 n - A000079 n

end

end A259533.P6607939870361711831

/-! ## A259533.P17801888820715139448

`1+2*A007047(n)-A000051(n)`
-/

namespace A259533.P17801888820715139448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A007047 n - A000051 n

end

end A259533.P17801888820715139448

/-! ## A259533.P11469274528234454252

`A299404(n)-A099627(A000124(n))`
-/

namespace A259533.P11469274528234454252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299404 n - A099627 (A000124 n).toNat

end

end A259533.P11469274528234454252

/-!
# A259534: a(n) = -1 + 2 * product_{i=0..n} A093179(i), where A093179(i) is the smallest prime factor of 2^(2^i) + 1.

The programs for A259534, there is no canonical definition to state claims against.
-/

/-! ## A259534.P1405655530804054105

`∑[A225116(2^n)]`
-/

namespace A259534.P1405655530804054105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225116 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259534.P1405655530804054105

/-!
# A259535: Numbers k such that 159^k - 158^k is prime.

The programs for A259535, there is no canonical definition to state claims against.
-/

/-! ## A259535.P2983082681427009271

`A151800(A038208(n)*A129663(n))`
-/

namespace A259535.P2983082681427009271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A038208 n * A129663 n).toNat

end

end A259535.P2983082681427009271

/-!
# A259539: Numbers m with m-1, m+1 and prime(m)+2 all prime.

The programs for A259539, the canonical program `A259539.P2662622544666601067` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259539 has offset 1).

The definition of A259539 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 453 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259539.P11497329798540911814

`∩[A014574(n+1), A029707(n+1)]`
-/

namespace A259539.P11497329798540911814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029707 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259539.P11497329798540911814

namespace A259539

/-- `∩[A014574(n+1), A029707(n+1)]` -/
def P11497329798540911814.Spec : Prop :=
  ∀ n, (P11497329798540911814.a n : ℤ) = A259539 (n + 1)

end A259539

/-! ## A259539.P7709389137229315262

`∩[A029707(n+1), A217259(n+1)]`
-/

namespace A259539.P7709389137229315262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029707 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259539.P7709389137229315262

namespace A259539

/-- `∩[A029707(n+1), A217259(n+1)]` -/
def P7709389137229315262.Spec : Prop :=
  ∀ n, (P7709389137229315262.a n : ℤ) = A259539 (n + 1)

end A259539

/-! ## A259539.P14297914786726642544

`∩[A029707(n+1), A144834(n+1)+2]`
-/

namespace A259539.P14297914786726642544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029707 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144834 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259539.P14297914786726642544

namespace A259539

/-- `∩[A029707(n+1), A144834(n+1)+2]` -/
def P14297914786726642544.Spec : Prop :=
  ∀ n, (P14297914786726642544.a n : ℤ) = A259539 (n + 1)

end A259539

/-! ## A259539.P18256589589225055906

`∩[2*A040040(n+1), A029707(n+1)]`
-/

namespace A259539.P18256589589225055906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A040040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029707 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259539.P18256589589225055906

namespace A259539

/-- `∩[2*A040040(n+1), A029707(n+1)]` -/
def P18256589589225055906.Spec : Prop :=
  ∀ n, (P18256589589225055906.a n : ℤ) = A259539 (n + 1)

end A259539

/-! ## A259539.P2662622544666601067

`∩[A029707(n+1), A053319(n)+a(n-1)]` with `a(0)=4`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A259539

/-- `∩[A029707(n+1), A053319(n)+a(n-1)]` -/
def P2662622544666601067.Spec : Prop :=
  ∀ n, (P2662622544666601067.a n : ℤ) = A259539 (n + 1)

theorem P2662622544666601067.correct : P2662622544666601067.Spec := by
  intro n
  simp only [A259539, Nat.add_sub_cancel]

end A259539

/-! ## A259539.P15313816070137881309

`∩[A334142(2*(n+1)), A014574(n+2)]`
-/

namespace A259539.P15313816070137881309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259539.P15313816070137881309

namespace A259539

/-- `∩[A334142(2*(n+1)), A014574(n+2)]` -/
def P15313816070137881309.Spec : Prop :=
  ∀ n, (P15313816070137881309.a n : ℤ) = A259539 (n + 1)

end A259539

/-! ## A259539.P54436291050238006

`∩[A001097(2*(n+1))+1, A334142(2*(n+1))]`
-/

namespace A259539.P54436291050238006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (2 * (n + 1)) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259539.P54436291050238006

namespace A259539

/-- `∩[A001097(2*(n+1))+1, A334142(2*(n+1))]` -/
def P54436291050238006.Spec : Prop :=
  ∀ n, (P54436291050238006.a n : ℤ) = A259539 (n + 1)

end A259539

/-! ## A259539.P1951834261812703944

`∩[A334142(2*n+1), A171821(2*(n+1))]-1`
-/

namespace A259539.P1951834261812703944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171821 (2 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A259539.P1951834261812703944

namespace A259539

/-- `∩[A334142(2*n+1), A171821(2*(n+1))]-1` -/
def P1951834261812703944.Spec : Prop :=
  ∀ n, P1951834261812703944.a n = A259539 (n + 1)

end A259539

/-! ## A259539.P15001391770543776117

`∩[A014574(n+1), A334142(A317440(n+1))]`
-/

namespace A259539.P15001391770543776117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (A317440 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259539.P15001391770543776117

namespace A259539

/-- `∩[A014574(n+1), A334142(A317440(n+1))]` -/
def P15001391770543776117.Spec : Prop :=
  ∀ n, (P15001391770543776117.a n : ℤ) = A259539 (n + 1)

end A259539

/-!
# A259541: Numbers n such that antisigma(n) is palindromic.

The programs for A259541, there is no canonical definition to state claims against.
-/

/-! ## A259541.P6802350521805861718

`∑[A182111(A086764(n)!)]`
-/

namespace A259541.P6802350521805861718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182111 (Nat.factorial (A086764 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259541.P6802350521805861718

/-! ## A259541.P6702683915681152563

`∑[A329037(record[A176488(n)])]`
-/

namespace A259541.P6702683915681152563
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176488 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329037 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259541.P6702683915681152563

/-! ## A259541.P7682352009660109624

`∑[A057501(A127707(∑[n+1]))]`
-/

namespace A259541.P7682352009660109624
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057501 (A127707 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259541.P7682352009660109624

/-! ## A259541.P7125301542511667642

`lt[A018804(A000041(n)), A265061(n)]`
-/

namespace A259541.P7125301542511667642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018804 (A000041 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265061 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A259541.P7125301542511667642

/-! ## A259541.P11771992877435264925

`∑[A147252(A347179(2*n+1))%A194982(2*n+5)]`
-/

namespace A259541.P11771992877435264925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A147252 (A347179 (2 * n + 1)).toNat) (A194982 (2 * n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259541.P11771992877435264925

/-!
# A259542: a(1) = 1, for n > 1 a(n) = smallest number not already in the sequence such that the arithmetic mean of two neighboring terms is a triangular number.

The programs for A259542, there is no canonical definition to state claims against.
-/

/-! ## A259542.P7362825206171824598

`A005843(A259604(n))-a(n-1)` with `a(0)=1`
-/

namespace A259542.P7362825206171824598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005843 (A259604 n).toNat - a (n - 1)

end

end A259542.P7362825206171824598

/-!
# A259544: Minimum greatest integer in a set of n positive integers whose nonempty subsets all have distinct arithmetic means.

The programs for A259544, there is no canonical definition to state claims against.
-/

/-! ## A259544.P15842028135937865464

`A220096(n+1)+A067687(n)`
-/

namespace A259544.P15842028135937865464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220096 (n + 1) + A067687 n

end

end A259544.P15842028135937865464

/-! ## A259544.P4892791273785004068

`A343234(A000217(n))+A220096(n+1)`
-/

namespace A259544.P4892791273785004068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343234 (A000217 n).toNat + A220096 (n + 1)

end

end A259544.P4892791273785004068

/-! ## A259544.P403469661416881411

`A138194(A026581(n+1))-A333489(A126796(n))`
-/

namespace A259544.P403469661416881411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138194 (A026581 (n + 1)).toNat - A333489 (A126796 n).toNat

end

end A259544.P403469661416881411

/-! ## A259544.P9347099176561375094

`A334965(Δ[A164388(n)])`
-/

namespace A259544.P9347099176561375094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164388 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334965 (f1 (n + 1) - f1 n).toNat

end

end A259544.P9347099176561375094

/-!
# A259545: Minimum number k such that, for every m >= k, there exists a set of n positive integers whose largest element is m and whose subsets all have distinct arithmetic means.

The programs for A259545, there is no canonical definition to state claims against.
-/

/-! ## A259545.P8927220026470186700

`ogf((1-2x^2-3x^3)/(1-2x-2x^2+2x^3+2x^4))`
-/

namespace A259545.P8927220026470186700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, -3] [1, -2, -2, 2, 2] n

end

end A259545.P8927220026470186700

/-! ## A259545.P9691319046747098928

`floor(sqrt(n)+sqrt(A124610(n)))`
-/

namespace A259545.P9691319046747098928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (n : ℝ) + Real.sqrt (A124610 n : ℝ)⌋

end

end A259545.P9691319046747098928

/-! ## A259545.P7763509304723577285

`ceil(root(A100300(2*n+3), 4))`
-/

namespace A259545.P7763509304723577285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A100300 (2 * n + 3) : ℝ) ^ (1 / (4 : ℝ))⌉

end

end A259545.P7763509304723577285

/-! ## A259545.P14696117414376825411

`round((A034691(n)+n-1)/sqrt(2))+1`
-/

namespace A259545.P14696117414376825411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A034691 n + ((n : ℤ) - 1) : ℝ) / Real.sqrt (2 : ℝ)) + 1

end

end A259545.P14696117414376825411

/-!
# A259546: a(n) = n^3*Fibonacci(n).

The programs for A259546, the canonical program `A259546.P10792724282004956357` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259546 has offset 0).

The definition of A259546 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*A000045(n)` (program `A259546.P10792724282004956357`, by `A259546.P10792724282004956357.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259546.P10792724282004956357

`n^3*A000045(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A259546

/-- `n^3*A000045(n)` -/
def P10792724282004956357.Spec : Prop :=
  ∀ n, P10792724282004956357.a n = A259546 n

theorem P10792724282004956357.correct : P10792724282004956357.Spec := by
  intro n
  simp only [A259546]

end A259546

/-! ## A259546.P16965525701904213373

`ogf((x+4x^2+24x^3+24x^5-4x^6+x^7)/(1-4x+2x^2+8x^3-5x^4-8x^5+2x^6+4x^7+x^8))`
-/

namespace A259546.P16965525701904213373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 24, 0, 24, -4, 1] [1, -4, 2, 8, -5, -8, 2, 4, 1] n

end

end A259546.P16965525701904213373

namespace A259546

/-- `ogf((x+4x^2+24x^3+24x^5-4x^6+x^7)/(1-4x+2x^2+8x^3-5x^4-8x^5+2x^6+4x^7+x^8))` -/
def P16965525701904213373.Spec : Prop :=
  ∀ n, P16965525701904213373.a n = A259546 n

end A259546

/-! ## A259546.P7294937690965014523

`n*A259451(n)`
-/

namespace A259546.P7294937690965014523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A259451 n

end

end A259546.P7294937690965014523

namespace A259546

/-- `n*A259451(n)` -/
def P7294937690965014523.Spec : Prop :=
  ∀ n, P7294937690965014523.a n = A259546 n

/-- Found by the tactic `unfold_references`. -/
theorem P7294937690965014523.correct : P7294937690965014523.Spec := by
  intro n
  simp only [A259546, Nat.add_sub_cancel, A259546.P7294937690965014523.a, A259546.P10792724282004956357.a, A000045, A000045.P11838749114346432762.a, A259451, A259451.P12788333351686099515.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259546

/-! ## A259546.P15803897258531698908

`n²*A045925(n)`
-/

namespace A259546.P15803897258531698908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A045925 n

end

end A259546.P15803897258531698908

namespace A259546

/-- `n²*A045925(n)` -/
def P15803897258531698908.Spec : Prop :=
  ∀ n, P15803897258531698908.a n = A259546 n

/-- Found by the tactic `unfold_references`. -/
theorem P15803897258531698908.correct : P15803897258531698908.Spec := by
  intro n
  simp only [A259546, Nat.add_sub_cancel, A259546.P15803897258531698908.a, A259546.P10792724282004956357.a, A000045, A000045.P11838749114346432762.a, A045925, A045925.P2609971174242523106.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259546

/-! ## A259546.P8262048744906566090

`abs(n^3*A236191(n))`
-/

namespace A259546.P8262048744906566090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 3 : ℤ) * A236191 n|

end

end A259546.P8262048744906566090

namespace A259546

/-- `abs(n^3*A236191(n))` -/
def P8262048744906566090.Spec : Prop :=
  ∀ n, P8262048744906566090.a n = A259546 n

end A259546

/-! ## A259546.P9306328482720633170

`n^3*A212804(n+1)`
-/

namespace A259546.P9306328482720633170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) * A212804 (n + 1)

end

end A259546.P9306328482720633170

namespace A259546

/-- `n^3*A212804(n+1)` -/
def P9306328482720633170.Spec : Prop :=
  ∀ n, P9306328482720633170.a n = A259546 n

end A259546

/-! ## A259546.P9774148829197821476

`n^3*A324969(n+1)`
-/

namespace A259546.P9774148829197821476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) * A324969 (n + 1)

end

end A259546.P9774148829197821476

namespace A259546

/-- `n^3*A324969(n+1)` -/
def P9774148829197821476.Spec : Prop :=
  ∀ n, P9774148829197821476.a n = A259546 n

end A259546

/-! ## A259546.P9913659658376179871

`(A001611(n)-1)*n^3`
-/

namespace A259546.P9913659658376179871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001611 n - 1) * (n ^ 3 : ℤ)

end

end A259546.P9913659658376179871

namespace A259546

/-- `(A001611(n)-1)*n^3` -/
def P9913659658376179871.Spec : Prop :=
  ∀ n, P9913659658376179871.a n = A259546 n

/-- Found by the tactic `unfold_references`. -/
theorem P9913659658376179871.correct : P9913659658376179871.Spec := by
  intro n
  simp only [A259546, Nat.add_sub_cancel, A259546.P9913659658376179871.a, A259546.P10792724282004956357.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259546

/-! ## A259546.P3190230005945830008

`n^3*Δ[A000071(n+1)]`
-/

namespace A259546.P3190230005945830008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) * (f1 (n + 1) - f1 n)

end

end A259546.P3190230005945830008

namespace A259546

/-- `n^3*Δ[A000071(n+1)]` -/
def P3190230005945830008.Spec : Prop :=
  ∀ n, P3190230005945830008.a n = A259546 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3190230005945830008.correct : P3190230005945830008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259546] [A259546.P3190230005945830008.f1, A259546.P3190230005945830008.a, A259546.P10792724282004956357.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a]

end A259546

/-! ## A259546.P12005415839537771455

`n*n²*A103609(2*n)`
-/

namespace A259546.P12005415839537771455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n ^ 2 : ℤ) * A103609 (2 * n))

end

end A259546.P12005415839537771455

namespace A259546

/-- `n*n²*A103609(2*n)` -/
def P12005415839537771455.Spec : Prop :=
  ∀ n, P12005415839537771455.a n = A259546 n

end A259546

/-! ## A259546.P13668714118427315889

`n*Δ[A000045(n+1)]*n²`
-/

namespace A259546.P13668714118427315889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n) * (n ^ 2 : ℤ)

end

end A259546.P13668714118427315889

namespace A259546

/-- `n*Δ[A000045(n+1)]*n²` -/
def P13668714118427315889.Spec : Prop :=
  ∀ n, P13668714118427315889.a n = A259546 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13668714118427315889.correct : P13668714118427315889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259546] [A259546.P13668714118427315889.f1, A259546.P13668714118427315889.a, A259546.P10792724282004956357.a] [A000045, A000045.P11838749114346432762.a]

end A259546

/-! ## A259546.P12907648263413389191

`n*A000045(2*n-n)*n²`
-/

namespace A259546.P12907648263413389191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000045 (2 * n - n) * (n ^ 2 : ℤ)

end

end A259546.P12907648263413389191

namespace A259546

/-- `n*A000045(2*n-n)*n²` -/
def P12907648263413389191.Spec : Prop :=
  ∀ n, P12907648263413389191.a n = A259546 n

end A259546

/-! ## A259546.P9476412366808277731

`A000045(n)*A000578(n)`
-/

namespace A259546.P9476412366808277731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A000578 n

end

end A259546.P9476412366808277731

namespace A259546

/-- `A000045(n)*A000578(n)` -/
def P9476412366808277731.Spec : Prop :=
  ∀ n, P9476412366808277731.a n = A259546 n

/-- Found by the tactic `unfold_references`. -/
theorem P9476412366808277731.correct : P9476412366808277731.Spec := by
  intro n
  simp only [A259546, Nat.add_sub_cancel, A259546.P9476412366808277731.a, A259546.P10792724282004956357.a, A000045, A000045.P11838749114346432762.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259546

/-! ## A259546.P17701252515279273720

`A045925(n)*A253909(n)`
-/

namespace A259546.P17701252515279273720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045925 n * A253909 n

end

end A259546.P17701252515279273720

namespace A259546

/-- `A045925(n)*A253909(n)` -/
def P17701252515279273720.Spec : Prop :=
  ∀ n, P17701252515279273720.a n = A259546 n

end A259546

/-! ## A259546.P3176435183370794666

`A000045(n)*A034828(2*n)`
-/

namespace A259546.P3176435183370794666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A034828 (2 * n)

end

end A259546.P3176435183370794666

namespace A259546

/-- `A000045(n)*A034828(2*n)` -/
def P3176435183370794666.Spec : Prop :=
  ∀ n, P3176435183370794666.a n = A259546 n

end A259546

/-! ## A259546.P7244171757245030286

`(A002062(n)-n)*A000578(n)`
-/

namespace A259546.P7244171757245030286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002062 n - (n : ℤ)) * A000578 n

end

end A259546.P7244171757245030286

namespace A259546

/-- `(A002062(n)-n)*A000578(n)` -/
def P7244171757245030286.Spec : Prop :=
  ∀ n, P7244171757245030286.a n = A259546 n

/-- Found by the tactic `unfold_references`. -/
theorem P7244171757245030286.correct : P7244171757245030286.Spec := by
  intro n
  simp only [A259546, Nat.add_sub_cancel, A259546.P7244171757245030286.a, A259546.P10792724282004956357.a, A000045, A000045.P11838749114346432762.a, A000578, A000578.P12162961755414704816.a, A002062, A002062.P4072436808255348786.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259546

/-! ## A259546.P5766559641089750820

`n*A000045(n)*A000290(n)`
-/

namespace A259546.P5766559641089750820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000045 n * A000290 n)

end

end A259546.P5766559641089750820

namespace A259546

/-- `n*A000045(n)*A000290(n)` -/
def P5766559641089750820.Spec : Prop :=
  ∀ n, P5766559641089750820.a n = A259546 n

/-- Found by the tactic `unfold_references`. -/
theorem P5766559641089750820.correct : P5766559641089750820.Spec := by
  intro n
  simp only [A259546, Nat.add_sub_cancel, A259546.P5766559641089750820.a, A259546.P10792724282004956357.a, A000045, A000045.P11838749114346432762.a, A000290, A000290.P12206242496348924484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259546

/-! ## A259546.P3875937224449831951

`n*A000045(n)*A253909(n)`
-/

namespace A259546.P3875937224449831951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000045 n * A253909 n)

end

end A259546.P3875937224449831951

namespace A259546

/-- `n*A000045(n)*A253909(n)` -/
def P3875937224449831951.Spec : Prop :=
  ∀ n, P3875937224449831951.a n = A259546 n

end A259546

/-! ## A259546.P8075742552781434273

`n*A000045(n)*∑[A004273(n)]`
-/

namespace A259546.P8075742552781434273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000045 n * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A259546.P8075742552781434273

namespace A259546

/-- `n*A000045(n)*∑[A004273(n)]` -/
def P8075742552781434273.Spec : Prop :=
  ∀ n, P8075742552781434273.a n = A259546 n

end A259546

/-!
# A259547: a(n) = n^4*Fibonacci(n).

The programs for A259547, the canonical program `A259547.P6115006685320739777` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259547 has offset 0).

The definition of A259547 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^4*A000045(n)` (program `A259547.P6115006685320739777`, by `A259547.P6115006685320739777.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259547.P6115006685320739777

`n^4*A000045(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A259547

/-- `n^4*A000045(n)` -/
def P6115006685320739777.Spec : Prop :=
  ∀ n, P6115006685320739777.a n = A259547 n

theorem P6115006685320739777.correct : P6115006685320739777.Spec := by
  intro n
  simp only [A259547]

end A259547

/-! ## A259547.P6685864735168656874

`ogf((x+11x^2+87x^3+48x^4+240x^5-48x^6+87x^7-11x^8+x^9)/(1-5x+5x^2+10x^3-15x^4-11x^5+15x^6+10x^7-5x^8-5x^9-x^10))`
-/

namespace A259547.P6685864735168656874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 11, 87, 48, 240, -48, 87, -11, 1] [1, -5, 5, 10, -15, -11, 15, 10, -5, -5, -1] n

end

end A259547.P6685864735168656874

namespace A259547

/-- `ogf((x+11x^2+87x^3+48x^4+240x^5-48x^6+87x^7-11x^8+x^9)/(1-5x+5x^2+10x^3-15x^4-11x^5+15x^6+10x^7-5x^8-5x^9-x^10))` -/
def P6685864735168656874.Spec : Prop :=
  ∀ n, P6685864735168656874.a n = A259547 n

end A259547

/-! ## A259547.P2532143196346448718

`n*A259546(n)`
-/

namespace A259547.P2532143196346448718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A259546 n

end

end A259547.P2532143196346448718

namespace A259547

/-- `n*A259546(n)` -/
def P2532143196346448718.Spec : Prop :=
  ∀ n, P2532143196346448718.a n = A259547 n

/-- Found by the tactic `unfold_references`. -/
theorem P2532143196346448718.correct : P2532143196346448718.Spec := by
  intro n
  simp only [A259547, Nat.add_sub_cancel, A259547.P2532143196346448718.a, A259547.P6115006685320739777.a, A000045, A000045.P11838749114346432762.a, A259546, A259546.P10792724282004956357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259547

/-! ## A259547.P7264548103074549380

`n²*A259451(n)`
-/

namespace A259547.P7264548103074549380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A259451 n

end

end A259547.P7264548103074549380

namespace A259547

/-- `n²*A259451(n)` -/
def P7264548103074549380.Spec : Prop :=
  ∀ n, P7264548103074549380.a n = A259547 n

/-- Found by the tactic `unfold_references`. -/
theorem P7264548103074549380.correct : P7264548103074549380.Spec := by
  intro n
  simp only [A259547, Nat.add_sub_cancel, A259547.P7264548103074549380.a, A259547.P6115006685320739777.a, A000045, A000045.P11838749114346432762.a, A259451, A259451.P12788333351686099515.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259547

/-! ## A259547.P10971847764451590058

`n^3*A045925(n)`
-/

namespace A259547.P10971847764451590058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) * A045925 n

end

end A259547.P10971847764451590058

namespace A259547

/-- `n^3*A045925(n)` -/
def P10971847764451590058.Spec : Prop :=
  ∀ n, P10971847764451590058.a n = A259547 n

/-- Found by the tactic `unfold_references`. -/
theorem P10971847764451590058.correct : P10971847764451590058.Spec := by
  intro n
  simp only [A259547, Nat.add_sub_cancel, A259547.P10971847764451590058.a, A259547.P6115006685320739777.a, A000045, A000045.P11838749114346432762.a, A045925, A045925.P2609971174242523106.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259547

/-! ## A259547.P2399868288205516434

`abs(n²²*A236191(n))`
-/

namespace A259547.P2399868288205516434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n ^ 2) ^ 2 : ℤ) * A236191 n|

end

end A259547.P2399868288205516434

namespace A259547

/-- `abs(n²²*A236191(n))` -/
def P2399868288205516434.Spec : Prop :=
  ∀ n, P2399868288205516434.a n = A259547 n

end A259547

/-! ## A259547.P11851031200218118652

`abs(n²²*A333378(n))`
-/

namespace A259547.P11851031200218118652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n ^ 2) ^ 2 : ℤ) * A333378 n|

end

end A259547.P11851031200218118652

namespace A259547

/-- `abs(n²²*A333378(n))` -/
def P11851031200218118652.Spec : Prop :=
  ∀ n, P11851031200218118652.a n = A259547 n

end A259547

/-! ## A259547.P979641879143581819

`n²²*A212804(n+1)`
-/

namespace A259547.P979641879143581819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A212804 (n + 1)

end

end A259547.P979641879143581819

namespace A259547

/-- `n²²*A212804(n+1)` -/
def P979641879143581819.Spec : Prop :=
  ∀ n, P979641879143581819.a n = A259547 n

end A259547

/-! ## A259547.P18343475012583768671

`n²²*A324969(n+1)`
-/

namespace A259547.P18343475012583768671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A324969 (n + 1)

end

end A259547.P18343475012583768671

namespace A259547

/-- `n²²*A324969(n+1)` -/
def P18343475012583768671.Spec : Prop :=
  ∀ n, P18343475012583768671.a n = A259547 n

end A259547

/-! ## A259547.P920694088284001296

`n²²*A053602(2*n)`
-/

namespace A259547.P920694088284001296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A053602 (2 * n)

end

end A259547.P920694088284001296

namespace A259547

/-- `n²²*A053602(2*n)` -/
def P920694088284001296.Spec : Prop :=
  ∀ n, P920694088284001296.a n = A259547 n

end A259547

/-! ## A259547.P4962170320694562215

`n²²*A103609(2*n)`
-/

namespace A259547.P4962170320694562215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A103609 (2 * n)

end

end A259547.P4962170320694562215

namespace A259547

/-- `n²²*A103609(2*n)` -/
def P4962170320694562215.Spec : Prop :=
  ∀ n, P4962170320694562215.a n = A259547 n

end A259547

/-! ## A259547.P15527380383680822799

`n²²*A302126(2*n)`
-/

namespace A259547.P15527380383680822799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A302126 (2 * n)

end

end A259547.P15527380383680822799

namespace A259547

/-- `n²²*A302126(2*n)` -/
def P15527380383680822799.Spec : Prop :=
  ∀ n, P15527380383680822799.a n = A259547 n

end A259547

/-! ## A259547.P9693717499594711719

`n²²*Δ[A000045(n+1)]`
-/

namespace A259547.P9693717499594711719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * (f1 (n + 1) - f1 n)

end

end A259547.P9693717499594711719

namespace A259547

/-- `n²²*Δ[A000045(n+1)]` -/
def P9693717499594711719.Spec : Prop :=
  ∀ n, P9693717499594711719.a n = A259547 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9693717499594711719.correct : P9693717499594711719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259547] [A259547.P9693717499594711719.f1, A259547.P9693717499594711719.a, A259547.P6115006685320739777.a] [A000045, A000045.P11838749114346432762.a]

end A259547

/-! ## A259547.P6658818074553393816

`A000045(n)*A000583(n)`
-/

namespace A259547.P6658818074553393816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A000583 n

end

end A259547.P6658818074553393816

namespace A259547

/-- `A000045(n)*A000583(n)` -/
def P6658818074553393816.Spec : Prop :=
  ∀ n, P6658818074553393816.a n = A259547 n

/-- Found by the tactic `unfold_references`. -/
theorem P6658818074553393816.correct : P6658818074553393816.Spec := by
  intro n
  simp only [A259547, Nat.add_sub_cancel, A259547.P6658818074553393816.a, A259547.P6115006685320739777.a, A000045, A000045.P11838749114346432762.a, A000583, A000583.P14547500281748394449.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259547

/-! ## A259547.P16373263859489095158

`A000045(n)*A011863(2*n)`
-/

namespace A259547.P16373263859489095158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A011863 (2 * n)

end

end A259547.P16373263859489095158

namespace A259547

/-- `A000045(n)*A011863(2*n)` -/
def P16373263859489095158.Spec : Prop :=
  ∀ n, P16373263859489095158.a n = A259547 n

end A259547

/-! ## A259547.P6801482215561936799

`A000045(n)*A030179(2*n)`
-/

namespace A259547.P6801482215561936799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A030179 (2 * n)

end

end A259547.P6801482215561936799

namespace A259547

/-- `A000045(n)*A030179(2*n)` -/
def P6801482215561936799.Spec : Prop :=
  ∀ n, P6801482215561936799.a n = A259547 n

end A259547

/-! ## A259547.P16663528147195239418

`n*A000045(n)*A000578(n)`
-/

namespace A259547.P16663528147195239418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000045 n * A000578 n)

end

end A259547.P16663528147195239418

namespace A259547

/-- `n*A000045(n)*A000578(n)` -/
def P16663528147195239418.Spec : Prop :=
  ∀ n, P16663528147195239418.a n = A259547 n

/-- Found by the tactic `unfold_references`. -/
theorem P16663528147195239418.correct : P16663528147195239418.Spec := by
  intro n
  simp only [A259547, Nat.add_sub_cancel, A259547.P16663528147195239418.a, A259547.P6115006685320739777.a, A000045, A000045.P11838749114346432762.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259547

/-! ## A259547.P1499188977733162001

`n*A045925(n)*A253909(n)`
-/

namespace A259547.P1499188977733162001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A045925 n * A253909 n)

end

end A259547.P1499188977733162001

namespace A259547

/-- `n*A045925(n)*A253909(n)` -/
def P1499188977733162001.Spec : Prop :=
  ∀ n, P1499188977733162001.a n = A259547 n

end A259547

/-! ## A259547.P9922759530333808579

`A000045(n)*record[A080099(n)²²]`
-/

namespace A259547.P9922759530333808579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A080099 n ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259547.P9922759530333808579

namespace A259547

/-- `A000045(n)*record[A080099(n)²²]` -/
def P9922759530333808579.Spec : Prop :=
  ∀ n, P9922759530333808579.a n = A259547 n

end A259547

/-! ## A259547.P6031351975312998052

`A000045(n)*A000290(A000290(n))`
-/

namespace A259547.P6031351975312998052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A000290 (A000290 n).toNat

end

end A259547.P6031351975312998052

namespace A259547

/-- `A000045(n)*A000290(A000290(n))` -/
def P6031351975312998052.Spec : Prop :=
  ∀ n, P6031351975312998052.a n = A259547 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6031351975312998052.correct : P6031351975312998052.Spec := by
  sequence_tactic Tactics.window7_closers_references [A259547] [A259547.P6031351975312998052.a, A259547.P6115006685320739777.a] [A000045, A000045.P11838749114346432762.a, A000290, A000290.P12206242496348924484.a]

end A259547

/-!
# A259548: Numbers divisible only by primes of the form 6*m-1.

The programs for A259548, the canonical program `A259548.P18234213199835216627` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259548 has offset 1).

The definition of A259548 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259548.P18234213199835216627

`record[A000265(A004612(n+1)*A006519(n+1))]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A259548

/-- `record[A000265(A004612(n+1)*A006519(n+1))]` -/
def P18234213199835216627.Spec : Prop :=
  ∀ n, P18234213199835216627.a n = A259548 (n + 1)

theorem P18234213199835216627.correct : P18234213199835216627.Spec := by
  intro n
  simp only [A259548, Nat.add_sub_cancel]

end A259548

/-! ## A259548.P1715367211680149551

`eq[A035536(n), A387908(n)]`
-/

namespace A259548.P1715367211680149551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035536 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387908 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259548.P1715367211680149551

namespace A259548

/-- `eq[A035536(n), A387908(n)]` -/
def P1715367211680149551.Spec : Prop :=
  ∀ n, (P1715367211680149551.a n : ℤ) = A259548 (n + 1)

end A259548

/-! ## A259548.P6571379075076163539

`eq[A133851(n), A387908(n)]`
-/

namespace A259548.P6571379075076163539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133851 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387908 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259548.P6571379075076163539

namespace A259548

/-- `eq[A133851(n), A387908(n)]` -/
def P6571379075076163539.Spec : Prop :=
  ∀ n, (P6571379075076163539.a n : ℤ) = A259548 (n + 1)

end A259548

/-!
# A259549: Triangle T(n,k) with rows of length 2n-1 filled with consecutive integers, each appearing twice except for the last term, T(n,2n-1) = n(n+1)/2.

The programs for A259549, the canonical program `A259549.P10181913513683013065` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259549 has offset 1).

The definition of A259549 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259549.P13127301994898012191

`fp[comp[comp[∑[n]]+n]]`
-/

namespace A259549.P13127301994898012191
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A259549.P13127301994898012191

namespace A259549

/-- `fp[comp[comp[∑[n]]+n]]` -/
def P13127301994898012191.Spec : Prop :=
  ∀ n, (P13127301994898012191.a n : ℤ) = A259549 (n + 1)

end A259549

/-! ## A259549.P5883956612342024573

`ceil(comp[∑[2*n]]/2)`
-/

namespace A259549.P5883956612342024573
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) / 2⌉

end

end A259549.P5883956612342024573

namespace A259549

/-- `ceil(comp[∑[2*n]]/2)` -/
def P5883956612342024573.Spec : Prop :=
  ∀ n, P5883956612342024573.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P8234364125588493705

`∑[comp[∑[2*n]]%2]`
-/

namespace A259549.P8234364125588493705
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P8234364125588493705

namespace A259549

/-- `∑[comp[∑[2*n]]%2]` -/
def P8234364125588493705.Spec : Prop :=
  ∀ n, (P8234364125588493705.a n : ℤ) = A259549 (n + 1)

end A259549

/-! ## A259549.P2768374062815209030

`∑[and(1, comp[∑[2*n]])]`
-/

namespace A259549.P2768374062815209030
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P2768374062815209030

namespace A259549

/-- `∑[and(1, comp[∑[2*n]])]` -/
def P2768374062815209030.Spec : Prop :=
  ∀ n, (P2768374062815209030.a n : ℤ) = A259549 (n + 1)

end A259549

/-! ## A259549.P3656401308960806234

`round((fp[n²]+n)/2)`
-/

namespace A259549.P3656401308960806234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun j => n < f1 j) 0 + n : ℚ) / 2)

end

end A259549.P3656401308960806234

namespace A259549

/-- `round((fp[n²]+n)/2)` -/
def P3656401308960806234.Spec : Prop :=
  ∀ n, P3656401308960806234.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P12089072941840421249

`round(cosh(log(comp[∑[2*n]])))`
-/

namespace A259549.P12089072941840421249
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℝ)))

end

end A259549.P12089072941840421249

namespace A259549

/-- `round(cosh(log(comp[∑[2*n]])))` -/
def P12089072941840421249.Spec : Prop :=
  ∀ n, P12089072941840421249.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P6038517176412143342

`∑[char[∑[gcd(2, T(n-1,k))]]]` with `a(0)=0, a(1)=1`
-/

namespace A259549.P6038517176412143342
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f3 =>
  Nat.gcd 2 (SequenceMachineLib.triUp f3 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P6038517176412143342

namespace A259549

/-- `∑[char[∑[gcd(2, T(n-1,k))]]]` -/
def P6038517176412143342.Spec : Prop :=
  ∀ n, (P6038517176412143342.a n : ℤ) = A259549 (n + 1)

end A259549

/-! ## A259549.P12111157771706491151

`∑[char[2*n-row(n)]]`
-/

namespace A259549.P12111157771706491151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (SequenceMachineLib.triRow n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P12111157771706491151

namespace A259549

/-- `∑[char[2*n-row(n)]]` -/
def P12111157771706491151.Spec : Prop :=
  ∀ n, (P12111157771706491151.a n : ℤ) = A259549 (n + 1)

end A259549

/-! ## A259549.P15954814641687455752

`round(comp[2*C(n, 2)]/2)`
-/

namespace A259549.P15954814641687455752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) / 2)

end

end A259549.P15954814641687455752

namespace A259549

/-- `round(comp[2*C(n, 2)]/2)` -/
def P15954814641687455752.Spec : Prop :=
  ∀ n, P15954814641687455752.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P684373336104106101

`∑[(comp[n²+n]%2)²]`
-/

namespace A259549.P684373336104106101
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n % 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P684373336104106101

namespace A259549

/-- `∑[(comp[n²+n]%2)²]` -/
def P684373336104106101.Spec : Prop :=
  ∀ n, (P684373336104106101.a n : ℤ) = A259549 (n + 1)

end A259549

/-! ## A259549.P13758687631935875734

`floor((fp[n²]+n+1)/2)`
-/

namespace A259549.P13758687631935875734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.nth (fun j => n < f1 j) 0 + (n + 1) : ℚ) / 2⌋

end

end A259549.P13758687631935875734

namespace A259549

/-- `floor((fp[n²]+n+1)/2)` -/
def P13758687631935875734.Spec : Prop :=
  ∀ n, P13758687631935875734.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P13836978162732205750

`comp[∑[2*n]]-a(n-1)` with `a(0)=1`
-/

namespace A259549.P13836978162732205750
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - a (n - 1)

end

end A259549.P13836978162732205750

namespace A259549

/-- `comp[∑[2*n]]-a(n-1)` -/
def P13836978162732205750.Spec : Prop :=
  ∀ n, P13836978162732205750.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P8779751022986829151

`abs(comp[n²+n]-a(n-1))` with `a(0)=1`
-/

namespace A259549.P8779751022986829151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - a (n - 1)|

end

end A259549.P8779751022986829151

namespace A259549

/-- `abs(comp[n²+n]-a(n-1))` -/
def P8779751022986829151.Spec : Prop :=
  ∀ n, P8779751022986829151.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P5861187516549710905

`ceil(sqrt(n+1))+n-a(n-1)` with `a(0)=1`
-/

namespace A259549.P5861187516549710905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt (n + 1 : ℝ)⌉ + ((n : ℤ) - a (n - 1))

end

end A259549.P5861187516549710905

namespace A259549

/-- `ceil(sqrt(n+1))+n-a(n-1)` -/
def P5861187516549710905.Spec : Prop :=
  ∀ n, P5861187516549710905.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P7171434313393379866

`n+1-fp[fp[∑[n]]+2*n+1]`
-/

namespace A259549.P7171434313393379866
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 + (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A259549.P7171434313393379866

namespace A259549

/-- `n+1-fp[fp[∑[n]]+2*n+1]` -/
def P7171434313393379866.Spec : Prop :=
  ∀ n, P7171434313393379866.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P10181913513683013065

`∑[A071028(n)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A259549

/-- `∑[A071028(n)]` -/
def P10181913513683013065.Spec : Prop :=
  ∀ n, P10181913513683013065.a n = A259549 (n + 1)

theorem P10181913513683013065.correct : P10181913513683013065.Spec := by
  intro n
  simp only [A259549, Nat.add_sub_cancel]

end A259549

/-! ## A259549.P15081629152033510533

`∑[char[A133280(n)]]`
-/

namespace A259549.P15081629152033510533
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133280 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P15081629152033510533

namespace A259549

/-- `∑[char[A133280(n)]]` -/
def P15081629152033510533.Spec : Prop :=
  ∀ n, (P15081629152033510533.a n : ℤ) = A259549 (n + 1)

end A259549

/-! ## A259549.P5726693462527650287

`∑[1-A397086(n)]`
-/

namespace A259549.P5726693462527650287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A397086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P5726693462527650287

namespace A259549

/-- `∑[1-A397086(n)]` -/
def P5726693462527650287.Spec : Prop :=
  ∀ n, P5726693462527650287.a n = A259549 (n + 1)

end A259549

/-! ## A259549.P17442777140635160172

`∑[char[A083920(n)+n]]`
-/

namespace A259549.P17442777140635160172
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083920 n + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P17442777140635160172

namespace A259549

/-- `∑[char[A083920(n)+n]]` -/
def P17442777140635160172.Spec : Prop :=
  ∀ n, (P17442777140635160172.a n : ℤ) = A259549 (n + 1)

end A259549

/-! ## A259549.P5066937442704854030

`∑[char[A001614(n+1)-1]]`
-/

namespace A259549.P5066937442704854030
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001614 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259549.P5066937442704854030

namespace A259549

/-- `∑[char[A001614(n+1)-1]]` -/
def P5066937442704854030.Spec : Prop :=
  ∀ n, (P5066937442704854030.a n : ℤ) = A259549 (n + 1)

end A259549

/-!
# A259550: a(n) = C(5*n-1,2*n)/3, n > 0, a(0) = 1.

The programs for A259550, there is no canonical definition to state claims against.
-/

/-! ## A259550.P7741549559904301368

`ceil(A001450(n)/5)`
-/

namespace A259550.P7741549559904301368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001450 n : ℚ) / 5⌉

end

end A259550.P7741549559904301368

/-! ## A259550.P11194082510189277201

`ceil(C(5*n, 2*n)/5)`
-/

namespace A259550.P11194082510189277201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (5 * n) (2 * n) : ℚ) / 5⌉

end

end A259550.P11194082510189277201

/-! ## A259550.P10897416853760441693

`A092392(A062725(n)+1)/2`
-/

namespace A259550.P10897416853760441693
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092392 (A062725 n + 1).toNat : ℚ) / 2

end

end A259550.P10897416853760441693

/-! ## A259550.P9625140166593947914

`A009766(A022267(n))`
-/

namespace A259550.P9625140166593947914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009766 (A022267 n).toNat

end

end A259550.P9625140166593947914

/-! ## A259550.P16741157333269437325

`A115126(A140064(n))`
-/

namespace A259550.P16741157333269437325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115126 (A140064 n).toNat

end

end A259550.P16741157333269437325

/-!
# A259551: Expansion of f(x^2, x^3) * f(-x^4, -x^6) / f(-x^2) in powers of x where f(,) is the Ramanujan general theta function.

The programs for A259551, there is no canonical definition to state claims against.
-/

/-! ## A259551.P17902089111620377606

`(-1)^n*A053258(n)+A053266(n)`
-/

namespace A259551.P17902089111620377606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A053258 n + A053266 n

end

end A259551.P17902089111620377606

/-! ## A259551.P7287771239702477619

`A260971(n)+A053266(n)`
-/

namespace A259551.P7287771239702477619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260971 n + A053266 n

end

end A259551.P7287771239702477619

/-! ## A259551.P7391904966597940523

`A260971(n)+and(A116362(n), A279135(n))`
-/

namespace A259551.P7391904966597940523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260971 n + Int.land (A116362 n) (A279135 n)

end

end A259551.P7391904966597940523

/-! ## A259551.P16956502080223325175

`A260971(n)+and(A088041(n+1), A279135(n))`
-/

namespace A259551.P16956502080223325175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260971 n + Int.land (A088041 (n + 1)) (A279135 n)

end

end A259551.P16956502080223325175

/-! ## A259551.P4057470344638619120

`A260971(n)+and(A000225(n), A279135(n))`
-/

namespace A259551.P4057470344638619120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260971 n + Int.land (A000225 n) (A279135 n)

end

end A259551.P4057470344638619120

/-! ## A259551.P6744937060104986344

`A260971(n)+and(A140252(n), A279135(n))`
-/

namespace A259551.P6744937060104986344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260971 n + Int.land (A140252 n) (A279135 n)

end

end A259551.P6744937060104986344

/-!
# A259552: a(n) = (1/4)*n^4 - (1/2)*n^3 + (3/4)*n^2 - (1/2)*n + 41.

The programs for A259552, the canonical program `A259552.P14479016957459683326` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259552 has offset 1).

The definition of A259552 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/4*(n+1)^4-1/2*(n+1)^3+3/4*(n+1)²-1/2*(n+1)+41` (program `A259552.P18094334981437355720`, by `A259552.P18094334981437355720.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259552.P2560566425882313920

`ogf((41-162x+248x^2-162x^3+41x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A259552.P2560566425882313920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [41, -162, 248, -162, 41] [1, -5, 10, -10, 5, -1] n

end

end A259552.P2560566425882313920

namespace A259552

/-- `ogf((41-162x+248x^2-162x^3+41x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2560566425882313920.Spec : Prop :=
  ∀ n, P2560566425882313920.a n = A259552 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2560566425882313920.correct : P2560566425882313920.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259552, Nat.add_sub_cancel, A259552.P2560566425882313920.a, A259552.P14479016957459683326.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A259552

/-! ## A259552.P17906415267960082063

`(n+1)^4/4-(n+1)^3/2+3*(n+1)²/4-(n+1)/2+41`
-/

namespace A259552.P17906415267960082063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℚ) / 4 - ((n + 1) ^ 3 : ℚ) / 2 + (3 * (n + 1) ^ 2 : ℚ) / 4 - (n + 1 : ℚ) / 2 + 41

end

end A259552.P17906415267960082063

namespace A259552

/-- `(n+1)^4/4-(n+1)^3/2+3*(n+1)²/4-(n+1)/2+41` -/
def P17906415267960082063.Spec : Prop :=
  ∀ n, P17906415267960082063.a n = (A259552 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17906415267960082063.correct : P17906415267960082063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A259552, Nat.add_sub_cancel, A259552.P17906415267960082063.a, A259552.P14479016957459683326.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A259552, Nat.add_sub_cancel, A259552.P17906415267960082063.a, A259552.P14479016957459683326.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A259552

/-! ## A259552.P413318059837345520

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=41, a(1)=43, a(2)=53, a(3)=83, a(4)=151`
-/

namespace A259552.P413318059837345520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [41, 43, 53, 83, 151] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A259552.P413318059837345520

namespace A259552

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P413318059837345520.Spec : Prop :=
  ∀ n, P413318059837345520.a n = A259552 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P413318059837345520.correct : P413318059837345520.Spec := by
  sequence_tactic Tactics.keepers_merged [A259552] [A259552.P413318059837345520.a, A259552.P14479016957459683326.a] []

end A259552

/-! ## A259552.P18094334981437355720

`1/4*(n+1)^4-1/2*(n+1)^3+3/4*(n+1)²-1/2*(n+1)+41`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A259552.P18094334981437355720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * ((n + 1) ^ 4 : ℚ) - (1 : ℚ) / 2 * ((n + 1) ^ 3 : ℚ) + (3 : ℚ) / 4 * ((n + 1) ^ 2 : ℚ) - (1 : ℚ) / 2 * (n + 1 : ℚ) + 41

end

end A259552.P18094334981437355720

namespace A259552

/-- `1/4*(n+1)^4-1/2*(n+1)^3+3/4*(n+1)²-1/2*(n+1)+41` -/
def P18094334981437355720.Spec : Prop :=
  ∀ n, P18094334981437355720.a n = (A259552 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P18094334981437355720.correct : P18094334981437355720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A259552, Nat.add_sub_cancel, A259552.P18094334981437355720.a, A259552.P14479016957459683326.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A259552, Nat.add_sub_cancel, A259552.P18094334981437355720.a, A259552.P14479016957459683326.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A259552

/-! ## A259552.P14479016957459683326

`n*n²+n+a(n-1)` with `a(0)=41`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259552

/-- `n*n²+n+a(n-1)` -/
def P14479016957459683326.Spec : Prop :=
  ∀ n, (P14479016957459683326.a n : ℤ) = A259552 (n + 1)

theorem P14479016957459683326.correct : P14479016957459683326.Spec := by
  intro n
  simp only [A259552, Nat.add_sub_cancel]

end A259552

/-! ## A259552.P16155864065343941382

`C(n+1, 2)+C(n+1, 2)²+41`
-/

namespace A259552.P16155864065343941382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 + (Nat.choose (n + 1) 2 ^ 2 + 41)

end

end A259552.P16155864065343941382

namespace A259552

/-- `C(n+1, 2)+C(n+1, 2)²+41` -/
def P16155864065343941382.Spec : Prop :=
  ∀ n, (P16155864065343941382.a n : ℤ) = A259552 (n + 1)

end A259552

/-! ## A259552.P4849896998373453078

`C(n+1, 2)*(C(n+1, 2)+1)+41`
-/

namespace A259552.P4849896998373453078
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 * (Nat.choose (n + 1) 2 + 1) + 41

end

end A259552.P4849896998373453078

namespace A259552

/-- `C(n+1, 2)*(C(n+1, 2)+1)+41` -/
def P4849896998373453078.Spec : Prop :=
  ∀ n, (P4849896998373453078.a n : ℤ) = A259552 (n + 1)

end A259552

/-! ## A259552.P6386888538890046584

`record[(∑[2*n]+41)*char[∑[n]]]`
-/

namespace A259552.P6386888538890046584
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j + 41) * (if ∃ j, f3 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259552.P6386888538890046584

namespace A259552

/-- `record[(∑[2*n]+41)*char[∑[n]]]` -/
def P6386888538890046584.Spec : Prop :=
  ∀ n, (P6386888538890046584.a n : ℤ) = A259552 (n + 1)

end A259552

/-! ## A259552.P5591983221584485029

`A202018(∑[n])`
-/

namespace A259552.P5591983221584485029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202018 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A259552.P5591983221584485029

namespace A259552

/-- `A202018(∑[n])` -/
def P5591983221584485029.Spec : Prop :=
  ∀ n, P5591983221584485029.a n = A259552 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5591983221584485029.correct : P5591983221584485029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259552] [A259552.P5591983221584485029.f1, A259552.P5591983221584485029.a, A259552.P14479016957459683326.a] [A202018, A202018.P5130107977223247330.a]

end A259552

/-! ## A259552.P17719280888014903698

`A342253(5+∑[n])`
-/

namespace A259552.P17719280888014903698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342253 (5 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A259552.P17719280888014903698

namespace A259552

/-- `A342253(5+∑[n])` -/
def P17719280888014903698.Spec : Prop :=
  ∀ n, P17719280888014903698.a n = A259552 (n + 1)

end A259552

/-! ## A259552.P12116106180534657321

`A060566(∑[n]+40)`
-/

namespace A259552.P12116106180534657321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060566 (∑ j ∈ Finset.range (n + 1), f1 j + 40)

end

end A259552.P12116106180534657321

namespace A259552

/-- `A060566(∑[n]+40)` -/
def P12116106180534657321.Spec : Prop :=
  ∀ n, P12116106180534657321.a n = A259552 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12116106180534657321.correct : P12116106180534657321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259552] [A259552.P12116106180534657321.f1, A259552.P12116106180534657321.a, A259552.P14479016957459683326.a] [A060566, A060566.P14043830661255054793.a]

end A259552

/-!
# A259554: a(n) = Sum_{i=0..n} (2^(i)*(-1)^(i+n)*C(n,i)*C(2*n+i-1,n-1)).

The programs for A259554, the canonical program `A259554.P11961002059129947665` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259554 has offset 1).

The definition of A259554 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n+1, 2^#*(-1)^(#+n+1)*C(n+1, #)*C(2*(n+1)+#-1, n)]` (program `A259554.P11961002059129947665`, by `A259554.P11961002059129947665.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259554.P2184330023497578931

`1/2*∑{#}[n+1, C(n, n+1-#)*C(2*(n+1)+#-1, #)]`
-/

namespace A259554.P2184330023497578931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n ((n + 1 : ℤ) - (k : ℤ)).toNat * Nat.choose ((2 * (n + 1) + k : ℤ) - 1).toNat k : ℕ) : ℚ)

end

end A259554.P2184330023497578931

namespace A259554

/-- `1/2*∑{#}[n+1, C(n, n+1-#)*C(2*(n+1)+#-1, #)]` -/
def P2184330023497578931.Spec : Prop :=
  ∀ n, P2184330023497578931.a n = (A259554 (n + 1) : ℚ)

end A259554

/-! ## A259554.P11961002059129947665

`∑{#}[n+1, 2^#*(-1)^(#+n+1)*C(n+1, #)*C(2*(n+1)+#-1, n)]`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259554

/-- `∑{#}[n+1, 2^#*(-1)^(#+n+1)*C(n+1, #)*C(2*(n+1)+#-1, n)]` -/
def P11961002059129947665.Spec : Prop :=
  ∀ n, P11961002059129947665.a n = A259554 (n + 1)

theorem P11961002059129947665.correct : P11961002059129947665.Spec := by
  intro n
  simp only [A259554, Nat.add_sub_cancel]

end A259554

/-! ## A259554.P16066074626157900606

`∑{#}[n, C(n+1, #)*C(3*(n+1)-#-1, 2*(n+1))]`
-/

namespace A259554.P16066074626157900606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 1) k * Nat.choose ((3 * (n + 1) : ℤ) - (k : ℤ) - 1).toNat (2 * (n + 1))

end

end A259554.P16066074626157900606

namespace A259554

/-- `∑{#}[n, C(n+1, #)*C(3*(n+1)-#-1, 2*(n+1))]` -/
def P16066074626157900606.Spec : Prop :=
  ∀ n, (P16066074626157900606.a n : ℤ) = A259554 (n + 1)

end A259554

/-! ## A259554.P12853782053169695180

`A378611(1+n)/2`
-/

namespace A259554.P12853782053169695180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A378611 (1 + n) : ℚ) / 2

end

end A259554.P12853782053169695180

namespace A259554

/-- `A378611(1+n)/2` -/
def P12853782053169695180.Spec : Prop :=
  ∀ n, P12853782053169695180.a n = (A259554 (n + 1) : ℚ)

end A259554

/-! ## A259554.P11572594317900346844

`A114496(n+1)-A156894(n+1)`
-/

namespace A259554.P11572594317900346844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114496 (n + 1) - A156894 (n + 1)

end

end A259554.P11572594317900346844

namespace A259554

/-- `A114496(n+1)-A156894(n+1)` -/
def P11572594317900346844.Spec : Prop :=
  ∀ n, P11572594317900346844.a n = A259554 (n + 1)

end A259554

/-! ## A259554.P1841345876857616020

`A114188(2*(n+1)²)`
-/

namespace A259554.P1841345876857616020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114188 (2 * (n + 1) ^ 2)

end

end A259554.P1841345876857616020

namespace A259554

/-- `A114188(2*(n+1)²)` -/
def P1841345876857616020.Spec : Prop :=
  ∀ n, P1841345876857616020.a n = A259554 (n + 1)

end A259554

/-! ## A259554.P15225248683820682582

`A209414(2*(n+1)²)`
-/

namespace A259554.P15225248683820682582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209414 (2 * (n + 1) ^ 2)

end

end A259554.P15225248683820682582

namespace A259554

/-- `A209414(2*(n+1)²)` -/
def P15225248683820682582.Spec : Prop :=
  ∀ n, P15225248683820682582.a n = A259554 (n + 1)

end A259554

/-! ## A259554.P14133045234726572749

`abs(A110511(∑[A016825(n)]))`
-/

namespace A259554.P14133045234726572749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A110511 (∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A259554.P14133045234726572749

namespace A259554

/-- `abs(A110511(∑[A016825(n)]))` -/
def P14133045234726572749.Spec : Prop :=
  ∀ n, P14133045234726572749.a n = A259554 (n + 1)

end A259554

/-! ## A259554.P8136250909350265662

`abs(A110511(A001105(n+1)))`
-/

namespace A259554.P8136250909350265662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A110511 (A001105 (n + 1)).toNat|

end

end A259554.P8136250909350265662

namespace A259554

/-- `abs(A110511(A001105(n+1)))` -/
def P8136250909350265662.Spec : Prop :=
  ∀ n, P8136250909350265662.a n = A259554 (n + 1)

end A259554

/-! ## A259554.P10500528607811858936

`A208660(A058331(n+1))/2`
-/

namespace A259554.P10500528607811858936
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208660 (A058331 (n + 1)).toNat : ℚ) / 2

end

end A259554.P10500528607811858936

namespace A259554

/-- `A208660(A058331(n+1))/2` -/
def P10500528607811858936.Spec : Prop :=
  ∀ n, P10500528607811858936.a n = (A259554 (n + 1) : ℚ)

end A259554

/-!
# A259555: a(n) = 2*n^2 - 2*n + 17.

The programs for A259555, the canonical program `A259555.P7816943564928333054` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259555 has offset 1).

The definition of A259555 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)²-2*(n+1)+17` (program `A259555.P7816943564928333054`, by `A259555.P7816943564928333054.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259555.P16748482353005048695

`a(n-1)+4*n` with `a(0)=17`
-/

namespace A259555.P16748482353005048695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [17] fun n a =>
  a (n - 1) + 4 * n

end

end A259555.P16748482353005048695

namespace A259555

/-- `a(n-1)+4*n` -/
def P16748482353005048695.Spec : Prop :=
  ∀ n, (P16748482353005048695.a n : ℤ) = A259555 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P16748482353005048695.correct : P16748482353005048695.Spec := by
  intro n
  induction n with
  | zero => simp [A259555, A259555.P16748482353005048695.a, A259555.P7816943564928333054.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A259555, Nat.add_sub_cancel, A259555.P16748482353005048695.a, A259555.P7816943564928333054.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A259555

/-! ## A259555.P6296405840433645270

`ogf((17-30x+17x^2)/(1-3x+3x^2-x^3))`
-/

namespace A259555.P6296405840433645270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [17, -30, 17] [1, -3, 3, -1] n

end

end A259555.P6296405840433645270

namespace A259555

/-- `ogf((17-30x+17x^2)/(1-3x+3x^2-x^3))` -/
def P6296405840433645270.Spec : Prop :=
  ∀ n, P6296405840433645270.a n = A259555 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6296405840433645270.correct : P6296405840433645270.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259555, Nat.add_sub_cancel, A259555.P6296405840433645270.a, A259555.P7816943564928333054.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259555

/-! ## A259555.P7816943564928333054

`2*(n+1)²-2*(n+1)+17`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259555

/-- `2*(n+1)²-2*(n+1)+17` -/
def P7816943564928333054.Spec : Prop :=
  ∀ n, P7816943564928333054.a n = A259555 (n + 1)

theorem P7816943564928333054.correct : P7816943564928333054.Spec := by
  intro n
  simp only [A259555, Nat.add_sub_cancel]

end A259555

/-! ## A259555.P16223123949024950278

`xor(1, 4*(4+∑[n]))`
-/

namespace A259555.P16223123949024950278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (4 * (4 + ∑ j ∈ Finset.range (n + 1), f1 j))

end

end A259555.P16223123949024950278

namespace A259555

/-- `xor(1, 4*(4+∑[n]))` -/
def P16223123949024950278.Spec : Prop :=
  ∀ n, (P16223123949024950278.a n : ℤ) = A259555 (n + 1)

end A259555

/-! ## A259555.P14302696891065558680

`or(1, ∑[4*n])+16`
-/

namespace A259555.P14302696891065558680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + 16

end

end A259555.P14302696891065558680

namespace A259555

/-- `or(1, ∑[4*n])+16` -/
def P14302696891065558680.Spec : Prop :=
  ∀ n, (P14302696891065558680.a n : ℤ) = A259555 (n + 1)

end A259555

/-! ## A259555.P17062731897867138132

`∑[4+a(n-1)]` with `a(0)=17, a(1)=4`
-/

namespace A259555.P17062731897867138132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [17, 4] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259555.P17062731897867138132

namespace A259555

/-- `∑[4+a(n-1)]` -/
def P17062731897867138132.Spec : Prop :=
  ∀ n, (P17062731897867138132.a n : ℤ) = A259555 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17062731897867138132.correct : P17062731897867138132.Spec := by
  sequence_tactic Tactics.keepers_merged [A259555] [A259555.P17062731897867138132.f1, A259555.P17062731897867138132.a, A259555.P7816943564928333054.a] []

end A259555

/-! ## A259555.P14064049353293607696

`17-∑[a(n-1)-4]` with `a(0)=0`
-/

namespace A259555.P14064049353293607696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  17 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259555.P14064049353293607696

namespace A259555

/-- `17-∑[a(n-1)-4]` -/
def P14064049353293607696.Spec : Prop :=
  ∀ n, P14064049353293607696.a n = A259555 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14064049353293607696.correct : P14064049353293607696.Spec := by
  sequence_tactic Tactics.keepers_merged [A259555] [A259555.P14064049353293607696.f1, A259555.P14064049353293607696.a, A259555.P7816943564928333054.a] []

end A259555

/-! ## A259555.P18177302619464653431

`A158398(n+1)%A158634(n+1)`
-/

namespace A259555.P18177302619464653431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158398 (n + 1)) (A158634 (n + 1))

end

end A259555.P18177302619464653431

namespace A259555

/-- `A158398(n+1)%A158634(n+1)` -/
def P18177302619464653431.Spec : Prop :=
  ∀ n, P18177302619464653431.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P4046268472596906347

`record[18-A188653(n+1)]`
-/

namespace A259555.P4046268472596906347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 - A188653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259555.P4046268472596906347

namespace A259555

/-- `record[18-A188653(n+1)]` -/
def P4046268472596906347.Spec : Prop :=
  ∀ n, P4046268472596906347.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P4644913714454179777

`(A014209(2*n)-A023478(2*n+1))/2`
-/

namespace A259555.P4644913714454179777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014209 (2 * n) - A023478 (2 * n + 1) : ℚ) / 2

end

end A259555.P4644913714454179777

namespace A259555

/-- `(A014209(2*n)-A023478(2*n+1))/2` -/
def P4644913714454179777.Spec : Prop :=
  ∀ n, P4644913714454179777.a n = (A259555 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4644913714454179777.correct : P4644913714454179777.Spec := by
  intro n
  simp only [A259555, Nat.add_sub_cancel, A259555.P4644913714454179777.a, A259555.P7816943564928333054.a, A014209, A014209.P8391054817103649375.a, A023478, A023478.P13335276018786921324.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259555

/-! ## A259555.P13921629681983449390

`record[A286145(n)+17]`
-/

namespace A259555.P13921629681983449390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286145 n + 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259555.P13921629681983449390

namespace A259555

/-- `record[A286145(n)+17]` -/
def P13921629681983449390.Spec : Prop :=
  ∀ n, P13921629681983449390.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P151070391456621992

`A004766(∑[n]+4)`
-/

namespace A259555.P151070391456621992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004766 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A259555.P151070391456621992

namespace A259555

/-- `A004766(∑[n]+4)` -/
def P151070391456621992.Spec : Prop :=
  ∀ n, P151070391456621992.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P14215942503278549341

`A016813(∑[n]+4)`
-/

namespace A259555.P14215942503278549341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A259555.P14215942503278549341

namespace A259555

/-- `A016813(∑[n]+4)` -/
def P14215942503278549341.Spec : Prop :=
  ∀ n, P14215942503278549341.a n = A259555 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14215942503278549341.correct : P14215942503278549341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259555] [A259555.P14215942503278549341.f1, A259555.P14215942503278549341.a, A259555.P7816943564928333054.a] [A016813, A016813.P15626904835145642280.a]

end A259555

/-! ## A259555.P7784283827348241864

`A222945(∑[n]+4)`
-/

namespace A259555.P7784283827348241864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222945 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A259555.P7784283827348241864

namespace A259555

/-- `A222945(∑[n]+4)` -/
def P7784283827348241864.Spec : Prop :=
  ∀ n, P7784283827348241864.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P8568470514294633981

`A004273(A027694(n))`
-/

namespace A259555.P8568470514294633981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A027694 n).toNat

end

end A259555.P8568470514294633981

namespace A259555

/-- `A004273(A027694(n))` -/
def P8568470514294633981.Spec : Prop :=
  ∀ n, P8568470514294633981.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P13637429282326122314

`A005818(A027692(n))`
-/

namespace A259555.P13637429282326122314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005818 (A027692 n).toNat

end

end A259555.P13637429282326122314

namespace A259555

/-- `A005818(A027692(n))` -/
def P13637429282326122314.Spec : Prop :=
  ∀ n, P13637429282326122314.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P7499130924568611986

`A020742(A027690(n))`
-/

namespace A259555.P7499130924568611986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020742 (A027690 n).toNat

end

end A259555.P7499130924568611986

namespace A259555

/-- `A020742(A027690(n))` -/
def P7499130924568611986.Spec : Prop :=
  ∀ n, P7499130924568611986.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P10851304200029904074

`A004276(A048058(n))`
-/

namespace A259555.P10851304200029904074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004276 (A048058 n).toNat

end

end A259555.P10851304200029904074

namespace A259555

/-- `A004276(A048058(n))` -/
def P10851304200029904074.Spec : Prop :=
  ∀ n, P10851304200029904074.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P1698546503702887031

`A033465(A027693(n))`
-/

namespace A259555.P1698546503702887031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033465 (A027693 n).toNat

end

end A259555.P1698546503702887031

namespace A259555

/-- `A033465(A027693(n))` -/
def P1698546503702887031.Spec : Prop :=
  ∀ n, P1698546503702887031.a n = A259555 (n + 1)

end A259555

/-! ## A259555.P7552078027335142709

`A004274(A187710(n))`
-/

namespace A259555.P7552078027335142709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 (A187710 n).toNat

end

end A259555.P7552078027335142709

namespace A259555

/-- `A004274(A187710(n))` -/
def P7552078027335142709.Spec : Prop :=
  ∀ n, P7552078027335142709.a n = A259555 (n + 1)

end A259555

/-!
# A259556: Rectangular array, read by antidiagonals: T(h,k) = u(h) + v(k), where u = A000201 (lower Wythoff numbers), v = A001950 (upper Wythoff numbers), and h >= 1, k >= 1.

The programs for A259556, the canonical program `A259556.P7131408588609023786` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259556 has offset 1).

The definition of A259556 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1830 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259556.P7131408588609023786

`A001950(A004736(n+1))+A000201(A002260(n+1))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A259556

/-- `A001950(A004736(n+1))+A000201(A002260(n+1))` -/
def P7131408588609023786.Spec : Prop :=
  ∀ n, P7131408588609023786.a n = A259556 (n + 1)

theorem P7131408588609023786.correct : P7131408588609023786.Spec := by
  intro n
  simp only [A259556, Nat.add_sub_cancel]

end A259556

/-! ## A259556.P3206822460480512675

`A001950(A025581(n)+1)+A000201(A002260(n+1))`
-/

namespace A259556.P3206822460480512675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A025581 n + 1).toNat + A000201 (A002260 (n + 1)).toNat

end

end A259556.P3206822460480512675

namespace A259556

/-- `A001950(A025581(n)+1)+A000201(A002260(n+1))` -/
def P3206822460480512675.Spec : Prop :=
  ∀ n, P3206822460480512675.a n = A259556 (n + 1)

end A259556

/-!
# A259557: a(n) = binomial(4*n-1, 2*n).

The programs for A259557, there is no canonical definition to state claims against.
-/

/-! ## A259557.P9149850841999447421

`record[(2/n-4)*a(n-1)]` with `a(0)=1, a(1)=-1`
-/

namespace A259557.P9149850841999447421
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, -1] fun n f1 =>
  (2 / (n : ℚ) - 4) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259557.P9149850841999447421

/-! ## A259557.P7077626931426987863

`record[-(2*(2-n^(-1))*a(n-1))]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A259557.P7077626931426987863
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 3] fun n f1 =>
  -(2 * ((2 - (n : ℚ) ^ (-1 : ℤ)) * f1 (n - 1)))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259557.P7077626931426987863

/-! ## A259557.P7488926134195234071

`record[A110556(n)]`
-/

namespace A259557.P7488926134195234071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110556 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259557.P7488926134195234071

/-! ## A259557.P6571518661295502901

`A088218(2*n)`
-/

namespace A259557.P6571518661295502901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 (2 * n)

end

end A259557.P6571518661295502901

/-! ## A259557.P12839564983358695336

`A110556(2*n)`
-/

namespace A259557.P12839564983358695336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110556 (2 * n)

end

end A259557.P12839564983358695336

/-! ## A259557.P8896935352450032644

`A210736(4*n)`
-/

namespace A259557.P8896935352450032644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210736 (4 * n)

end

end A259557.P8896935352450032644

/-! ## A259557.P3254144282599578738

`A193382(8*n)`
-/

namespace A259557.P3254144282599578738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193382 (8 * n)

end

end A259557.P3254144282599578738

/-! ## A259557.P14123834426803372010

`ceil(A001448(n)/2)`
-/

namespace A259557.P14123834426803372010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001448 n : ℚ) / 2⌉

end

end A259557.P14123834426803372010

/-! ## A259557.P5814869313344677798

`A193632(∑[n]+n)`
-/

namespace A259557.P5814869313344677798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193632 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A259557.P5814869313344677798

/-! ## A259557.P10941387182425109393

`A260878(2*n)-1`
-/

namespace A259557.P10941387182425109393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260878 (2 * n) - 1

end

end A259557.P10941387182425109393

/-!
# A259558: Numbers n such that prime(n)-1 and prime(n+1)-1 have the same number of distinct prime factors.

The programs for A259558, the canonical program `A259558.P10968134983978428309` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259558 has offset 1).

The definition of A259558 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3249 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259558.P28727124543323549

`eq[0, Δ[A008334(1+n)]]+1`
-/

namespace A259558.P28727124543323549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008334 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A259558.P28727124543323549

namespace A259558

/-- `eq[0, Δ[A008334(1+n)]]+1` -/
def P28727124543323549.Spec : Prop :=
  ∀ n, (P28727124543323549.a n : ℤ) = A259558 (n + 1)

end A259558

/-! ## A259558.P10968134983978428309

`eq[A008334(n+2), A008334(n+1)]+1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A259558

/-- `eq[A008334(n+2), A008334(n+1)]+1` -/
def P10968134983978428309.Spec : Prop :=
  ∀ n, (P10968134983978428309.a n : ℤ) = A259558 (n + 1)

theorem P10968134983978428309.correct : P10968134983978428309.Spec := by
  intro n
  simp only [A259558, Nat.add_sub_cancel]

end A259558

/-! ## A259558.P54023490725284635

`eq[A008334(n+1), A008334(A000038(n)+n)]`
-/

namespace A259558.P54023490725284635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008334 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008334 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259558.P54023490725284635

namespace A259558

/-- `eq[A008334(n+1), A008334(A000038(n)+n)]` -/
def P54023490725284635.Spec : Prop :=
  ∀ n, (P54023490725284635.a n : ℤ) = A259558 (n + 1)

end A259558

/-! ## A259558.P2921570145669787486

`2*n+1-A343493(A068336(n+3))`
-/

namespace A259558.P2921570145669787486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - A343493 (A068336 (n + 3)).toNat

end

end A259558.P2921570145669787486

namespace A259558

/-- `2*n+1-A343493(A068336(n+3))` -/
def P2921570145669787486.Spec : Prop :=
  ∀ n, P2921570145669787486.a n = A259558 (n + 1)

end A259558

/-! ## A259558.P11100872178270477403

`A054385(n+1)+A007895(A006138(n))`
-/

namespace A259558.P11100872178270477403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054385 (n + 1) + A007895 (A006138 n).toNat

end

end A259558.P11100872178270477403

namespace A259558

/-- `A054385(n+1)+A007895(A006138(n))` -/
def P11100872178270477403.Spec : Prop :=
  ∀ n, P11100872178270477403.a n = A259558 (n + 1)

end A259558

/-!
# A259559: Numbers n such that prime(n)-1 and prime(n+1)-1 have the same number of prime factors, including repeats.

The programs for A259559, there is no canonical definition to state claims against.
-/

/-! ## A259559.P8030800288592446779

`eq[0, Δ[A023508(n+1)/gcd(n+1, n)]]+1`
-/

namespace A259559.P8030800288592446779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023508 (n + 1) : ℚ) / (Nat.gcd (n + 1) n : ℚ)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n + 1

end

end A259559.P8030800288592446779

/-! ## A259559.P14197450432011038385

`eq[A023508(n+2), A023508(n+3)]+2`
-/

namespace A259559.P14197450432011038385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023508 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023508 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A259559.P14197450432011038385

/-!
# A259560: Primes p such that p = 2kq + 1 for k a positive integer, q an odd prime and 2k <= q - 3.

The programs for A259560, there is no canonical definition to state claims against.
-/

/-! ## A259560.P3126831166305425584

`A111668(A249407(2+n))`
-/

namespace A259560.P3126831166305425584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111668 (A249407 (2 + n)).toNat

end

end A259560.P3126831166305425584

/-! ## A259560.P6194822678856545471

`filter[A111668(n+1), A267773(#)]`
-/

namespace A259560.P6194822678856545471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111668 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267773 (f1 j).toNat = 1) n)

end

end A259560.P6194822678856545471

/-! ## A259560.P1475918646701021640

`∩[A080037(n), A111668(n+1)]`
-/

namespace A259560.P1475918646701021640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080037 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259560.P1475918646701021640

/-! ## A259560.P1897923273323656943

`∩[A111668(n+1), A265412(n)]`
-/

namespace A259560.P1897923273323656943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265412 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259560.P1897923273323656943

/-! ## A259560.P17597533721246909734

`∩[A111668(n+1), A121658(n+1)]`
-/

namespace A259560.P17597533721246909734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121658 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259560.P17597533721246909734

/-! ## A259560.P15971694159335844102

`∩[A111668(n+1), A135668(n+1)]`
-/

namespace A259560.P15971694159335844102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259560.P15971694159335844102

/-!
# A259561: Numbers k such that k^2+2 is the product of a Fibonacci number and a Lucas number.

The programs for A259561, the canonical program `A259561.P1958353488269933393` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259561 has offset 1).

The definition of A259561 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259561.P1958353488269933393

`ogf((x-x^2-2x^3-3x^4+x^5-15x^6+6x^7-36x^8-15x^9+11x^10)/(1-3x+x^2))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259561

/-- `ogf((x-x^2-2x^3-3x^4+x^5-15x^6+6x^7-36x^8-15x^9+11x^10)/(1-3x+x^2))` -/
def P1958353488269933393.Spec : Prop :=
  ∀ n, P1958353488269933393.a n = A259561 (n + 1)

theorem P1958353488269933393.correct : P1958353488269933393.Spec := by
  intro n
  simp only [A259561, Nat.add_sub_cancel]

end A259561

/-! ## A259561.P3764038303264830861

`lt[n, A000415(A197169(n+4))]`
-/

namespace A259561.P3764038303264830861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000415 (A197169 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A259561.P3764038303264830861

namespace A259561

/-- `lt[n, A000415(A197169(n+4))]` -/
def P3764038303264830861.Spec : Prop :=
  ∀ n, (P3764038303264830861.a n : ℤ) = A259561 (n + 1)

end A259561

/-! ## A259561.P4941519192942408633

`lt[A004526(n), A303434(A197169(n+4))]`
-/

namespace A259561.P4941519192942408633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303434 (A197169 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A259561.P4941519192942408633

namespace A259561

/-- `lt[A004526(n), A303434(A197169(n+4))]` -/
def P4941519192942408633.Spec : Prop :=
  ∀ n, (P4941519192942408633.a n : ℤ) = A259561 (n + 1)

end A259561

/-! ## A259561.P17474641823203984225

`lt[A069011(n), A285015(A197169(n+4))]`
-/

namespace A259561.P17474641823203984225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069011 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285015 (A197169 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A259561.P17474641823203984225

namespace A259561

/-- `lt[A069011(n), A285015(A197169(n+4))]` -/
def P17474641823203984225.Spec : Prop :=
  ∀ n, (P17474641823203984225.a n : ℤ) = A259561 (n + 1)

end A259561

/-! ## A259561.P10325930523066068852

`lt[A022544(n+1), A197127(A197169(n+4))]`
-/

namespace A259561.P10325930523066068852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022544 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197127 (A197169 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A259561.P10325930523066068852

namespace A259561

/-- `lt[A022544(n+1), A197127(A197169(n+4))]` -/
def P10325930523066068852.Spec : Prop :=
  ∀ n, (P10325930523066068852.a n : ℤ) = A259561 (n + 1)

end A259561

/-!
# A259564: Numbers n such that the sum of the prime factors (including repeats) of prime(n)-1 and prime(n+1)-1 are the same.

The programs for A259564, there is no canonical definition to state claims against.
-/

/-! ## A259564.P752152371008544527

`eq[A210936(abs(2-n)+2), A210936(n+1)]`
-/

namespace A259564.P752152371008544527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210936 (|2 - (n : ℤ)| + 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210936 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259564.P752152371008544527

/-! ## A259564.P10988457572470571238

`A180410(A326293(n+2))+A008443(A056971(n))`
-/

namespace A259564.P10988457572470571238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180410 (A326293 (n + 2)).toNat + A008443 (A056971 n).toNat

end

end A259564.P10988457572470571238

/-!
# A259565: a(1) = 1, for n > 1 a(n) = smallest number not already in the sequence such that the arithmetic mean of two neighboring terms is a squarefree number.

The programs for A259565, there is no canonical definition to state claims against.
-/

/-! ## A259565.P2869237707695203779

`A267299(2*n+1)%record[A136034(2*n+3)]`
-/

namespace A259565.P2869237707695203779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136034 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267299 (2 * n + 1)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A259565.P2869237707695203779

/-! ## A259565.P3975321441897207020

`A267299(2*n+1)%A002623(A024537(n))`
-/

namespace A259565.P3975321441897207020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267299 (2 * n + 1)) (A002623 (A024537 n).toNat)

end

end A259565.P3975321441897207020

/-! ## A259565.P15003869177627451772

`A267299(2*n+1)+A045763(A138960(n+1))`
-/

namespace A259565.P15003869177627451772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267299 (2 * n + 1) + A045763 (A138960 (n + 1)).toNat

end

end A259565.P15003869177627451772

/-! ## A259565.P7910951195457542784

`A267299(2*n+1)+A010054(A000079(n+2))`
-/

namespace A259565.P7910951195457542784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267299 (2 * n + 1) + A010054 (A000079 (n + 2)).toNat

end

end A259565.P7910951195457542784

/-! ## A259565.P12195492134294140502

`A039963(A326117(n+4))*A267299(2*n+1)`
-/

namespace A259565.P12195492134294140502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039963 (A326117 (n + 4)).toNat * A267299 (2 * n + 1)

end

end A259565.P12195492134294140502

/-!
# A259566: Numbers following gaps in the sequence of base-3 numbers that don't contain 0.

The programs for A259566, the canonical program `A259566.P1447897168910659284` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259566 has offset 1).

The definition of A259566 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259566.P1447897168910659284

`A032924(2*n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A259566

/-- `A032924(2*n+1)` -/
def P1447897168910659284.Spec : Prop :=
  ∀ n, P1447897168910659284.a n = A259566 (n + 1)

theorem P1447897168910659284.correct : P1447897168910659284.Spec := by
  intro n
  simp only [A259566, Nat.add_sub_cancel]

end A259566

/-! ## A259566.P10809500150661570844

`record[3*(a(floor(n/2))+n%2)+1]` with `a(0)=1, a(1)=0`
-/

namespace A259566.P10809500150661570844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  3 * (f1 ⌊(n : ℚ) / 2⌋.toNat + n % 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259566.P10809500150661570844

namespace A259566

/-- `record[3*(a(floor(n/2))+n%2)+1]` -/
def P10809500150661570844.Spec : Prop :=
  ∀ n, (P10809500150661570844.a n : ℤ) = A259566 (n + 1)

end A259566

/-! ## A259566.P9861859042984379755

`record[3*(a(floor(n/2))-(or(1, n)-(n+1)))+1]` with `a(0)=1, a(1)=0`
-/

namespace A259566.P9861859042984379755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  3 * (f1 ⌊(n : ℚ) / 2⌋.toNat - ((Nat.lor 1 n : ℤ) - (n + 1 : ℤ))) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259566.P9861859042984379755

namespace A259566

/-- `record[3*(a(floor(n/2))-(or(1, n)-(n+1)))+1]` -/
def P9861859042984379755.Spec : Prop :=
  ∀ n, P9861859042984379755.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P11984623750045820290

`A191109(n+2)-1`
-/

namespace A259566.P11984623750045820290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191109 (n + 2) - 1

end

end A259566.P11984623750045820290

namespace A259566

/-- `A191109(n+2)-1` -/
def P11984623750045820290.Spec : Prop :=
  ∀ n, P11984623750045820290.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P8563117945168106408

`∑[abs(Δ[A191109(n+1)])]`
-/

namespace A259566.P8563117945168106408
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191109 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259566.P8563117945168106408

namespace A259566

/-- `∑[abs(Δ[A191109(n+1)])]` -/
def P8563117945168106408.Spec : Prop :=
  ∀ n, P8563117945168106408.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P3593765919893330761

`A032924(record[xor(1, n)])`
-/

namespace A259566.P3593765919893330761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A259566.P3593765919893330761

namespace A259566

/-- `A032924(record[xor(1, n)])` -/
def P3593765919893330761.Spec : Prop :=
  ∀ n, P3593765919893330761.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P22399437963142144

`record[A032924(n^(n%2))]`
-/

namespace A259566.P22399437963142144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n ^ (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259566.P22399437963142144

namespace A259566

/-- `record[A032924(n^(n%2))]` -/
def P22399437963142144.Spec : Prop :=
  ∀ n, P22399437963142144.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P8483021877613608606

`record[A032924(n^and(1, n))]`
-/

namespace A259566.P8483021877613608606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n ^ Nat.land 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259566.P8483021877613608606

namespace A259566

/-- `record[A032924(n^and(1, n))]` -/
def P8483021877613608606.Spec : Prop :=
  ∀ n, P8483021877613608606.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P8867297135619110820

`record[A032924(gcd(n, or(1, n)))]`
-/

namespace A259566.P8867297135619110820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (Nat.gcd n (Nat.lor 1 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259566.P8867297135619110820

namespace A259566

/-- `record[A032924(gcd(n, or(1, n)))]` -/
def P8867297135619110820.Spec : Prop :=
  ∀ n, P8867297135619110820.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P14848570179749917782

`A153775(2*(n+1))-1`
-/

namespace A259566.P14848570179749917782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153775 (2 * (n + 1)) - 1

end

end A259566.P14848570179749917782

namespace A259566

/-- `A153775(2*(n+1))-1` -/
def P14848570179749917782.Spec : Prop :=
  ∀ n, P14848570179749917782.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P3988197869948523727

`A107681(2*n+1)+A107680(2*n+1)`
-/

namespace A259566.P3988197869948523727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107681 (2 * n + 1) + A107680 (2 * n + 1)

end

end A259566.P3988197869948523727

namespace A259566

/-- `A107681(2*n+1)+A107680(2*n+1)` -/
def P3988197869948523727.Spec : Prop :=
  ∀ n, P3988197869948523727.a n = A259566 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3988197869948523727.correct : P3988197869948523727.Spec := by
  intro n
  simp only [A259566, Nat.add_sub_cancel, A259566.P3988197869948523727.a, A259566.P1447897168910659284.a, A032924, A032924.P18310276245285467851.a, A107680, A107680.P2091678372907018845.a, A107681, A107681.P6693878412057773898.a, A000523, A000523.P3314682526375882520.a, A003462, A003462.P13985754852886705544.a, A005836, A005836.P12367569128854000442.a, A062050, A062050.P17235940281182373868.a, A006257, A006257.P11499791249913637549.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259566

/-! ## A259566.P1204512383750919461

`A048787(A132140(n+1))`
-/

namespace A259566.P1204512383750919461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048787 (A132140 (n + 1)).toNat

end

end A259566.P1204512383750919461

namespace A259566

/-- `A048787(A132140(n+1))` -/
def P1204512383750919461.Spec : Prop :=
  ∀ n, P1204512383750919461.a n = A259566 (n + 1)

end A259566

/-! ## A259566.P2898601066260692485

`∩[A032924(n+1), A056991(n+1)]`
-/

namespace A259566.P2898601066260692485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259566.P2898601066260692485

namespace A259566

/-- `∩[A032924(n+1), A056991(n+1)]` -/
def P2898601066260692485.Spec : Prop :=
  ∀ n, (P2898601066260692485.a n : ℤ) = A259566 (n + 1)

end A259566

/-! ## A259566.P15781340934107903323

`∩[A032924(n+1), A242660(n+1)]`
-/

namespace A259566.P15781340934107903323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242660 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259566.P15781340934107903323

namespace A259566

/-- `∩[A032924(n+1), A242660(n+1)]` -/
def P15781340934107903323.Spec : Prop :=
  ∀ n, (P15781340934107903323.a n : ℤ) = A259566 (n + 1)

end A259566

/-! ## A259566.P14859815219207415719

`∩[A032924(n+1), A016777(n)]`
-/

namespace A259566.P14859815219207415719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259566.P14859815219207415719

namespace A259566

/-- `∩[A032924(n+1), A016777(n)]` -/
def P14859815219207415719.Spec : Prop :=
  ∀ n, (P14859815219207415719.a n : ℤ) = A259566 (n + 1)

end A259566

/-! ## A259566.P10633959163982421831

`∩[A026140(n+1), A032924(n+1)]`
-/

namespace A259566.P10633959163982421831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026140 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259566.P10633959163982421831

namespace A259566

/-- `∩[A026140(n+1), A032924(n+1)]` -/
def P10633959163982421831.Spec : Prop :=
  ∀ n, (P10633959163982421831.a n : ℤ) = A259566 (n + 1)

end A259566

/-! ## A259566.P4339518395353504970

`∩[A026225(n+1), A032924(n+1)]`
-/

namespace A259566.P4339518395353504970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026225 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259566.P4339518395353504970

namespace A259566

/-- `∩[A026225(n+1), A032924(n+1)]` -/
def P4339518395353504970.Spec : Prop :=
  ∀ n, (P4339518395353504970.a n : ℤ) = A259566 (n + 1)

end A259566

/-! ## A259566.P4814950495582302757

`∩[A029739(n+1), A032924(n+1)]`
-/

namespace A259566.P4814950495582302757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259566.P4814950495582302757

namespace A259566

/-- `∩[A029739(n+1), A032924(n+1)]` -/
def P4814950495582302757.Spec : Prop :=
  ∀ n, (P4814950495582302757.a n : ℤ) = A259566 (n + 1)

end A259566

/-! ## A259566.P11728027302102736849

`∩[A032924(n+1), A047234(n+1)]`
-/

namespace A259566.P11728027302102736849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047234 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259566.P11728027302102736849

namespace A259566

/-- `∩[A032924(n+1), A047234(n+1)]` -/
def P11728027302102736849.Spec : Prop :=
  ∀ n, (P11728027302102736849.a n : ℤ) = A259566 (n + 1)

end A259566

/-! ## A259566.P17717755925870584139

`∩[A032924(n+1), A055047(n+1)]`
-/

namespace A259566.P17717755925870584139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055047 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259566.P17717755925870584139

namespace A259566

/-- `∩[A032924(n+1), A055047(n+1)]` -/
def P17717755925870584139.Spec : Prop :=
  ∀ n, (P17717755925870584139.a n : ℤ) = A259566 (n + 1)

end A259566

/-!
# A259568: Numbers following gaps in the sequence of base-4 numbers that don't contain 0.

The programs for A259568, the canonical program `A259568.P3249392609009160413` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259568 has offset 1).

The definition of A259568 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9841 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259568.P3249392609009160413

`record[gcd(4*n+1, A292370(n))]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A259568

/-- `record[gcd(4*n+1, A292370(n))]` -/
def P3249392609009160413.Spec : Prop :=
  ∀ n, (P3249392609009160413.a n : ℤ) = A259568 (n + 1)

theorem P3249392609009160413.correct : P3249392609009160413.Spec := by
  intro n
  simp only [A259568, Nat.add_sub_cancel]

end A259568

/-! ## A259568.P12922874341000858764

`A023705(1+3*n)`
-/

namespace A259568.P12922874341000858764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (1 + 3 * n)

end

end A259568.P12922874341000858764

namespace A259568

/-- `A023705(1+3*n)` -/
def P12922874341000858764.Spec : Prop :=
  ∀ n, P12922874341000858764.a n = A259568 (n + 1)

end A259568

/-! ## A259568.P6850675054259279315

`record[and(-3, A023705(n+1))]`
-/

namespace A259568.P6850675054259279315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (A023705 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259568.P6850675054259279315

namespace A259568

/-- `record[and(-3, A023705(n+1))]` -/
def P6850675054259279315.Spec : Prop :=
  ∀ n, P6850675054259279315.a n = A259568 (n + 1)

end A259568

/-! ## A259568.P6749076891899478922

`A023705(n+2+n+n)-1`
-/

namespace A259568.P6749076891899478922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 2 + n + n) - 1

end

end A259568.P6749076891899478922

namespace A259568

/-- `A023705(n+2+n+n)-1` -/
def P6749076891899478922.Spec : Prop :=
  ∀ n, P6749076891899478922.a n = A259568 (n + 1)

end A259568

/-! ## A259568.P14306011914169033962

`4*record[n/A277872(n)]+1`
-/

namespace A259568.P14306011914169033962
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A277872 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A259568.P14306011914169033962

namespace A259568

/-- `4*record[n/A277872(n)]+1` -/
def P14306011914169033962.Spec : Prop :=
  ∀ n, P14306011914169033962.a n = (A259568 (n + 1) : ℚ)

end A259568

/-! ## A259568.P2375310791215040415

`record[(4*n+1)*(1-A160380(n))]`
-/

namespace A259568.P2375310791215040415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℤ) * (1 - A160380 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259568.P2375310791215040415

namespace A259568

/-- `record[(4*n+1)*(1-A160380(n))]` -/
def P2375310791215040415.Spec : Prop :=
  ∀ n, P2375310791215040415.a n = A259568 (n + 1)

end A259568

/-! ## A259568.P15774540379529536150

`∩[A023705(n+1), A016813(n)]`
-/

namespace A259568.P15774540379529536150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259568.P15774540379529536150

namespace A259568

/-- `∩[A023705(n+1), A016813(n)]` -/
def P15774540379529536150.Spec : Prop :=
  ∀ n, (P15774540379529536150.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P6338398164816184552

`∩[4*n, A023706(n+1)]+1`
-/

namespace A259568.P6338398164816184552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A259568.P6338398164816184552

namespace A259568

/-- `∩[4*n, A023706(n+1)]+1` -/
def P6338398164816184552.Spec : Prop :=
  ∀ n, (P6338398164816184552.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P12550319645575575692

`∩[A023705(n+1), A277549(n+1)]`
-/

namespace A259568.P12550319645575575692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277549 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259568.P12550319645575575692

namespace A259568

/-- `∩[A023705(n+1), A277549(n+1)]` -/
def P12550319645575575692.Spec : Prop :=
  ∀ n, (P12550319645575575692.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P9803702008428861348

`∩[A023705(n+1), A047610(n+1)]`
-/

namespace A259568.P9803702008428861348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047610 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259568.P9803702008428861348

namespace A259568

/-- `∩[A023705(n+1), A047610(n+1)]` -/
def P9803702008428861348.Spec : Prop :=
  ∀ n, (P9803702008428861348.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P4765053340567231709

`∩[A023705(n+1), A047616(n+1)]`
-/

namespace A259568.P4765053340567231709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047616 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259568.P4765053340567231709

namespace A259568

/-- `∩[A023705(n+1), A047616(n+1)]` -/
def P4765053340567231709.Spec : Prop :=
  ∀ n, (P4765053340567231709.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P15392577875210238770

`∩[A023705(n+1), A230239(n+1)]`
-/

namespace A259568.P15392577875210238770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230239 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259568.P15392577875210238770

namespace A259568

/-- `∩[A023705(n+1), A230239(n+1)]` -/
def P15392577875210238770.Spec : Prop :=
  ∀ n, (P15392577875210238770.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P16678794667937738260

`∩[A023705(n+1), A042948(n)]`
-/

namespace A259568.P16678794667937738260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259568.P16678794667937738260

namespace A259568

/-- `∩[A023705(n+1), A042948(n)]` -/
def P16678794667937738260.Spec : Prop :=
  ∀ n, (P16678794667937738260.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P1328016341156624379

`∩[A023705(n+1), A100832(n+1)]`
-/

namespace A259568.P1328016341156624379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259568.P1328016341156624379

namespace A259568

/-- `∩[A023705(n+1), A100832(n+1)]` -/
def P1328016341156624379.Spec : Prop :=
  ∀ n, (P1328016341156624379.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P4779716820844766125

`eq[A292370(n), A324300(n)]`
-/

namespace A259568.P4779716820844766125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292370 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324300 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259568.P4779716820844766125

namespace A259568

/-- `eq[A292370(n), A324300(n)]` -/
def P4779716820844766125.Spec : Prop :=
  ∀ n, (P4779716820844766125.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P18306164258093400011

`eq[A008425(n), A160380(n)]`
-/

namespace A259568.P18306164258093400011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008425 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160380 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259568.P18306164258093400011

namespace A259568

/-- `eq[A008425(n), A160380(n)]` -/
def P18306164258093400011.Spec : Prop :=
  ∀ n, (P18306164258093400011.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P3844999477328067568

`eq[A003815(n), A277872(n)]`
-/

namespace A259568.P3844999477328067568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003815 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277872 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259568.P3844999477328067568

namespace A259568

/-- `eq[A003815(n), A277872(n)]` -/
def P3844999477328067568.Spec : Prop :=
  ∀ n, (P3844999477328067568.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P350118258453120472

`eq[A009531(n), A277872(n)]`
-/

namespace A259568.P350118258453120472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277872 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259568.P350118258453120472

namespace A259568

/-- `eq[A009531(n), A277872(n)]` -/
def P350118258453120472.Spec : Prop :=
  ∀ n, (P350118258453120472.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P6457339672263614628

`eq[A008425(n), A292370(n)]`
-/

namespace A259568.P6457339672263614628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008425 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292370 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259568.P6457339672263614628

namespace A259568

/-- `eq[A008425(n), A292370(n)]` -/
def P6457339672263614628.Spec : Prop :=
  ∀ n, (P6457339672263614628.a n : ℤ) = A259568 (n + 1)

end A259568

/-! ## A259568.P12588158409414989261

`eq[A151930(n), A292370(n)]`
-/

namespace A259568.P12588158409414989261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151930 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292370 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259568.P12588158409414989261

namespace A259568

/-- `eq[A151930(n), A292370(n)]` -/
def P12588158409414989261.Spec : Prop :=
  ∀ n, (P12588158409414989261.a n : ℤ) = A259568 (n + 1)

end A259568

/-!
# A259570: Smallest m such that A259565(m) = 2*n-1.

The programs for A259570, there is no canonical definition to state claims against.
-/

/-! ## A259570.P6139048522609697138

`A133256(A127288(n+1)%p?[A127288(n)])`
-/

namespace A259570.P6139048522609697138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127288 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133256 (Int.tmod (A127288 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))).toNat

end

end A259570.P6139048522609697138

/-! ## A259570.P1026138070571297291

`A257677(n+2)-A000265(A000079(n))`
-/

namespace A259570.P1026138070571297291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257677 (n + 2) - A000265 (A000079 n).toNat

end

end A259570.P1026138070571297291

/-! ## A259570.P15051181621242706824

`A257677(n+2)-A132199(A022096(n))`
-/

namespace A259570.P15051181621242706824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257677 (n + 2) - A132199 (A022096 n).toNat

end

end A259570.P15051181621242706824

/-! ## A259570.P12131200267594154017

`A257677(n+2)-A000045(∑[A091536(n)])`
-/

namespace A259570.P12131200267594154017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091536 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257677 (n + 2) - A000045 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A259570.P12131200267594154017

/-! ## A259570.P15460727124824929856

`A257677(n+2)-A257679(A137702(n+1))`
-/

namespace A259570.P15460727124824929856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257677 (n + 2) - A257679 (A137702 (n + 1)).toNat

end

end A259570.P15460727124824929856

/-!
# A259572: Reciprocity array of 0; rectangular, read by antidiagonals.

The programs for A259572, the canonical program `A259572.P4293494890795653436` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259572 has offset 1).

The definition of A259572 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1830 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259572.P17908656561643475442

`A259575(1+n)-A054431(n+1)`
-/

namespace A259572.P17908656561643475442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259575 (1 + n) - A054431 (n + 1)

end

end A259572.P17908656561643475442

namespace A259572

/-- `A259575(1+n)-A054431(n+1)` -/
def P17908656561643475442.Spec : Prop :=
  ∀ n, P17908656561643475442.a n = A259572 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17908656561643475442.correct : P17908656561643475442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259572] [A259572.P17908656561643475442.a, A259572.P4293494890795653436.a] [A003989, A003989.P17625825116561089887.a, A004247, A004247.P2751605162508615148.a, A004526, A004526.P10084182425416171735.a, A054431, A054431.P18068191222335207140.a, A259575, A259575.P16051763447520310388.a, A077478, A077478.P5509421538947395275.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a]

end A259572

/-! ## A259572.P2098683845948729170

`(A003991(1+n)-A074712(n+1))/2`
-/

namespace A259572.P2098683845948729170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (1 + n) - A074712 (n + 1) : ℚ) / 2

end

end A259572.P2098683845948729170

namespace A259572

/-- `(A003991(1+n)-A074712(n+1))/2` -/
def P2098683845948729170.Spec : Prop :=
  ∀ n, P2098683845948729170.a n = (A259572 (n + 1) : ℚ)

end A259572

/-! ## A259572.P4293494890795653436

`A004526(A004247(n)+A003989(n+1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A259572

/-- `A004526(A004247(n)+A003989(n+1))` -/
def P4293494890795653436.Spec : Prop :=
  ∀ n, P4293494890795653436.a n = A259572 (n + 1)

theorem P4293494890795653436.correct : P4293494890795653436.Spec := by
  intro n
  simp only [A259572, Nat.add_sub_cancel]

end A259572

/-! ## A259572.P8780505988334557305

`A025480(A004247(n)+A003989(n+1)-1)`
-/

namespace A259572.P8780505988334557305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A004247 n + A003989 (n + 1) - 1).toNat

end

end A259572.P8780505988334557305

namespace A259572

/-- `A025480(A004247(n)+A003989(n+1)-1)` -/
def P8780505988334557305.Spec : Prop :=
  ∀ n, P8780505988334557305.a n = A259572 (n + 1)

end A259572

/-! ## A259572.P12835068935754575262

`A078898(A003991(n+1)-A074712(n+1))`
-/

namespace A259572.P12835068935754575262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A003991 (n + 1) - A074712 (n + 1)).toNat

end

end A259572.P12835068935754575262

namespace A259572

/-- `A078898(A003991(n+1)-A074712(n+1))` -/
def P12835068935754575262.Spec : Prop :=
  ∀ n, P12835068935754575262.a n = A259572 (n + 1)

end A259572

/-! ## A259572.P9266519701662271780

`A055941(A038871(n+2))`
-/

namespace A259572.P9266519701662271780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055941 (A038871 (n + 2)).toNat

end

end A259572.P9266519701662271780

namespace A259572

/-- `A055941(A038871(n+2))` -/
def P9266519701662271780.Spec : Prop :=
  ∀ n, P9266519701662271780.a n = A259572 (n + 1)

end A259572

/-!
# A259573: Number of distinct differences in row n of the reciprocity array of 0.

The programs for A259573, there is no canonical definition to state claims against.
-/

/-! ## A259573.P56230658186219435

`A005811(A063750(n+1))+n%2`
-/

namespace A259573.P56230658186219435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A063750 (n + 1)).toNat + ((n % 2 : ℕ) : ℤ)

end

end A259573.P56230658186219435

/-! ## A259573.P14202972168418623758

`A005811(A063750(n+1))+A000035(n)`
-/

namespace A259573.P14202972168418623758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A063750 (n + 1)).toNat + A000035 n

end

end A259573.P14202972168418623758

/-! ## A259573.P314796983083273667

`A005811(A000034(n)*A063750(n+1))`
-/

namespace A259573.P314796983083273667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A000034 n * A063750 (n + 1)).toNat

end

end A259573.P314796983083273667

/-! ## A259573.P4599675510512938972

`A005811(A063750(n+1))+Δ[A004526(n)]`
-/

namespace A259573.P4599675510512938972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A063750 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A259573.P4599675510512938972

/-!
# A259574: Sum of numbers in the n-th antidiagonal of the reciprocity array of 0.

The programs for A259574, there is no canonical definition to state claims against.
-/

/-! ## A259574.P10453769712715436590

`A259577(n+1)-Δ[A002088(n)]`
-/

namespace A259574.P10453769712715436590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259577 (n + 1) - (f1 (n + 1) - f1 n)

end

end A259574.P10453769712715436590

/-! ## A259574.P17869445037729014305

`A259577(1+n)-Δ[A005728(n)]`
-/

namespace A259574.P17869445037729014305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259577 (1 + n) - (f1 (n + 1) - f1 n)

end

end A259574.P17869445037729014305

/-! ## A259574.P4120881840868075853

`A259577(n+1)-A000010(n+1)`
-/

namespace A259574.P4120881840868075853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259577 (n + 1) - A000010 (n + 1)

end

end A259574.P4120881840868075853

/-! ## A259574.P595893549872235885

`A259577(n+1)-A349137(A005408(n))`
-/

namespace A259574.P595893549872235885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259577 (n + 1) - A349137 (A005408 n).toNat

end

end A259574.P595893549872235885

/-! ## A259574.P1690797029832278215

`A259577(n+1)-A349137(A317439(n+1))`
-/

namespace A259574.P1690797029832278215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259577 (n + 1) - A349137 (A317439 (n + 1)).toNat

end

end A259574.P1690797029832278215

/-! ## A259574.P17856556326021941545

`A259577(n+1)-A127465(A000124(n))`
-/

namespace A259574.P17856556326021941545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259577 (n + 1) - A127465 (A000124 n).toNat

end

end A259574.P17856556326021941545

/-! ## A259574.P9334584689584031914

`A259577(n+1)-A059379(∑[n]+1)`
-/

namespace A259574.P9334584689584031914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259577 (n + 1) - A059379 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A259574.P9334584689584031914

/-!
# A259575: Reciprocity array of 1; rectangular, read by antidiagonals.

The programs for A259575, the canonical program `A259575.P16051763447520310388` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259575 has offset 1).

The definition of A259575 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1830 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259575.P16051763447520310388

`A259572(1+n)+A054431(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A259575

/-- `A259572(1+n)+A054431(n+1)` -/
def P16051763447520310388.Spec : Prop :=
  ∀ n, P16051763447520310388.a n = A259575 (n + 1)

theorem P16051763447520310388.correct : P16051763447520310388.Spec := by
  intro n
  simp only [A259575, Nat.add_sub_cancel]

end A259575

/-! ## A259575.P4450301459335308683

`A259572(n+1)+A008683(A003989(n+1)²)`
-/

namespace A259575.P4450301459335308683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259572 (n + 1) + A008683 (A003989 (n + 1) ^ 2).toNat

end

end A259575.P4450301459335308683

namespace A259575

/-- `A259572(n+1)+A008683(A003989(n+1)²)` -/
def P4450301459335308683.Spec : Prop :=
  ∀ n, P4450301459335308683.a n = A259575 (n + 1)

end A259575

/-! ## A259575.P4882907171129060320

`A259572(n+1)+A055615(A003989(n+1)²)`
-/

namespace A259575.P4882907171129060320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259572 (n + 1) + A055615 (A003989 (n + 1) ^ 2).toNat

end

end A259575.P4882907171129060320

namespace A259575

/-- `A259572(n+1)+A055615(A003989(n+1)²)` -/
def P4882907171129060320.Spec : Prop :=
  ∀ n, P4882907171129060320.a n = A259575 (n + 1)

end A259575

/-! ## A259575.P13118739927834069528

`A259572(n+1)+A001221(ceil(2/A003989(n+1)))`
-/

namespace A259575.P13118739927834069528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259572 (n + 1) + A001221 ⌈2 / (A003989 (n + 1) : ℚ)⌉.toNat

end

end A259575.P13118739927834069528

namespace A259575

/-- `A259572(n+1)+A001221(ceil(2/A003989(n+1)))` -/
def P13118739927834069528.Spec : Prop :=
  ∀ n, P13118739927834069528.a n = A259575 (n + 1)

end A259575

/-! ## A259575.P16456113714296195486

`A054431(n+1)+A004526(A004247(n)+A003989(n+1))`
-/

namespace A259575.P16456113714296195486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054431 (n + 1) + A004526 (A004247 n + A003989 (n + 1)).toNat

end

end A259575.P16456113714296195486

namespace A259575

/-- `A054431(n+1)+A004526(A004247(n)+A003989(n+1))` -/
def P16456113714296195486.Spec : Prop :=
  ∀ n, P16456113714296195486.a n = A259575 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16456113714296195486.correct : P16456113714296195486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259575] [A259575.P16456113714296195486.a, A259575.P16051763447520310388.a] [A003989, A003989.P17625825116561089887.a, A004247, A004247.P2751605162508615148.a, A004526, A004526.P10084182425416171735.a, A054431, A054431.P18068191222335207140.a, A259572, A259572.P4293494890795653436.a, A077478, A077478.P5509421538947395275.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a]

end A259575

/-! ## A259575.P3843718370343145214

`A054431(n+1)+A025480(A004247(n)+A003989(n+1)-1)`
-/

namespace A259575.P3843718370343145214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054431 (n + 1) + A025480 (A004247 n + A003989 (n + 1) - 1).toNat

end

end A259575.P3843718370343145214

namespace A259575

/-- `A054431(n+1)+A025480(A004247(n)+A003989(n+1)-1)` -/
def P3843718370343145214.Spec : Prop :=
  ∀ n, P3843718370343145214.a n = A259575 (n + 1)

end A259575

/-! ## A259575.P9671184311760377774

`A078898(A003991(n+1)-A074712(n+1))+A054431(n+1)`
-/

namespace A259575.P9671184311760377774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A003991 (n + 1) - A074712 (n + 1)).toNat + A054431 (n + 1)

end

end A259575.P9671184311760377774

namespace A259575

/-- `A078898(A003991(n+1)-A074712(n+1))+A054431(n+1)` -/
def P9671184311760377774.Spec : Prop :=
  ∀ n, P9671184311760377774.a n = A259575 (n + 1)

end A259575

/-! ## A259575.P17186271561659716319

`A055941(A038871(n+2))+A054431(n+1)`
-/

namespace A259575.P17186271561659716319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055941 (A038871 (n + 2)).toNat + A054431 (n + 1)

end

end A259575.P17186271561659716319

namespace A259575

/-- `A055941(A038871(n+2))+A054431(n+1)` -/
def P17186271561659716319.Spec : Prop :=
  ∀ n, P17186271561659716319.a n = A259575 (n + 1)

end A259575

/-!
# A259576: Number of distinct differences in row n of the reciprocity array of 1.

The programs for A259576, there is no canonical definition to state claims against.
-/

/-! ## A259576.P7684697903259022432

`A257564(A074400(n+1)-A058026(n+1))`
-/

namespace A259576.P7684697903259022432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257564 (A074400 (n + 1) - A058026 (n + 1)).toNat

end

end A259576.P7684697903259022432

/-! ## A259576.P14737987899098554470

`A259579(A357983(n+1))`
-/

namespace A259576.P14737987899098554470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259579 (A357983 (n + 1)).toNat

end

end A259576.P14737987899098554470

/-! ## A259576.P12603943448548572002

`∑{d}[n+1, A187810(A130899(#+1))%3]`
-/

namespace A259576.P12603943448548572002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (A187810 (A130899 (d + 1)).toNat) 3

end

end A259576.P12603943448548572002

/-! ## A259576.P1955052394773803324

`A283431(A197504(A078896(n+1))+n)`
-/

namespace A259576.P1955052394773803324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283431 (A197504 (A078896 (n + 1)).toNat + (n : ℤ)).toNat

end

end A259576.P1955052394773803324

/-! ## A259576.P6008008404041551935

`A005811(A184096(n+1)%(or(1, 2^n)+3))`
-/

namespace A259576.P6008008404041551935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (Int.tmod (A184096 (n + 1)) (Nat.lor 1 (2 ^ n) + 3 : ℤ)).toNat

end

end A259576.P6008008404041551935

/-!
# A259577: Sum of numbers in the n-th antidiagonal of the reciprocity array of 1.

The programs for A259577, there is no canonical definition to state claims against.
-/

/-! ## A259577.P6669954072406673751

`A259580(1+n)-A345082(n+1)`
-/

namespace A259577.P6669954072406673751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259580 (1 + n) - A345082 (n + 1)

end

end A259577.P6669954072406673751

/-! ## A259577.P3128556715794273480

`A259574(n+1)+Δ[A002088(n)]`
-/

namespace A259577.P3128556715794273480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259574 (n + 1) + (f1 (n + 1) - f1 n)

end

end A259577.P3128556715794273480

/-! ## A259577.P9699527343319425583

`A259574(1+n)+Δ[A005728(n)]`
-/

namespace A259577.P9699527343319425583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259574 (1 + n) + (f1 (n + 1) - f1 n)

end

end A259577.P9699527343319425583

/-! ## A259577.P155203802357432770

`A259574(n+1)+A000010(n+1)`
-/

namespace A259577.P155203802357432770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259574 (n + 1) + A000010 (n + 1)

end

end A259577.P155203802357432770

/-! ## A259577.P9755372107717767876

`A259574(n+1)+sqrt(A127473(n+1))`
-/

namespace A259577.P9755372107717767876
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A259574 (n + 1) : ℝ) + Real.sqrt (A127473 (n + 1) : ℝ)

end

end A259577.P9755372107717767876

/-! ## A259577.P5720237807478900868

`A349137(2*n+1)+A259574(n+1)`
-/

namespace A259577.P5720237807478900868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349137 (2 * n + 1) + A259574 (n + 1)

end

end A259577.P5720237807478900868

/-!
# A259578: Reciprocity array of 2; rectangular, read by antidiagonals.

The programs for A259578, there is no canonical definition to state claims against.
-/

/-! ## A259578.P463303095168223603

`A043558(A141690(n))+1`
-/

namespace A259578.P463303095168223603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043558 (A141690 n).toNat + 1

end

end A259578.P463303095168223603

/-! ## A259578.P10744409377738048307

`A235224(lcm(3, A333157(n)))`
-/

namespace A259578.P10744409377738048307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235224 (Int.lcm 3 (A333157 n))

end

end A259578.P10744409377738048307

/-! ## A259578.P6626420836993826212

`A229895(A359573(n+1))+1`
-/

namespace A259578.P6626420836993826212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229895 (A359573 (n + 1)).toNat + 1

end

end A259578.P6626420836993826212

/-! ## A259578.P15401487670322003399

`A138033(A225910(n))+2`
-/

namespace A259578.P15401487670322003399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138033 (A225910 n).toNat + 2

end

end A259578.P15401487670322003399

/-! ## A259578.P5153721479619969182

`A055093(A156584(n))`
-/

namespace A259578.P5153721479619969182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055093 (A156584 n).toNat

end

end A259578.P5153721479619969182

/-!
# A259580: Sum of numbers in the n-th antidiagonal of the reciprocity array of 2.

The programs for A259580, there is no canonical definition to state claims against.
-/

/-! ## A259580.P2378489607967976656

`A345082(1+n)+A259577(n+1)`
-/

namespace A259580.P2378489607967976656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345082 (1 + n) + A259577 (n + 1)

end

end A259580.P2378489607967976656

/-! ## A259580.P3357397696000507196

`A259574(n+1)+A345082(n+1)+Δ[A002088(n)]`
-/

namespace A259580.P3357397696000507196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259574 (n + 1) + (A345082 (n + 1) + (f1 (n + 1) - f1 n))

end

end A259580.P3357397696000507196

/-! ## A259580.P15742558907050188880

`A259574(n+1)+A345082(n+1)+Δ[A005728(n)]`
-/

namespace A259580.P15742558907050188880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259574 (n + 1) + (A345082 (n + 1) + (f1 (n + 1) - f1 n))

end

end A259580.P15742558907050188880

/-! ## A259580.P1432614619147565390

`A000010(n+1)+A345082(n+1)+A259574(n+1)`
-/

namespace A259580.P1432614619147565390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + (A345082 (n + 1) + A259574 (n + 1))

end

end A259580.P1432614619147565390

/-! ## A259580.P3340913525149864772

`A345082(n+1)+A349137(2*n+1)+A259574(n+1)`
-/

namespace A259580.P3340913525149864772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345082 (n + 1) + (A349137 (2 * n + 1) + A259574 (n + 1))

end

end A259580.P3340913525149864772

/-!
# A259581: Reciprocity array of 3; rectangular, read by antidiagonals.

The programs for A259581, there is no canonical definition to state claims against.
-/

/-! ## A259581.P12665287676091425500

`A080513(A003983(n+1))+A043562(A155452(n))`
-/

namespace A259581.P12665287676091425500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (A003983 (n + 1)).toNat + A043562 (A155452 n).toNat

end

end A259581.P12665287676091425500

/-! ## A259581.P5435740492230833207

`A329320(A112492(n))+2`
-/

namespace A259581.P5435740492230833207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329320 (A112492 n).toNat + 2

end

end A259581.P5435740492230833207

/-! ## A259581.P6981334477179406753

`A178042(2*A055652(n))`
-/

namespace A259581.P6981334477179406753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178042 (2 * A055652 n).toNat

end

end A259581.P6981334477179406753

/-!
# A259582: Number of distinct differences in row n of the reciprocity array of 3.

The programs for A259582, there is no canonical definition to state claims against.
-/

/-! ## A259582.P816683206146805507

`A219654(n+3)-A035179(A000079(n))`
-/

namespace A259582.P816683206146805507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219654 (n + 3) - A035179 (A000079 n).toNat

end

end A259582.P816683206146805507

/-! ## A259582.P18094186817932224225

`A219654(n+3)-A351014(A077957(n))`
-/

namespace A259582.P18094186817932224225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219654 (n + 3) - A351014 (A077957 n).toNat

end

end A259582.P18094186817932224225

/-! ## A259582.P17572597831966933745

`A174901(gcd(A097272(n+1), A174906(3*(n+2))))`
-/

namespace A259582.P17572597831966933745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174901 (Int.gcd (A097272 (n + 1)) (A174906 (3 * (n + 2))))

end

end A259582.P17572597831966933745

/-! ## A259582.P18335510200018196732

`∑{e}[A164249(record[A135020(n+1)]), #]`
-/

namespace A259582.P18335510200018196732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135020 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164249 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A259582.P18335510200018196732

/-!
# A259587: Numbers k such that [r[s*k]] - [s[r*k]] = 2, where r = sqrt(2), s=sqrt(3), and [ ] = floor.

The programs for A259587, there is no canonical definition to state claims against.
-/

/-! ## A259587.P14827971693788319487

`A259726(A051038(n+1)^A008835(n+1))`
-/

namespace A259587.P14827971693788319487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259726 (SequenceMachineLib.roundAway ((A051038 (n + 1) : ℚ) ^ (A008835 (n + 1) : ℤ))).toNat

end

end A259587.P14827971693788319487

/-!
# A259588: Denominators of the other-side convergents to e.

The programs for A259588, there is no canonical definition to state claims against.
-/

/-! ## A259588.P7868517719039419348

`A113874(n+1)+A007677(n)`
-/

namespace A259588.P7868517719039419348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113874 (n + 1) + A007677 n

end

end A259588.P7868517719039419348

/-! ## A259588.P9565106400946521386

`A113874(n+2)+A113874(n+1)`
-/

namespace A259588.P9565106400946521386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113874 (n + 2) + A113874 (n + 1)

end

end A259588.P9565106400946521386

/-! ## A259588.P11202929339144687187

`A062276(A259589(n))`
-/

namespace A259588.P11202929339144687187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062276 (A259589 n).toNat

end

end A259588.P11202929339144687187

/-!
# A259589: Numerators of the other-side convergents to e.

The programs for A259589, there is no canonical definition to state claims against.
-/

/-! ## A259589.P15380479341659236485

`round(e*A259588(n))`
-/

namespace A259589.P15380479341659236485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.exp 1 * (A259588 n : ℝ))

end

end A259589.P15380479341659236485

/-! ## A259589.P9613923435133682050

`A113873(n+1)+A007676(n)`
-/

namespace A259589.P9613923435133682050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113873 (n + 1) + A007676 n

end

end A259589.P9613923435133682050

/-! ## A259589.P14340060578682336873

`A113873(n+2)+A113873(n+1)`
-/

namespace A259589.P14340060578682336873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113873 (n + 2) + A113873 (n + 1)

end

end A259589.P14340060578682336873

/-!
# A259590: Denominators of the other-side convergents to Pi.

The programs for A259590, there is no canonical definition to state claims against.
-/

/-! ## A259590.P18291771968555412763

`A097546(∑[A001203(n)]+2)`
-/

namespace A259590.P18291771968555412763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097546 (∑ j ∈ Finset.range (n + 1), f1 j + 2).toNat

end

end A259590.P18291771968555412763

/-! ## A259590.P15548210495137821102

`A002486(n+1)+record[A002486(n)]`
-/

namespace A259590.P15548210495137821102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002486 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259590.P15548210495137821102

/-! ## A259590.P6890584867732942673

`A002486(n+1)+A002486(n+2)`
-/

namespace A259590.P6890584867732942673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002486 (n + 1) + A002486 (n + 2)

end

end A259590.P6890584867732942673

/-! ## A259590.P4866030045073107484

`round((A046947(n+1)+A046947(n))/π)`
-/

namespace A259590.P4866030045073107484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A046947 (n + 1) + A046947 n : ℝ) / Real.pi)

end

end A259590.P4866030045073107484

/-!
# A259592: Denominators of the other-side convergents to sqrt(3).

The programs for A259592, the canonical program `A259592.P966930489864251433` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259592 has offset 0).

The definition of A259592 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259592.P14167032384527133948

`ogf((1+2x-x^3)/(1-4x^2+x^4))`
-/

namespace A259592.P14167032384527133948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, -1] [1, 0, -4, 0, 1] n

end

end A259592.P14167032384527133948

namespace A259592

/-- `ogf((1+2x-x^3)/(1-4x^2+x^4))` -/
def P14167032384527133948.Spec : Prop :=
  ∀ n, P14167032384527133948.a n = A259592 n

/-- Found by the tactic `generating_function`. -/
theorem P14167032384527133948.correct : P14167032384527133948.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259592, Nat.add_sub_cancel, A259592.P14167032384527133948.a, A259592.P966930489864251433.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259592

/-! ## A259592.P966930489864251433

`4*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259592

/-- `4*a(n-2)-a(n-4)` -/
def P966930489864251433.Spec : Prop :=
  ∀ n, P966930489864251433.a n = A259592 n

theorem P966930489864251433.correct : P966930489864251433.Spec := by
  intro n
  simp only [A259592]

end A259592

/-! ## A259592.P1393877577167145915

`∑[a(n-2)+lcm(2, a(n-1))]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A259592.P1393877577167145915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  f1 (n - 2) + Nat.lcm 2 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259592.P1393877577167145915

namespace A259592

/-- `∑[a(n-2)+lcm(2, a(n-1))]` -/
def P1393877577167145915.Spec : Prop :=
  ∀ n, (P1393877577167145915.a n : ℤ) = A259592 n

end A259592

/-! ## A259592.P3278074223984203662

`∑[A048788(n)]+1`
-/

namespace A259592.P3278074223984203662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048788 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A259592.P3278074223984203662

namespace A259592

/-- `∑[A048788(n)]+1` -/
def P3278074223984203662.Spec : Prop :=
  ∀ n, P3278074223984203662.a n = A259592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3278074223984203662.correct : P3278074223984203662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259592] [A259592.P3278074223984203662.f1, A259592.P3278074223984203662.a, A259592.P966930489864251433.a] [A048788, A048788.P6090502968987335348.a]

end A259592

/-! ## A259592.P4331663319786086164

`A140827(A001651(n+1))`
-/

namespace A259592.P4331663319786086164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140827 (A001651 (n + 1)).toNat

end

end A259592.P4331663319786086164

namespace A259592

/-- `A140827(A001651(n+1))` -/
def P4331663319786086164.Spec : Prop :=
  ∀ n, P4331663319786086164.a n = A259592 n

end A259592

/-! ## A259592.P7458028050106627638

`A249578(A032766(n+2))`
-/

namespace A259592.P7458028050106627638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249578 (A032766 (n + 2)).toNat

end

end A259592.P7458028050106627638

namespace A259592

/-- `A249578(A032766(n+2))` -/
def P7458028050106627638.Spec : Prop :=
  ∀ n, P7458028050106627638.a n = A259592 n

end A259592

/-! ## A259592.P13119387878200776735

`∑[A254308(A032766(n))]+1`
-/

namespace A259592.P13119387878200776735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254308 (A032766 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A259592.P13119387878200776735

namespace A259592

/-- `∑[A254308(A032766(n))]+1` -/
def P13119387878200776735.Spec : Prop :=
  ∀ n, P13119387878200776735.a n = A259592 n

end A259592

/-! ## A259592.P12779928152039103718

`A002530(n+1)+A002530(n)`
-/

namespace A259592.P12779928152039103718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 (n + 1) + A002530 n

end

end A259592.P12779928152039103718

namespace A259592

/-- `A002530(n+1)+A002530(n)` -/
def P12779928152039103718.Spec : Prop :=
  ∀ n, P12779928152039103718.a n = A259592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12779928152039103718.correct : P12779928152039103718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259592] [A259592.P12779928152039103718.a, A259592.P966930489864251433.a] [A002530, A002530.P2191391178083288675.a]

end A259592

/-! ## A259592.P6408951673457005016

`Δ[A002531(n)]+Δ[A048788(n)]`
-/

namespace A259592.P6408951673457005016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048788 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (f2 (n + 1) - f2 n)

end

end A259592.P6408951673457005016

namespace A259592

/-- `Δ[A002531(n)]+Δ[A048788(n)]` -/
def P6408951673457005016.Spec : Prop :=
  ∀ n, P6408951673457005016.a n = A259592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6408951673457005016.correct : P6408951673457005016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259592] [A259592.P6408951673457005016.f1, A259592.P6408951673457005016.f2, A259592.P6408951673457005016.a, A259592.P966930489864251433.a] [A002531, A002531.P4762918667796212619.a, A048788, A048788.P6090502968987335348.a]

end A259592

/-! ## A259592.P1907764146613115276

`A082630(n+1)+A005246(n)-A005246(n+1)`
-/

namespace A259592.P1907764146613115276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082630 (n + 1) + (A005246 n - A005246 (n + 1))

end

end A259592.P1907764146613115276

namespace A259592

/-- `A082630(n+1)+A005246(n)-A005246(n+1)` -/
def P1907764146613115276.Spec : Prop :=
  ∀ n, P1907764146613115276.a n = A259592 n

end A259592

/-! ## A259592.P1569253945520150624

`Δ[ogf((1+2x)/(1-4x^2+x^4))]`
-/

namespace A259592.P1569253945520150624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, 0, -4, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259592.P1569253945520150624

namespace A259592

/-- `Δ[ogf((1+2x)/(1-4x^2+x^4))]` -/
def P1569253945520150624.Spec : Prop :=
  ∀ n, P1569253945520150624.a n = A259592 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1569253945520150624.correct : P1569253945520150624.Spec := by
  sequence_tactic Tactics.keepers_merged [A259592] [A259592.P1569253945520150624.f1, A259592.P1569253945520150624.a, A259592.P966930489864251433.a] []

end A259592

/-! ## A259592.P3667042258195171863

`∪[A001075(n), A010905(n)]`
-/

namespace A259592.P3667042258195171863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010905 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A259592.P3667042258195171863

namespace A259592

/-- `∪[A001075(n), A010905(n)]` -/
def P3667042258195171863.Spec : Prop :=
  ∀ n, (P3667042258195171863.a n : ℤ) = A259592 n

end A259592

/-! ## A259592.P9504565002090028962

`Δ[A048788(n)+A002531(n)]`
-/

namespace A259592.P9504565002090028962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048788 n + A002531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259592.P9504565002090028962

namespace A259592

/-- `Δ[A048788(n)+A002531(n)]` -/
def P9504565002090028962.Spec : Prop :=
  ∀ n, P9504565002090028962.a n = A259592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9504565002090028962.correct : P9504565002090028962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259592] [A259592.P9504565002090028962.f1, A259592.P9504565002090028962.a, A259592.P966930489864251433.a] [A002531, A002531.P4762918667796212619.a, A048788, A048788.P6090502968987335348.a]

end A259592

/-! ## A259592.P7755143590607353176

`A131887(n+1)-A259593(n)`
-/

namespace A259592.P7755143590607353176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131887 (n + 1) - A259593 n

end

end A259592.P7755143590607353176

namespace A259592

/-- `A131887(n+1)-A259593(n)` -/
def P7755143590607353176.Spec : Prop :=
  ∀ n, P7755143590607353176.a n = A259592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7755143590607353176.correct : P7755143590607353176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259592] [A259592.P7755143590607353176.a, A259592.P966930489864251433.a] [A131887, A131887.P11176177337889928741.a, A259593, A259593.P18165950714788455209.a]

end A259592

/-! ## A259592.P14602415729657848157

`Δ[A237250(n+1)-A005246(n)]`
-/

namespace A259592.P14602415729657848157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237250 (n + 1) - A005246 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259592.P14602415729657848157

namespace A259592

/-- `Δ[A237250(n+1)-A005246(n)]` -/
def P14602415729657848157.Spec : Prop :=
  ∀ n, P14602415729657848157.a n = A259592 n

end A259592

/-! ## A259592.P13263848784833546593

`A272073(n+3)+A005246(n)-A143643(n+2)`
-/

namespace A259592.P13263848784833546593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272073 (n + 3) + (A005246 n - A143643 (n + 2))

end

end A259592.P13263848784833546593

namespace A259592

/-- `A272073(n+3)+A005246(n)-A143643(n+2)` -/
def P13263848784833546593.Spec : Prop :=
  ∀ n, P13263848784833546593.a n = A259592 n

end A259592

/-! ## A259592.P10685856896235172089

`∑[A001353(n)/A002531(n)]+1`
-/

namespace A259592.P10685856896235172089
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001353 n : ℚ) / (A002531 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A259592.P10685856896235172089

namespace A259592

/-- `∑[A001353(n)/A002531(n)]+1` -/
def P10685856896235172089.Spec : Prop :=
  ∀ n, P10685856896235172089.a n = (A259592 n : ℚ)

end A259592

/-!
# A259593: Numerators of the other-side convergents to sqrt(3).

The programs for A259593, the canonical program `A259593.P18165950714788455209` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259593 has offset 0).

The definition of A259593 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259593.P18337125395033721822

`ogf((2+3x-x^2)/(1-4x^2+x^4))`
-/

namespace A259593.P18337125395033721822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, -1] [1, 0, -4, 0, 1] n

end

end A259593.P18337125395033721822

namespace A259593

/-- `ogf((2+3x-x^2)/(1-4x^2+x^4))` -/
def P18337125395033721822.Spec : Prop :=
  ∀ n, P18337125395033721822.a n = A259593 n

/-- Found by the tactic `generating_function`. -/
theorem P18337125395033721822.correct : P18337125395033721822.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259593, Nat.add_sub_cancel, A259593.P18337125395033721822.a, A259593.P18165950714788455209.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259593

/-! ## A259593.P18165950714788455209

`4*a(n-2)-a(n-4)` with `a(0)=2, a(1)=3, a(2)=7, a(3)=12`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259593

/-- `4*a(n-2)-a(n-4)` -/
def P18165950714788455209.Spec : Prop :=
  ∀ n, P18165950714788455209.a n = A259593 n

theorem P18165950714788455209.correct : P18165950714788455209.Spec := by
  intro n
  simp only [A259593]

end A259593

/-! ## A259593.P10887293954793605681

`∑[lcm(2, a(n-1))+a(n-2)]` with `a(0)=2, a(1)=1`
-/

namespace A259593.P10887293954793605681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  Nat.lcm 2 (f1 (n - 1)) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259593.P10887293954793605681

namespace A259593

/-- `∑[lcm(2, a(n-1))+a(n-2)]` -/
def P10887293954793605681.Spec : Prop :=
  ∀ n, (P10887293954793605681.a n : ℤ) = A259593 n

end A259593

/-! ## A259593.P1023584163645310784

`∑[A321119(n)/2]`
-/

namespace A259593.P1023584163645310784
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321119 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259593.P1023584163645310784

namespace A259593

/-- `∑[A321119(n)/2]` -/
def P1023584163645310784.Spec : Prop :=
  ∀ n, P1023584163645310784.a n = (A259593 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1023584163645310784.correct : P1023584163645310784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259593] [A259593.P1023584163645310784.f1, A259593.P1023584163645310784.a, A259593.P18165950714788455209.a] [A321119, A321119.P4966666294206585193.a]

end A259593

/-! ## A259593.P2468328835556491888

`A143642(comp[3*n]+1)`
-/

namespace A259593.P2468328835556491888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143642 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A259593.P2468328835556491888

namespace A259593

/-- `A143642(comp[3*n]+1)` -/
def P2468328835556491888.Spec : Prop :=
  ∀ n, P2468328835556491888.a n = A259593 n

end A259593

/-! ## A259593.P11402638201736794123

`A249578(3+comp[3*n])`
-/

namespace A259593.P11402638201736794123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249578 (3 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A259593.P11402638201736794123

namespace A259593

/-- `A249578(3+comp[3*n])` -/
def P11402638201736794123.Spec : Prop :=
  ∀ n, P11402638201736794123.a n = A259593 n

end A259593

/-! ## A259593.P16296720438132353784

`A002531(n+1)+A002531(n)`
-/

namespace A259593.P16296720438132353784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (n + 1) + A002531 n

end

end A259593.P16296720438132353784

namespace A259593

/-- `A002531(n+1)+A002531(n)` -/
def P16296720438132353784.Spec : Prop :=
  ∀ n, P16296720438132353784.a n = A259593 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16296720438132353784.correct : P16296720438132353784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259593] [A259593.P16296720438132353784.a, A259593.P18165950714788455209.a] [A002531, A002531.P4762918667796212619.a]

end A259593

/-! ## A259593.P8682862182792624130

`A131887(n+1)-A259592(n)`
-/

namespace A259593.P8682862182792624130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131887 (n + 1) - A259592 n

end

end A259593.P8682862182792624130

namespace A259593

/-- `A131887(n+1)-A259592(n)` -/
def P8682862182792624130.Spec : Prop :=
  ∀ n, P8682862182792624130.a n = A259593 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8682862182792624130.correct : P8682862182792624130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259593] [A259593.P8682862182792624130.a, A259593.P18165950714788455209.a] [A131887, A131887.P11176177337889928741.a, A259592, A259592.P966930489864251433.a]

end A259593

/-! ## A259593.P10254858715596558690

`A237250(n+1)+Δ[2*A005246(n)]`
-/

namespace A259593.P10254858715596558690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005246 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237250 (n + 1) + (f1 (n + 1) - f1 n)

end

end A259593.P10254858715596558690

namespace A259593

/-- `A237250(n+1)+Δ[2*A005246(n)]` -/
def P10254858715596558690.Spec : Prop :=
  ∀ n, P10254858715596558690.a n = A259593 n

end A259593

/-! ## A259593.P11393150938424819059

`∪[A143643(2*(n+1))-A143643(2*n+1), A143643(2*(n+1))]`
-/

namespace A259593.P11393150938424819059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143643 (2 * (n + 1)) - A143643 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143643 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A259593.P11393150938424819059

namespace A259593

/-- `∪[A143643(2*(n+1))-A143643(2*n+1), A143643(2*(n+1))]` -/
def P11393150938424819059.Spec : Prop :=
  ∀ n, (P11393150938424819059.a n : ℤ) = A259593 n

end A259593

/-!
# A259594: Denominators of the other-side convergents to sqrt(6).

The programs for A259594, the canonical program `A259594.P8555540854247109066` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259594 has offset 0).

The definition of A259594 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259594.P3075243254001531835

`ogf((1+3x+x^2-x^3)/(1-10x^2+x^4))`
-/

namespace A259594.P3075243254001531835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 1, -1] [1, 0, -10, 0, 1] n

end

end A259594.P3075243254001531835

namespace A259594

/-- `ogf((1+3x+x^2-x^3)/(1-10x^2+x^4))` -/
def P3075243254001531835.Spec : Prop :=
  ∀ n, P3075243254001531835.a n = A259594 n

/-- Found by the tactic `generating_function`. -/
theorem P3075243254001531835.correct : P3075243254001531835.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259594, Nat.add_sub_cancel, A259594.P3075243254001531835.a, A259594.P8555540854247109066.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259594

/-! ## A259594.P8555540854247109066

`10*a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=11, a(3)=29`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259594

/-- `10*a(n-2)-a(n-4)` -/
def P8555540854247109066.Spec : Prop :=
  ∀ n, P8555540854247109066.a n = A259594 n

theorem P8555540854247109066.correct : P8555540854247109066.Spec := by
  intro n
  simp only [A259594]

end A259594

/-! ## A259594.P7833635219621180313

`A041006(n)-Δ[A077288(n)]`
-/

namespace A259594.P7833635219621180313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077288 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041006 n - (f1 (n + 1) - f1 n)

end

end A259594.P7833635219621180313

namespace A259594

/-- `A041006(n)-Δ[A077288(n)]` -/
def P7833635219621180313.Spec : Prop :=
  ∀ n, P7833635219621180313.a n = A259594 n

end A259594

/-! ## A259594.P18150112596296986302

`A041006(n)-Δ[A181442(n)]`
-/

namespace A259594.P18150112596296986302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041006 n - (f1 (n + 1) - f1 n)

end

end A259594.P18150112596296986302

namespace A259594

/-- `A041006(n)-Δ[A181442(n)]` -/
def P18150112596296986302.Spec : Prop :=
  ∀ n, P18150112596296986302.a n = A259594 n

end A259594

/-! ## A259594.P2803484353927282364

`2*A129445(n+1)-A080872(n)`
-/

namespace A259594.P2803484353927282364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129445 (n + 1) - A080872 n

end

end A259594.P2803484353927282364

namespace A259594

/-- `2*A129445(n+1)-A080872(n)` -/
def P2803484353927282364.Spec : Prop :=
  ∀ n, P2803484353927282364.a n = A259594 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2803484353927282364.correct : P2803484353927282364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259594] [A259594.P2803484353927282364.a, A259594.P8555540854247109066.a] [A080872, A080872.P4709834132088589509.a, A129445, A129445.P7630243299878493607.a]

end A259594

/-! ## A259594.P5070442201052041459

`A041007(n)+A142238(n)-A142239(n)`
-/

namespace A259594.P5070442201052041459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041007 n + (A142238 n - A142239 n)

end

end A259594.P5070442201052041459

namespace A259594

/-- `A041007(n)+A142238(n)-A142239(n)` -/
def P5070442201052041459.Spec : Prop :=
  ∀ n, P5070442201052041459.a n = A259594 n

end A259594

/-! ## A259594.P13289316206308302204

`A080806(n+1)+A080872(A109613(n))-A080872(n)`
-/

namespace A259594.P13289316206308302204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080806 (n + 1) + (A080872 (A109613 n).toNat - A080872 n)

end

end A259594.P13289316206308302204

namespace A259594

/-- `A080806(n+1)+A080872(A109613(n))-A080872(n)` -/
def P13289316206308302204.Spec : Prop :=
  ∀ n, P13289316206308302204.a n = A259594 n

end A259594

/-! ## A259594.P12523146774434232997

`∪[A152448(2*n+1), A140780(n)]`
-/

namespace A259594.P12523146774434232997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152448 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140780 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A259594.P12523146774434232997

namespace A259594

/-- `∪[A152448(2*n+1), A140780(n)]` -/
def P12523146774434232997.Spec : Prop :=
  ∀ n, (P12523146774434232997.a n : ℤ) = A259594 n

end A259594

/-! ## A259594.P3309465396951816206

`A041006(n)-Δ[A080806(n+1)/2]`
-/

namespace A259594.P3309465396951816206
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080806 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041006 n : ℚ) - (f1 (n + 1) - f1 n)

end

end A259594.P3309465396951816206

namespace A259594

/-- `A041006(n)-Δ[A080806(n+1)/2]` -/
def P3309465396951816206.Spec : Prop :=
  ∀ n, P3309465396951816206.a n = (A259594 n : ℚ)

end A259594

/-! ## A259594.P5844822246318240229

`∪[A080874(2*n), A140781(n+1)-A080874(2*n+1)]`
-/

namespace A259594.P5844822246318240229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080874 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140781 (n + 1) - A080874 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A259594.P5844822246318240229

namespace A259594

/-- `∪[A080874(2*n), A140781(n+1)-A080874(2*n+1)]` -/
def P5844822246318240229.Spec : Prop :=
  ∀ n, (P5844822246318240229.a n : ℤ) = A259594 n

end A259594

/-! ## A259594.P14440673742346384456

`Δ[A077288(n)²]%A041038(n)`
-/

namespace A259594.P14440673742346384456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077288 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A041038 n)

end

end A259594.P14440673742346384456

namespace A259594

/-- `Δ[A077288(n)²]%A041038(n)` -/
def P14440673742346384456.Spec : Prop :=
  ∀ n, P14440673742346384456.a n = A259594 n

end A259594

/-!
# A259595: Numerators of the other-side convergents to sqrt(6).

The programs for A259595, the canonical program `A259595.P15505689949346880306` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259595 has offset 0).

The definition of A259595 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259595.P6269212391553210090

`ogf((3+7x-3x^2+x^3)/(1-10x^2+x^4))`
-/

namespace A259595.P6269212391553210090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 7, -3, 1] [1, 0, -10, 0, 1] n

end

end A259595.P6269212391553210090

namespace A259595

/-- `ogf((3+7x-3x^2+x^3)/(1-10x^2+x^4))` -/
def P6269212391553210090.Spec : Prop :=
  ∀ n, P6269212391553210090.a n = A259595 n

/-- Found by the tactic `generating_function`. -/
theorem P6269212391553210090.correct : P6269212391553210090.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259595, Nat.add_sub_cancel, A259595.P6269212391553210090.a, A259595.P15505689949346880306.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259595

/-! ## A259595.P15505689949346880306

`10*a(n-2)-a(n-4)` with `a(0)=3, a(1)=7, a(2)=27, a(3)=71`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259595

/-- `10*a(n-2)-a(n-4)` -/
def P15505689949346880306.Spec : Prop :=
  ∀ n, P15505689949346880306.a n = A259595 n

theorem P15505689949346880306.correct : P15505689949346880306.Spec := by
  intro n
  simp only [A259595]

end A259595

/-! ## A259595.P17342676364524249181

`A041006(n)+abs(A216073(n+1)-A041006(n))`
-/

namespace A259595.P17342676364524249181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041006 n + |A216073 (n + 1) - A041006 n|

end

end A259595.P17342676364524249181

namespace A259595

/-- `A041006(n)+abs(A216073(n+1)-A041006(n))` -/
def P17342676364524249181.Spec : Prop :=
  ∀ n, P17342676364524249181.a n = A259595 n

end A259595

/-! ## A259595.P6856824497465119454

`Δ[A041006(n)]%(2*A041006(n))`
-/

namespace A259595.P6856824497465119454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (2 * A041006 n)

end

end A259595.P6856824497465119454

namespace A259595

/-- `Δ[A041006(n)]%(2*A041006(n))` -/
def P6856824497465119454.Spec : Prop :=
  ∀ n, P6856824497465119454.a n = A259595 n

end A259595

/-! ## A259595.P12007855980847958416

`abs(Δ[A216073(n+1)-A041006(n)])`
-/

namespace A259595.P12007855980847958416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216073 (n + 1) - A041006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A259595.P12007855980847958416

namespace A259595

/-- `abs(Δ[A216073(n+1)-A041006(n)])` -/
def P12007855980847958416.Spec : Prop :=
  ∀ n, P12007855980847958416.a n = A259595 n

end A259595

/-! ## A259595.P3258639985534395247

`A041006(n)+A041006(n+1)%A041006(n)`
-/

namespace A259595.P3258639985534395247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041006 n + Int.tmod (A041006 (n + 1)) (A041006 n)

end

end A259595.P3258639985534395247

namespace A259595

/-- `A041006(n)+A041006(n+1)%A041006(n)` -/
def P3258639985534395247.Spec : Prop :=
  ∀ n, P3258639985534395247.a n = A259595 n

end A259595

/-! ## A259595.P7806477101694408526

`Δ[A216073(n+1)-A041006(n)]*A033999(n)`
-/

namespace A259595.P7806477101694408526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216073 (n + 1) - A041006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A033999 n

end

end A259595.P7806477101694408526

namespace A259595

/-- `Δ[A216073(n+1)-A041006(n)]*A033999(n)` -/
def P7806477101694408526.Spec : Prop :=
  ∀ n, P7806477101694408526.a n = A259595 n

end A259595

/-!
# A259596: Denominators of the other-side convergents to sqrt(7).

The programs for A259596, the canonical program `A259596.P18009743427137267811` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259596 has offset 0).

The definition of A259596 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259596.P18009743427137267811

`16*a(n-4)-a(n-8)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5, a(4)=17, a(5)=31, a(6)=48, a(7)=79`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259596

/-- `16*a(n-4)-a(n-8)` -/
def P18009743427137267811.Spec : Prop :=
  ∀ n, P18009743427137267811.a n = A259596 n

theorem P18009743427137267811.correct : P18009743427137267811.Spec := by
  intro n
  simp only [A259596]

end A259596

/-! ## A259596.P5802556712521879413

`ogf((1+2x+3x^2+5x^3+x^4-x^5-x^7)/(1-16x^4+x^8))`
-/

namespace A259596.P5802556712521879413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 5, 1, -1, 0, -1] [1, 0, 0, 0, -16, 0, 0, 0, 1] n

end

end A259596.P5802556712521879413

namespace A259596

/-- `ogf((1+2x+3x^2+5x^3+x^4-x^5-x^7)/(1-16x^4+x^8))` -/
def P5802556712521879413.Spec : Prop :=
  ∀ n, P5802556712521879413.a n = A259596 n

/-- Found by the tactic `generating_function`. -/
theorem P5802556712521879413.correct : P5802556712521879413.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259596, Nat.add_sub_cancel, A259596.P5802556712521879413.a, A259596.P18009743427137267811.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259596

/-! ## A259596.P18092648034003243979

`round(A259597(n)/sqrt(7))`
-/

namespace A259596.P18092648034003243979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A259597 n : ℝ) / Real.sqrt (7 : ℝ))

end

end A259596.P18092648034003243979

namespace A259596

/-- `round(A259597(n)/sqrt(7))` -/
def P18092648034003243979.Spec : Prop :=
  ∀ n, P18092648034003243979.a n = A259596 n

end A259596

/-! ## A259596.P6448061333959863804

`Δ[A041009(n+4)]%A041009(n+2)`
-/

namespace A259596.P6448061333959863804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041009 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A041009 (n + 2))

end

end A259596.P6448061333959863804

namespace A259596

/-- `Δ[A041009(n+4)]%A041009(n+2)` -/
def P6448061333959863804.Spec : Prop :=
  ∀ n, P6448061333959863804.a n = A259596 n

end A259596

/-!
# A259597: Numerators of the other-side convergents to sqrt(7).

The programs for A259597, the canonical program `A259597.P17795464748085021583` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259597 has offset 0).

The definition of A259597 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259597.P17795464748085021583

`16*a(n-4)-a(n-8)` with `a(0)=3, a(1)=5, a(2)=8, a(3)=13, a(4)=45, a(5)=82, a(6)=127, a(7)=209`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259597

/-- `16*a(n-4)-a(n-8)` -/
def P17795464748085021583.Spec : Prop :=
  ∀ n, P17795464748085021583.a n = A259597 n

theorem P17795464748085021583.correct : P17795464748085021583.Spec := by
  intro n
  simp only [A259597]

end A259597

/-! ## A259597.P1612560451193686181

`ogf((3+5x+8x^2+13x^3-3x^4+2x^5-x^6+x^7)/(1-16x^4+x^8))`
-/

namespace A259597.P1612560451193686181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 5, 8, 13, -3, 2, -1, 1] [1, 0, 0, 0, -16, 0, 0, 0, 1] n

end

end A259597.P1612560451193686181

namespace A259597

/-- `ogf((3+5x+8x^2+13x^3-3x^4+2x^5-x^6+x^7)/(1-16x^4+x^8))` -/
def P1612560451193686181.Spec : Prop :=
  ∀ n, P1612560451193686181.a n = A259597 n

/-- Found by the tactic `generating_function`. -/
theorem P1612560451193686181.correct : P1612560451193686181.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259597, Nat.add_sub_cancel, A259597.P1612560451193686181.a, A259597.P17795464748085021583.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259597

/-! ## A259597.P9143039773703481646

`round(sqrt(7)*A259596(n))`
-/

namespace A259597.P9143039773703481646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (7 : ℝ) * (A259596 n : ℝ))

end

end A259597.P9143039773703481646

namespace A259597

/-- `round(sqrt(7)*A259596(n))` -/
def P9143039773703481646.Spec : Prop :=
  ∀ n, P9143039773703481646.a n = A259597 n

end A259597

/-! ## A259597.P15027287867650722752

`A041008(n)+Δ[A041008(n)]%A041008(n)`
-/

namespace A259597.P15027287867650722752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041008 n + Int.tmod (f1 (n + 1) - f1 n) (A041008 n)

end

end A259597.P15027287867650722752

namespace A259597

/-- `A041008(n)+Δ[A041008(n)]%A041008(n)` -/
def P15027287867650722752.Spec : Prop :=
  ∀ n, P15027287867650722752.a n = A259597 n

end A259597

/-! ## A259597.P10648115877411489880

`A041008(n)+A041008(n+1)%A041008(n)`
-/

namespace A259597.P10648115877411489880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041008 n + Int.tmod (A041008 (n + 1)) (A041008 n)

end

end A259597.P10648115877411489880

namespace A259597

/-- `A041008(n)+A041008(n+1)%A041008(n)` -/
def P10648115877411489880.Spec : Prop :=
  ∀ n, P10648115877411489880.a n = A259597 n

end A259597

/-!
# A259598: Number of representations of n as u(h) + v(k), where u = A000201 (lower Wythoff numbers), v = A001950 (upper Wythoff numbers), h>=1, k>=1.

The programs for A259598, there is no canonical definition to state claims against.
-/

/-! ## A259598.P17043126842377690945

`A295540(1+n)-1`
-/

namespace A259598.P17043126842377690945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295540 (1 + n) - 1

end

end A259598.P17043126842377690945

/-! ## A259598.P13273305716873100756

`A002837(A295540(1+n))`
-/

namespace A259598.P13273305716873100756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (A295540 (1 + n)).toNat

end

end A259598.P13273305716873100756

/-! ## A259598.P16098946254221952336

`A061399(A056354(n))`
-/

namespace A259598.P16098946254221952336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061399 (A056354 n).toNat

end

end A259598.P16098946254221952336

/-! ## A259598.P10733454002300290612

`A098861(A043318(n+2))`
-/

namespace A259598.P10733454002300290612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098861 (A043318 (n + 2)).toNat

end

end A259598.P10733454002300290612

/-!
# A259599: Infinite palindromic word (a(1),a(2),a(3),...) with initial word w(1) = (1,0,1) and midword sequence (a(n)); see Comments.

The programs for A259599, the canonical program `A259599.P6741228130997650559` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259599 has offset 1).

The definition of A259599 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259599.P1519262352850886329

`1-A260446(n+1)`
-/

namespace A259599.P1519262352850886329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A260446 (n + 1)

end

end A259599.P1519262352850886329

namespace A259599

/-- `1-A260446(n+1)` -/
def P1519262352850886329.Spec : Prop :=
  ∀ n, P1519262352850886329.a n = A259599 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1519262352850886329.correct : P1519262352850886329.Spec := by
  intro n
  simp only [A259599, Nat.add_sub_cancel, A259599.P1519262352850886329.a, A259599.P6741228130997650559.a, A059134, A059134.P7492857375227380560.a, A260446, A260446.P5459841377965521735.a, A377874, A377874.P7069178578801249354.a, A369001, A369001.P2904300838152435751.a, A059841, A059841.P7264174615531153985.a, A083345, A083345.P17056663291398447745.a, A342001, A342001.P4805983025243635594.a, A369008, A369008.P206606723966136315.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259599

/-! ## A259599.P9666575488385900013

`a(abs(2-val(n+1, 2)))` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A259599.P9666575488385900013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  a |2 - (SequenceMachineLib.valuation (n + 1) 2 : ℤ)|.toNat

end

end A259599.P9666575488385900013

namespace A259599

/-- `a(abs(2-val(n+1, 2)))` -/
def P9666575488385900013.Spec : Prop :=
  ∀ n, (P9666575488385900013.a n : ℤ) = A259599 (n + 1)

end A259599

/-! ## A259599.P6947783372274482787

`A260449(1+n)%2`
-/

namespace A259599.P6947783372274482787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A260449 (1 + n)) 2

end

end A259599.P6947783372274482787

namespace A259599

/-- `A260449(1+n)%2` -/
def P6947783372274482787.Spec : Prop :=
  ∀ n, P6947783372274482787.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P9612764864736804341

`A260454(n+1)%2`
-/

namespace A259599.P9612764864736804341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A260454 (n + 1)) 2

end

end A259599.P9612764864736804341

namespace A259599

/-- `A260454(n+1)%2` -/
def P9612764864736804341.Spec : Prop :=
  ∀ n, P9612764864736804341.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P17757194003783600391

`7%A260452(n+1)`
-/

namespace A259599.P17757194003783600391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 7 (A260452 (n + 1))

end

end A259599.P17757194003783600391

namespace A259599

/-- `7%A260452(n+1)` -/
def P17757194003783600391.Spec : Prop :=
  ∀ n, P17757194003783600391.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P13777954433599587780

`floor(log2(A260453(n+1)))`
-/

namespace A259599.P13777954433599587780
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A260453 (n + 1)).toNat

end

end A259599.P13777954433599587780

namespace A259599

/-- `floor(log2(A260453(n+1)))` -/
def P13777954433599587780.Spec : Prop :=
  ∀ n, (P13777954433599587780.a n : ℤ) = A259599 (n + 1)

end A259599

/-! ## A259599.P4501021989230952936

`Δ[fp[A260401(n+1)]]`
-/

namespace A259599.P4501021989230952936
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260401 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A259599.P4501021989230952936

namespace A259599

/-- `Δ[fp[A260401(n+1)]]` -/
def P4501021989230952936.Spec : Prop :=
  ∀ n, P4501021989230952936.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P18190671686637932912

`round(1/A260450(n+1))`
-/

namespace A259599.P18190671686637932912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A260450 (n + 1) : ℚ))

end

end A259599.P18190671686637932912

namespace A259599

/-- `round(1/A260450(n+1))` -/
def P18190671686637932912.Spec : Prop :=
  ∀ n, P18190671686637932912.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P6741228130997650559

`1-A377874(A059134(n)²)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A259599

/-- `1-A377874(A059134(n)²)` -/
def P6741228130997650559.Spec : Prop :=
  ∀ n, P6741228130997650559.a n = A259599 (n + 1)

theorem P6741228130997650559.correct : P6741228130997650559.Spec := by
  intro n
  simp only [A259599, Nat.add_sub_cancel]

end A259599

/-! ## A259599.P1425703234383523096

`A085026(n)%A260453(n+1)`
-/

namespace A259599.P1425703234383523096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A085026 n) (A260453 (n + 1))

end

end A259599.P1425703234383523096

namespace A259599

/-- `A085026(n)%A260453(n+1)` -/
def P1425703234383523096.Spec : Prop :=
  ∀ n, P1425703234383523096.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P2022946762166761058

`and(A008379(n), A260449(n+1))`
-/

namespace A259599.P2022946762166761058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008379 n) (A260449 (n + 1))

end

end A259599.P2022946762166761058

namespace A259599

/-- `and(A008379(n), A260449(n+1))` -/
def P2022946762166761058.Spec : Prop :=
  ∀ n, P2022946762166761058.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P12488683574132330385

`and(A008379(n), A260454(n+1))`
-/

namespace A259599.P12488683574132330385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008379 n) (A260454 (n + 1))

end

end A259599.P12488683574132330385

namespace A259599

/-- `and(A008379(n), A260454(n+1))` -/
def P12488683574132330385.Spec : Prop :=
  ∀ n, P12488683574132330385.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P16893525979447694475

`and(A016760(n), A260449(n+1))`
-/

namespace A259599.P16893525979447694475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016760 n) (A260449 (n + 1))

end

end A259599.P16893525979447694475

namespace A259599

/-- `and(A016760(n), A260449(n+1))` -/
def P16893525979447694475.Spec : Prop :=
  ∀ n, P16893525979447694475.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P1639675995164399311

`and(A016760(n), A260454(n+1))`
-/

namespace A259599.P1639675995164399311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016760 n) (A260454 (n + 1))

end

end A259599.P1639675995164399311

namespace A259599

/-- `and(A016760(n), A260454(n+1))` -/
def P1639675995164399311.Spec : Prop :=
  ∀ n, P1639675995164399311.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P14569245395081144725

`and(A016819(n), A260449(n+1))`
-/

namespace A259599.P14569245395081144725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016819 n) (A260449 (n + 1))

end

end A259599.P14569245395081144725

namespace A259599

/-- `and(A016819(n), A260449(n+1))` -/
def P14569245395081144725.Spec : Prop :=
  ∀ n, P14569245395081144725.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P3129301906146697000

`and(A016819(n), A260454(n+1))`
-/

namespace A259599.P3129301906146697000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016819 n) (A260454 (n + 1))

end

end A259599.P3129301906146697000

namespace A259599

/-- `and(A016819(n), A260454(n+1))` -/
def P3129301906146697000.Spec : Prop :=
  ∀ n, P3129301906146697000.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P4600706535456435084

`and(A017286(n), A260449(n+1))`
-/

namespace A259599.P4600706535456435084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A017286 n) (A260449 (n + 1))

end

end A259599.P4600706535456435084

namespace A259599

/-- `and(A017286(n), A260449(n+1))` -/
def P4600706535456435084.Spec : Prop :=
  ∀ n, P4600706535456435084.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P4313868543073730875

`and(A017286(n), A260454(n+1))`
-/

namespace A259599.P4313868543073730875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A017286 n) (A260454 (n + 1))

end

end A259599.P4313868543073730875

namespace A259599

/-- `and(A017286(n), A260454(n+1))` -/
def P4313868543073730875.Spec : Prop :=
  ∀ n, P4313868543073730875.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P18140860129976254873

`and(A017310(n), A260449(n+1))`
-/

namespace A259599.P18140860129976254873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A017310 n) (A260449 (n + 1))

end

end A259599.P18140860129976254873

namespace A259599

/-- `and(A017310(n), A260449(n+1))` -/
def P18140860129976254873.Spec : Prop :=
  ∀ n, P18140860129976254873.a n = A259599 (n + 1)

end A259599

/-! ## A259599.P9734990978141474283

`and(A017310(n), A260454(n+1))`
-/

namespace A259599.P9734990978141474283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A017310 n) (A260454 (n + 1))

end

end A259599.P9734990978141474283

namespace A259599

/-- `and(A017310(n), A260454(n+1))` -/
def P9734990978141474283.Spec : Prop :=
  ∀ n, P9734990978141474283.a n = A259599 (n + 1)

end A259599

