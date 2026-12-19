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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
import Seq.B000.C052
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
import Seq.Opaque.C023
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
# A338100: Number of spanning trees in the n X 2 king graph.

The programs for A338100, the canonical program `A338100.P10017891149789872412` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338100 has offset 1).

The definition of A338100 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338100.P2199168518388410907

`ogf((1+4x)/(1-12x))`
-/

namespace A338100.P2199168518388410907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -12] n

end

end A338100.P2199168518388410907

namespace A338100

/-- `ogf((1+4x)/(1-12x))` -/
def P2199168518388410907.Spec : Prop :=
  ∀ n, P2199168518388410907.a n = A338100 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2199168518388410907.correct : P2199168518388410907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A338100, Nat.add_sub_cancel, A338100.P2199168518388410907.a, A338100.P10017891149789872412.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A338100

/-! ## A338100.P10017891149789872412

`12*a(n-1)` with `a(0)=1, a(1)=16`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A338100

/-- `12*a(n-1)` -/
def P10017891149789872412.Spec : Prop :=
  ∀ n, (P10017891149789872412.a n : ℤ) = A338100 (n + 1)

theorem P10017891149789872412.correct : P10017891149789872412.Spec := by
  intro n
  simp only [A338100, Nat.add_sub_cancel]

end A338100

/-! ## A338100.P13592940581558736848

`floor(4/3*12^n)`
-/

namespace A338100.P13592940581558736848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 : ℚ) / 3 * (12 ^ n : ℚ)⌋

end

end A338100.P13592940581558736848

namespace A338100

/-- `floor(4/3*12^n)` -/
def P13592940581558736848.Spec : Prop :=
  ∀ n, P13592940581558736848.a n = A338100 (n + 1)

end A338100

/-! ## A338100.P1542808022004089912

`record[12*T(n-1,k-1)]` with `a(0)=1, a(1)=16, a(2)=3, a(3)=1`
-/

namespace A338100.P1542808022004089912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 16, 3, 1] fun n f1 =>
  12 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338100.P1542808022004089912

namespace A338100

/-- `record[12*T(n-1,k-1)]` -/
def P1542808022004089912.Spec : Prop :=
  ∀ n, (P1542808022004089912.a n : ℤ) = A338100 (n + 1)

end A338100

/-! ## A338100.P15076071708097802191

`abs(∏[-a(n-1)])` with `a(0)=1, a(1)=16, a(2)=12`
-/

namespace A338100.P15076071708097802191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 16, 12] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A338100.P15076071708097802191

namespace A338100

/-- `abs(∏[-a(n-1)])` -/
def P15076071708097802191.Spec : Prop :=
  ∀ n, P15076071708097802191.a n = A338100 (n + 1)

end A338100

/-! ## A338100.P18165756634238039615

`record[and(-3, 2^n)]²*ceil(3^(n-1))`
-/

namespace A338100.P18165756634238039615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2 * ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A338100.P18165756634238039615

namespace A338100

/-- `record[and(-3, 2^n)]²*ceil(3^(n-1))` -/
def P18165756634238039615.Spec : Prop :=
  ∀ n, P18165756634238039615.a n = A338100 (n + 1)

end A338100

/-! ## A338100.P1453599358944603784

`lcm(record[and(-3, 2^n)]², ceil(3^(n-1)))`
-/

namespace A338100.P1453599358944603784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (2 ^ n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2) ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A338100.P1453599358944603784

namespace A338100

/-- `lcm(record[and(-3, 2^n)]², ceil(3^(n-1)))` -/
def P1453599358944603784.Spec : Prop :=
  ∀ n, (P1453599358944603784.a n : ℤ) = A338100 (n + 1)

end A338100

/-! ## A338100.P10701653855017554149

`2^n*A270576(n)`
-/

namespace A338100.P10701653855017554149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A270576 n

end

end A338100.P10701653855017554149

namespace A338100

/-- `2^n*A270576(n)` -/
def P10701653855017554149.Spec : Prop :=
  ∀ n, P10701653855017554149.a n = A338100 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10701653855017554149.correct : P10701653855017554149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338100] [A338100.P10701653855017554149.a, A338100.P10017891149789872412.a] [A270576, A270576.P5371350819923099633.a]

end A338100

/-! ## A338100.P6733732085802420812

`4^n*A003946(n)`
-/

namespace A338100.P6733732085802420812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A003946 n

end

end A338100.P6733732085802420812

namespace A338100

/-- `4^n*A003946(n)` -/
def P6733732085802420812.Spec : Prop :=
  ∀ n, P6733732085802420812.a n = A338100 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6733732085802420812.correct : P6733732085802420812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338100] [A338100.P6733732085802420812.a, A338100.P10017891149789872412.a] [A003946, A003946.P16906267465822723131.a]

end A338100

/-! ## A338100.P9428986033455570322

`4^n*∑[A080923(n)]`
-/

namespace A338100.P9428986033455570322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080923 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A338100.P9428986033455570322

namespace A338100

/-- `4^n*∑[A080923(n)]` -/
def P9428986033455570322.Spec : Prop :=
  ∀ n, P9428986033455570322.a n = A338100 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9428986033455570322.correct : P9428986033455570322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338100] [A338100.P9428986033455570322.f1, A338100.P9428986033455570322.a, A338100.P10017891149789872412.a] [A080923, A080923.P12954978958879900802.a]

end A338100

/-!
# A338101: Smallest odd prime dividing n is a(n)-th prime, or 0 if no such prime exists.

The programs for A338101, the canonical program `A338101.P2907285055813852902` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338101 has offset 1).

The definition of A338101 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338101.P2907285055813852902

`A000720(A078701(n+1))`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A338101

/-- `A000720(A078701(n+1))` -/
def P2907285055813852902.Spec : Prop :=
  ∀ n, P2907285055813852902.a n = A338101 (n + 1)

theorem P2907285055813852902.correct : P2907285055813852902.Spec := by
  intro n
  simp only [A338101, Nat.add_sub_cancel]

end A338101

/-! ## A338101.P15418883849761201413

`A000720(A020639(A000265(n+1)))`
-/

namespace A338101.P15418883849761201413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A020639 (A000265 (n + 1)).toNat).toNat

end

end A338101.P15418883849761201413

namespace A338101

/-- `A000720(A020639(A000265(n+1)))` -/
def P15418883849761201413.Spec : Prop :=
  ∀ n, P15418883849761201413.a n = A338101 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15418883849761201413.correct : P15418883849761201413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338101] [A338101.P15418883849761201413.a, A338101.P2907285055813852902.a] [A000265, A000265.P16482698636471710744.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A078701, A078701.P2891520925521847293.a]

end A338101

/-! ## A338101.P12508179902207904304

`A055396((n+1)/2^val(n+1, 2))`
-/

namespace A338101.P12508179902207904304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A338101.P12508179902207904304

namespace A338101

/-- `A055396((n+1)/2^val(n+1, 2))` -/
def P12508179902207904304.Spec : Prop :=
  ∀ n, P12508179902207904304.a n = A338101 (n + 1)

end A338101

/-! ## A338101.P5732865435140009040

`A061395(A336650(n+1))`
-/

namespace A338101.P5732865435140009040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A336650 (n + 1)).toNat

end

end A338101.P5732865435140009040

namespace A338101

/-- `A061395(A336650(n+1))` -/
def P5732865435140009040.Spec : Prop :=
  ∀ n, P5732865435140009040.a n = A338101 (n + 1)

end A338101

/-! ## A338101.P14815167924200261058

`A277697(A204455(n+1))`
-/

namespace A338101.P14815167924200261058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277697 (A204455 (n + 1)).toNat

end

end A338101.P14815167924200261058

namespace A338101

/-- `A277697(A204455(n+1))` -/
def P14815167924200261058.Spec : Prop :=
  ∀ n, P14815167924200261058.a n = A338101 (n + 1)

end A338101

/-! ## A338101.P7283230871221829630

`A338490((n+1)/A028234(A000265(n+1)))`
-/

namespace A338101.P7283230871221829630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338490 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A028234 (A000265 (n + 1)).toNat : ℚ))).toNat

end

end A338101.P7283230871221829630

namespace A338101

/-- `A338490((n+1)/A028234(A000265(n+1)))` -/
def P7283230871221829630.Spec : Prop :=
  ∀ n, P7283230871221829630.a n = A338101 (n + 1)

end A338101

/-! ## A338101.P1910981692382014813

`A286471(A099985(n+1))`
-/

namespace A338101.P1910981692382014813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286471 (A099985 (n + 1)).toNat

end

end A338101.P1910981692382014813

namespace A338101

/-- `A286471(A099985(n+1))` -/
def P1910981692382014813.Spec : Prop :=
  ∀ n, P1910981692382014813.a n = A338101 (n + 1)

end A338101

/-! ## A338101.P14288435409305615829

`A230773(A191871(n+1))`
-/

namespace A338101.P14288435409305615829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230773 (A191871 (n + 1)).toNat

end

end A338101.P14288435409305615829

namespace A338101

/-- `A230773(A191871(n+1))` -/
def P14288435409305615829.Spec : Prop :=
  ∀ n, P14288435409305615829.a n = A338101 (n + 1)

end A338101

/-! ## A338101.P6825166794422139479

`A277885(A328407(n+1))`
-/

namespace A338101.P6825166794422139479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277885 (A328407 (n + 1)).toNat

end

end A338101.P6825166794422139479

namespace A338101

/-- `A277885(A328407(n+1))` -/
def P6825166794422139479.Spec : Prop :=
  ∀ n, P6825166794422139479.a n = A338101 (n + 1)

end A338101

/-!
# A338102: Prime terms of A338820.

The programs for A338102, there is no canonical definition to state claims against.
-/

/-! ## A338102.P2383469330558793693

`A338820(A000720(A338821(n+1)))`
-/

namespace A338102.P2383469330558793693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338820 (A000720 (A338821 (n + 1)).toNat).toNat

end

end A338102.P2383469330558793693

/-! ## A338102.P422929532090254162

`p?[A338820(n+1)]`
-/

namespace A338102.P422929532090254162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338820 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A338102.P422929532090254162

/-! ## A338102.P17950226755620338586

`p?[A105812(n)*A338820(A065033(n))]`
-/

namespace A338102.P17950226755620338586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105812 n * A338820 (A065033 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A338102.P17950226755620338586

/-! ## A338102.P6016493480996257599

`filter[A338820(n+2), A010051(#)]`
-/

namespace A338102.P6016493480996257599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338820 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A338102.P6016493480996257599

/-! ## A338102.P8199286230178143081

`filter[A338820(n+3), A001222(#)]`
-/

namespace A338102.P8199286230178143081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338820 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A338102.P8199286230178143081

/-!
# A338104: Number of spanning trees in the join of the disjoint union of two complete graphs each on n vertices with the empty graph on n+1 vertices.

The programs for A338104, the canonical program `A338104.P1756339780297932624` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338104 has offset 0).

The definition of A338104 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338104.P1756339780297932624

`(n+1)*(2*n)^n*(2*n+1)^(2*(n-1))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A338104

/-- `(n+1)*(2*n)^n*(2*n+1)^(2*(n-1))` -/
def P1756339780297932624.Spec : Prop :=
  ∀ n, P1756339780297932624.a n = (A338104 n : ℚ)

end A338104

/-!
# A338108: Numbers that follow from the alternating series a(n) = d(1) - d(2) + d(3) - d(4) + ... + (-1)^(n+1) d(n), where d(k) denotes the k-th term of the digit sequence of Euler's number e.

The programs for A338108, there is no canonical definition to state claims against.
-/

/-! ## A338108.P5927882370755025412

`∑[(-1)^n*A001113(n)]`
-/

namespace A338108.P5927882370755025412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A001113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338108.P5927882370755025412

/-! ## A338108.P2932344569005221964

`∑[A001113(n)*A033999(n)]`
-/

namespace A338108.P2932344569005221964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338108.P2932344569005221964

/-! ## A338108.P5336817053091303365

`∑[A001113(n)*A062157(n+1)]`
-/

namespace A338108.P5336817053091303365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) * A062157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338108.P5336817053091303365

/-! ## A338108.P12228715188447201498

`2-∑[A001113(n)*A062157(n)]`
-/

namespace A338108.P12228715188447201498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) * A062157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338108.P12228715188447201498

/-! ## A338108.P8768212948712370653

`∑[A001113(n)*A009001(2*n)]`
-/

namespace A338108.P8768212948712370653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) * A009001 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338108.P8768212948712370653

/-! ## A338108.P12717439636223728552

`∑[A001113(n)*A056594(2*n)]`
-/

namespace A338108.P12717439636223728552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) * A056594 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338108.P12717439636223728552

/-! ## A338108.P4301154839005525328

`∑[A001355(2*(n+1))*A034947(2*n+1)]`
-/

namespace A338108.P4301154839005525328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001355 (2 * (n + 1)) * A034947 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338108.P4301154839005525328

/-! ## A338108.P16594292030229050999

`∑[A001355(2*(n+1))*A209615(2*n+1)]`
-/

namespace A338108.P16594292030229050999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001355 (2 * (n + 1)) * A209615 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338108.P16594292030229050999

/-!
# A338109: a(n)/A002939(n+1) is the Kirchhoff index of the join of the disjoint union of two complete graphs on n vertices with the empty graph on n+1 vertices.

The programs for A338109, the canonical program `A338109.P16209479355352017413` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338109 has offset 0).

The definition of A338109 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338109.P4924227815177289607

`ogf((1+56x+55x^2-4x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A338109.P4924227815177289607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 56, 55, -4] [1, -4, 6, -4, 1] n

end

end A338109.P4924227815177289607

namespace A338109

/-- `ogf((1+56x+55x^2-4x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P4924227815177289607.Spec : Prop :=
  ∀ n, P4924227815177289607.a n = A338109 n

/-- Found by the tactic `generating_function`. -/
theorem P4924227815177289607.correct : P4924227815177289607.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A338109, Nat.add_sub_cancel, A338109.P4924227815177289607.a, A338109.P16209479355352017413.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A338109

/-! ## A338109.P16209479355352017413

`1+10*n+31*n²+18*n^3`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A338109

/-- `1+10*n+31*n²+18*n^3` -/
def P16209479355352017413.Spec : Prop :=
  ∀ n, (P16209479355352017413.a n : ℤ) = A338109 n

theorem P16209479355352017413.correct : P16209479355352017413.Spec := by
  intro n
  simp only [A338109]

end A338109

/-! ## A338109.P8114176458384677457

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=60, a(2)=289, a(3)=796`
-/

namespace A338109.P8114176458384677457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 60, 289, 796] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A338109.P8114176458384677457

namespace A338109

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P8114176458384677457.Spec : Prop :=
  ∀ n, P8114176458384677457.a n = A338109 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8114176458384677457.correct : P8114176458384677457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A338109, Nat.add_sub_cancel, A338109.P8114176458384677457.a, A338109.P16209479355352017413.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A338109, Nat.add_sub_cancel, A338109.P8114176458384677457.a, A338109.P16209479355352017413.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A338109

/-! ## A338109.P11379075919506872439

`abs(2*(C(n, 3)+n)-∑[(11*n+1)*10*n/2+1])`
-/

namespace A338109.P11379075919506872439
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 * n + 1) * (10 * n) : ℚ) / 2 + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(2 * (Nat.choose n 3 + n) : ℚ) - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A338109.P11379075919506872439

namespace A338109

/-- `abs(2*(C(n, 3)+n)-∑[(11*n+1)*10*n/2+1])` -/
def P11379075919506872439.Spec : Prop :=
  ∀ n, P11379075919506872439.a n = (A338109 n : ℚ)

end A338109

/-!
# A338110: Number of spanning trees in the join of the disjoint union of two complete graphs each on n vertices with the empty graph on n vertices.

The programs for A338110, the canonical program `A338110.P7727716138047083789` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338110 has offset 1).

The definition of A338110 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338110.P7727716138047083789

`(n+1)*(2*(n+1))^(3*n)`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A338110

/-- `(n+1)*(2*(n+1))^(3*n)` -/
def P7727716138047083789.Spec : Prop :=
  ∀ n, (P7727716138047083789.a n : ℤ) = A338110 (n + 1)

theorem P7727716138047083789.correct : P7727716138047083789.Spec := by
  intro n
  simp only [A338110, Nat.add_sub_cancel]

end A338110

/-! ## A338110.P5840432079587723577

`A193131(n+1)/3`
-/

namespace A338110.P5840432079587723577
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193131 (n + 1) : ℚ) / 3

end

end A338110.P5840432079587723577

namespace A338110

/-- `A193131(n+1)/3` -/
def P5840432079587723577.Spec : Prop :=
  ∀ n, P5840432079587723577.a n = (A338110 (n + 1) : ℚ)

end A338110

/-!
# A338112: Least number that is both the sum and product of n distinct positive integers.

The programs for A338112, the canonical program `A338112.P14658688468174523712` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338112 has offset 1).

The definition of A338112 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338112.P14658688468174523712

`max(A000142(n+1), A000217(n+1))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A338112

/-- `max(A000142(n+1), A000217(n+1))` -/
def P14658688468174523712.Spec : Prop :=
  ∀ n, P14658688468174523712.a n = A338112 (n + 1)

theorem P14658688468174523712.correct : P14658688468174523712.Spec := by
  intro n
  simp only [A338112, Nat.add_sub_cancel]

end A338112

/-! ## A338112.P4204334141202776039

`(1+n)!+char[1]`
-/

namespace A338112.P4204334141202776039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (1 + n) + (if ∃ j, f1 j = n then 1 else 0)

end

end A338112.P4204334141202776039

namespace A338112

/-- `(1+n)!+char[1]` -/
def P4204334141202776039.Spec : Prop :=
  ∀ n, (P4204334141202776039.a n : ℤ) = A338112 (n + 1)

end A338112

/-! ## A338112.P5691949131155629073

`char[1]+∏[1+n]`
-/

namespace A338112.P5691949131155629073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + ∏ j ∈ Finset.range (n + 1), f2 j

end

end A338112.P5691949131155629073

namespace A338112

/-- `char[1]+∏[1+n]` -/
def P5691949131155629073.Spec : Prop :=
  ∀ n, (P5691949131155629073.a n : ℤ) = A338112 (n + 1)

end A338112

/-! ## A338112.P17875175213352170961

`or(record[col(n)!], char[1])`
-/

namespace A338112.P17875175213352170961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.triCol n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (if ∃ j, f2 j = n then 1 else 0)

end

end A338112.P17875175213352170961

namespace A338112

/-- `or(record[col(n)!], char[1])` -/
def P17875175213352170961.Spec : Prop :=
  ∀ n, (P17875175213352170961.a n : ℤ) = A338112 (n + 1)

end A338112

/-! ## A338112.P6755955686244170243

`xor(record[col(n)!], char[1])`
-/

namespace A338112.P6755955686244170243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.triCol n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (if ∃ j, f2 j = n then 1 else 0)

end

end A338112.P6755955686244170243

namespace A338112

/-- `xor(record[col(n)!], char[1])` -/
def P6755955686244170243.Spec : Prop :=
  ∀ n, (P6755955686244170243.a n : ℤ) = A338112 (n + 1)

end A338112

/-! ## A338112.P8919255005410419454

`record[xor(col(n)!, T(n-1,k))]` with `a(0)=1, a(1)=3`
-/

namespace A338112.P8919255005410419454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  Nat.xor (Nat.factorial (SequenceMachineLib.triCol n)) (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338112.P8919255005410419454

namespace A338112

/-- `record[xor(col(n)!, T(n-1,k))]` -/
def P8919255005410419454.Spec : Prop :=
  ∀ n, (P8919255005410419454.a n : ℤ) = A338112 (n + 1)

end A338112

/-! ## A338112.P4386076016179389514

`or((n+1)!, and(1, n!))`
-/

namespace A338112.P4386076016179389514
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (Nat.factorial (n + 1)) (Nat.land 1 (Nat.factorial n))

end

end A338112.P4386076016179389514

namespace A338112

/-- `or((n+1)!, and(1, n!))` -/
def P4386076016179389514.Spec : Prop :=
  ∀ n, (P4386076016179389514.a n : ℤ) = A338112 (n + 1)

end A338112

/-! ## A338112.P17943119852258498126

`or((n+1)!, C(n, n²))`
-/

namespace A338112.P17943119852258498126
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (Nat.factorial (n + 1)) (Nat.choose n (n ^ 2))

end

end A338112.P17943119852258498126

namespace A338112

/-- `or((n+1)!, C(n, n²))` -/
def P17943119852258498126.Spec : Prop :=
  ∀ n, (P17943119852258498126.a n : ℤ) = A338112 (n + 1)

end A338112

/-! ## A338112.P8694117072062304628

`record[col(n)*T(n-1,k-1)]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=3`
-/

namespace A338112.P8694117072062304628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 3] fun n f1 =>
  SequenceMachineLib.triCol n * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338112.P8694117072062304628

namespace A338112

/-- `record[col(n)*T(n-1,k-1)]` -/
def P8694117072062304628.Spec : Prop :=
  ∀ n, (P8694117072062304628.a n : ℤ) = A338112 (n + 1)

end A338112

/-! ## A338112.P1818102676895873832

`record[a(n-1)*n]` with `a(0)=1, a(1)=3, a(2)=2`
-/

namespace A338112.P1818102676895873832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 2] fun n f1 =>
  f1 (n - 1) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338112.P1818102676895873832

namespace A338112

/-- `record[a(n-1)*n]` -/
def P1818102676895873832.Spec : Prop :=
  ∀ n, (P1818102676895873832.a n : ℤ) = A338112 (n + 1)

end A338112

/-!
# A338113: Triangle read by rows: T(n,k) is the number of oriented colorings of the faces (and peaks) of a regular n-dimensional simplex using exactly k colors. Row n has C(n+1,3) columns.

The programs for A338113, there is no canonical definition to state claims against.
-/

/-! ## A338113.P18421572428725341622

`A338115(n+2)+A338114(n+2)`
-/

namespace A338113.P18421572428725341622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338115 (n + 2) + A338114 (n + 2)

end

end A338113.P18421572428725341622

/-! ## A338113.P9969742542440402783

`A338116(n+2)+2*A338115(n+2)`
-/

namespace A338113.P9969742542440402783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338116 (n + 2) + 2 * A338115 (n + 2)

end

end A338113.P9969742542440402783

/-! ## A338113.P15635888831944703227

`2*A338114(n+2)-A338116(n+2)`
-/

namespace A338113.P15635888831944703227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A338114 (n + 2) - A338116 (n + 2)

end

end A338113.P15635888831944703227

/-! ## A338113.P3911102189420111460

`A338115(A000027(n+2))+A338116(n+2)+A338115(n+2)`
-/

namespace A338113.P3911102189420111460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338115 (A000027 (n + 2)).toNat + (A338116 (n + 2) + A338115 (n + 2))

end

end A338113.P3911102189420111460

/-! ## A338113.P17364224713834059379

`A338114(A000027(n+2))+A338114(n+2)-A338116(n+2)`
-/

namespace A338113.P17364224713834059379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338114 (A000027 (n + 2)).toNat + (A338114 (n + 2) - A338116 (n + 2))

end

end A338113.P17364224713834059379

/-!
# A338114: Triangle read by rows: T(n,k) is the number of unoriented colorings of the faces (and peaks) of a regular n-dimensional simplex using exactly k colors. Row n has C(n+1,3) columns.

The programs for A338114, there is no canonical definition to state claims against.
-/

/-! ## A338114.P5720289751585513716

`A338116(n+2)+A338115(n+2)`
-/

namespace A338114.P5720289751585513716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338116 (n + 2) + A338115 (n + 2)

end

end A338114.P5720289751585513716

/-! ## A338114.P12309130983972584431

`A338113(n+2)-A338115(n+2)`
-/

namespace A338114.P12309130983972584431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338113 (n + 2) - A338115 (n + 2)

end

end A338114.P12309130983972584431

/-! ## A338114.P1125086153680283849

`(A338116(n+2)+A338113(n+2))/2`
-/

namespace A338114.P1125086153680283849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338116 (n + 2) + A338113 (n + 2) : ℚ) / 2

end

end A338114.P1125086153680283849

/-! ## A338114.P16947178960186836476

`A014682(A338116(n+2)+A338113(n+2))`
-/

namespace A338114.P16947178960186836476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A338116 (n + 2) + A338113 (n + 2)).toNat

end

end A338114.P16947178960186836476

/-! ## A338114.P18081850178261826746

`A273943(A338116(n+2)+A338113(n+2))`
-/

namespace A338114.P18081850178261826746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A338116 (n + 2) + A338113 (n + 2)).toNat

end

end A338114.P18081850178261826746

/-!
# A338115: Triangle read by rows: T(n,k) is the number of chiral pairs of colorings of the faces (and peaks) of a regular n-dimensional simplex using exactly k colors. Row n has C(n+1,3) columns.

The programs for A338115, there is no canonical definition to state claims against.
-/

/-! ## A338115.P7114152319442578430

`A338113(n+2)-A338114(n+2)`
-/

namespace A338115.P7114152319442578430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338113 (n + 2) - A338114 (n + 2)

end

end A338115.P7114152319442578430

/-! ## A338115.P12834561408948614620

`A338114(n+2)-A338116(n+2)`
-/

namespace A338115.P12834561408948614620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338114 (n + 2) - A338116 (n + 2)

end

end A338115.P12834561408948614620

/-! ## A338115.P5202840829379941949

`(A338113(n+2)-A338116(n+2))/2`
-/

namespace A338115.P5202840829379941949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338113 (n + 2) - A338116 (n + 2) : ℚ) / 2

end

end A338115.P5202840829379941949

/-! ## A338115.P1388176628942479363

`A014682(A338113(n+2)-A338116(n+2))`
-/

namespace A338115.P1388176628942479363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A338113 (n + 2) - A338116 (n + 2)).toNat

end

end A338115.P1388176628942479363

/-! ## A338115.P13159013457307732466

`A273943(A338113(n+2)-A338116(n+2))`
-/

namespace A338115.P13159013457307732466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A338113 (n + 2) - A338116 (n + 2)).toNat

end

end A338115.P13159013457307732466

/-!
# A338116: Triangle read by rows: T(n,k) is the number of achiral colorings of the faces (and peaks) of a regular n-dimensional simplex using exactly k colors. Row n has C(n+1,3) columns.

The programs for A338116, there is no canonical definition to state claims against.
-/

/-! ## A338116.P9335263242293414092

`A338114(n+2)-A338115(n+2)`
-/

namespace A338116.P9335263242293414092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338114 (n + 2) - A338115 (n + 2)

end

end A338116.P9335263242293414092

/-! ## A338116.P12432299387034195950

`2*A338114(n+2)-A338113(n+2)`
-/

namespace A338116.P12432299387034195950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A338114 (n + 2) - A338113 (n + 2)

end

end A338116.P12432299387034195950

/-! ## A338116.P3957811627129151491

`A338113(n+2)-2*A338115(n+2)`
-/

namespace A338116.P3957811627129151491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338113 (n + 2) - 2 * A338115 (n + 2)

end

end A338116.P3957811627129151491

/-! ## A338116.P4720802179557420990

`A338114(A000027(n+2))-(A338113(n+2)-A338114(n+2))`
-/

namespace A338116.P4720802179557420990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338114 (A000027 (n + 2)).toNat - (A338113 (n + 2) - A338114 (n + 2))

end

end A338116.P4720802179557420990

/-! ## A338116.P2717761382618402708

`A338113(n+2)-A338115(n+2)-A338115(A000027(n+2))`
-/

namespace A338116.P2717761382618402708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338113 (n + 2) - A338115 (n + 2) - A338115 (A000027 (n + 2)).toNat

end

end A338116.P2717761382618402708

/-!
# A338117: Number of partitions of n into two parts (s,t) such that (t-s) | n, where s < t.

The programs for A338117, the canonical program `A338117.P3502592674021691567` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338117 has offset 1).

The definition of A338117 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338117.P3502592674021691567

`∑{#}[floor(n/2)-1, 1-ceil((n+1)/(n+1-2*(#+1)))+floor((n+1)/(n+1-2*(#+1)))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A338117

/-- `∑{#}[floor(n/2)-1, 1-ceil((n+1)/(n+1-2*(#+1)))+floor((n+1)/(n+1-2*(#+1)))]` -/
def P3502592674021691567.Spec : Prop :=
  ∀ n, P3502592674021691567.a n = A338117 (n + 1)

theorem P3502592674021691567.correct : P3502592674021691567.Spec := by
  intro n
  simp only [A338117, Nat.add_sub_cancel]

end A338117

/-! ## A338117.P14864359591050511676

`∑{d}[1+n, (n-#)%2]+1`
-/

namespace A338117.P14864359591050511676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod ((n : ℤ) - (d : ℤ)) 2 + 1

end

end A338117.P14864359591050511676

namespace A338117

/-- `∑{d}[1+n, (n-#)%2]+1` -/
def P14864359591050511676.Spec : Prop :=
  ∀ n, P14864359591050511676.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P6790348778005705900

`∑{d}[n+1, and(1, #+n)]-1`
-/

namespace A338117.P6790348778005705900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), Nat.land 1 (d + n) : ℕ) : ℤ) - 1

end

end A338117.P6790348778005705900

namespace A338117

/-- `∑{d}[n+1, and(1, #+n)]-1` -/
def P6790348778005705900.Spec : Prop :=
  ∀ n, P6790348778005705900.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P15486437510800762503

`∏{e}[gcd(n+1, ∑[n]), #+1]-1`
-/

namespace A338117.P15486437510800762503
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) - 1

end

end A338117.P15486437510800762503

namespace A338117

/-- `∏{e}[gcd(n+1, ∑[n]), #+1]-1` -/
def P15486437510800762503.Spec : Prop :=
  ∀ n, P15486437510800762503.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P13151979307537081955

`row(C(∑{d}[n+1, (#+n)%2], 2))`
-/

namespace A338117.P13151979307537081955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (∑ d ∈ Nat.divisors (f1 n), (d + n) % 2) 2)

end

end A338117.P13151979307537081955

namespace A338117

/-- `row(C(∑{d}[n+1, (#+n)%2], 2))` -/
def P13151979307537081955.Spec : Prop :=
  ∀ n, (P13151979307537081955.a n : ℤ) = A338117 (n + 1)

end A338117

/-! ## A338117.P17441869115930537363

`A320111(1+n)-1`
-/

namespace A338117.P17441869115930537363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (1 + n) - 1

end

end A338117.P17441869115930537363

namespace A338117

/-- `A320111(1+n)-1` -/
def P17441869115930537363.Spec : Prop :=
  ∀ n, P17441869115930537363.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P10284913912118669006

`A032741(gcd(n+1, ∑[n]))`
-/

namespace A338117.P10284913912118669006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A338117.P10284913912118669006

namespace A338117

/-- `A032741(gcd(n+1, ∑[n]))` -/
def P10284913912118669006.Spec : Prop :=
  ∀ n, P10284913912118669006.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P15227305882759840255

`A000005((n+1)/(n%2+1))-1`
-/

namespace A338117.P15227305882759840255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((n % 2 + 1 : ℕ) : ℚ))).toNat - 1

end

end A338117.P15227305882759840255

namespace A338117

/-- `A000005((n+1)/(n%2+1))-1` -/
def P15227305882759840255.Spec : Prop :=
  ∀ n, P15227305882759840255.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P2918571015639510538

`A000005((n+1)/gcd(2, 1-n))-1`
-/

namespace A338117.P2918571015639510538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.gcd 2 (1 - (n : ℤ)) : ℚ))).toNat - 1

end

end A338117.P2918571015639510538

namespace A338117

/-- `A000005((n+1)/gcd(2, 1-n))-1` -/
def P2918571015639510538.Spec : Prop :=
  ∀ n, P2918571015639510538.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P7856747949802523696

`A000005((n+1)/(and(1, n)+1))-1`
-/

namespace A338117.P7856747949802523696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.land 1 n + 1 : ℚ))).toNat - 1

end

end A338117.P7856747949802523696

namespace A338117

/-- `A000005((n+1)/(and(1, n)+1))-1` -/
def P7856747949802523696.Spec : Prop :=
  ∀ n, P7856747949802523696.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P2633362693158095668

`A000005((∑[n]+n)%(n+1)+1)-1`
-/

namespace A338117.P2633362693158095668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((∑ j ∈ Finset.range (n + 1), f1 j + n) % (n + 1) + 1) - 1

end

end A338117.P2633362693158095668

namespace A338117

/-- `A000005((∑[n]+n)%(n+1)+1)-1` -/
def P2633362693158095668.Spec : Prop :=
  ∀ n, P2633362693158095668.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P12005389249415205560

`A000005(abs(A030640(n)))-1`
-/

namespace A338117.P12005389249415205560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 |A030640 n|.toNat - 1

end

end A338117.P12005389249415205560

namespace A338117

/-- `A000005(abs(A030640(n)))-1` -/
def P12005389249415205560.Spec : Prop :=
  ∀ n, P12005389249415205560.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P11689952082340515097

`A000005(A026741(n+1))-1`
-/

namespace A338117.P11689952082340515097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A026741 (n + 1)).toNat - 1

end

end A338117.P11689952082340515097

namespace A338117

/-- `A000005(A026741(n+1))-1` -/
def P11689952082340515097.Spec : Prop :=
  ∀ n, P11689952082340515097.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P914200888875084352

`A000005(A252463(n+1))-1`
-/

namespace A338117.P914200888875084352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A252463 (n + 1)).toNat - 1

end

end A338117.P914200888875084352

namespace A338117

/-- `A000005(A252463(n+1))-1` -/
def P914200888875084352.Spec : Prop :=
  ∀ n, P914200888875084352.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P2449345934700230084

`A000005(A332893(n+1))-1`
-/

namespace A338117.P2449345934700230084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A332893 (n + 1)).toNat - 1

end

end A338117.P2449345934700230084

namespace A338117

/-- `A000005(A332893(n+1))-1` -/
def P2449345934700230084.Spec : Prop :=
  ∀ n, P2449345934700230084.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P3399395346568111040

`A100073(n+1)+A072670(n)`
-/

namespace A338117.P3399395346568111040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100073 (n + 1) + A072670 n

end

end A338117.P3399395346568111040

namespace A338117

/-- `A100073(n+1)+A072670(n)` -/
def P3399395346568111040.Spec : Prop :=
  ∀ n, P3399395346568111040.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P13456737276112640045

`A066660(n+1)-A069733(n+1)`
-/

namespace A338117.P13456737276112640045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066660 (n + 1) - A069733 (n + 1)

end

end A338117.P13456737276112640045

namespace A338117

/-- `A066660(n+1)-A069733(n+1)` -/
def P13456737276112640045.Spec : Prop :=
  ∀ n, P13456737276112640045.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P16738448266668716937

`A200748(n)%A320111(n+1)`
-/

namespace A338117.P16738448266668716937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A320111 (n + 1))

end

end A338117.P16738448266668716937

namespace A338117

/-- `A200748(n)%A320111(n+1)` -/
def P16738448266668716937.Spec : Prop :=
  ∀ n, P16738448266668716937.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P2654430466556055007

`A346392(5*(n+1))`
-/

namespace A338117.P2654430466556055007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346392 (5 * (n + 1))

end

end A338117.P2654430466556055007

namespace A338117

/-- `A346392(5*(n+1))` -/
def P2654430466556055007.Spec : Prop :=
  ∀ n, P2654430466556055007.a n = A338117 (n + 1)

end A338117

/-! ## A338117.P15823408893536075657

`A153823(n)%A320111(n+1)`
-/

namespace A338117.P15823408893536075657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153823 n) (A320111 (n + 1))

end

end A338117.P15823408893536075657

namespace A338117

/-- `A153823(n)%A320111(n+1)` -/
def P15823408893536075657.Spec : Prop :=
  ∀ n, P15823408893536075657.a n = A338117 (n + 1)

end A338117

/-!
# A338120: a(n) is the least index k such that the n-th odd squarefree number A056911(n) divides A110566(k).

The programs for A338120, there is no canonical definition to state claims against.
-/

/-! ## A338120.P931801135478248477

`A006530(A070826(n+1))*A366111(n+1)`
-/

namespace A338120.P931801135478248477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A070826 (n + 1)).toNat * A366111 (n + 1)

end

end A338120.P931801135478248477

/-! ## A338120.P16443607086643612423

`A014963(A259923(n+1))*A348022(n+1)`
-/

namespace A338120.P16443607086643612423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A259923 (n + 1)).toNat * A348022 (n + 1)

end

end A338120.P16443607086643612423

/-!
# A338121: Positive integers not congruent to 0 mod 6 which cannot be written as x^2 + y^2 + z^2 + w^2 with x + y = 4^k for some positive integer k, where x, y, z, w are nonnegative integers.

The programs for A338121, there is no canonical definition to state claims against.
-/

/-! ## A338121.P17584905925490995798

`lt[A112208(n), A000038(A264593(n))]`
-/

namespace A338121.P17584905925490995798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112208 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A264593 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A338121.P17584905925490995798

/-! ## A338121.P7786821533976226621

`eq[A082023(n), A244220(A069462(n+1))]`
-/

namespace A338121.P7786821533976226621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082023 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244220 (A069462 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A338121.P7786821533976226621

/-! ## A338121.P14906952862258807174

`∑[A273190(A147493(n+4)^A103153(n+1))]`
-/

namespace A338121.P14906952862258807174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273190 (SequenceMachineLib.roundAway ((A147493 (n + 4) : ℚ) ^ (A103153 (n + 1) : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338121.P14906952862258807174

/-!
# A338122: Place three points evenly spaced around a circle, draw n evenly spaced rays from each of the points, a(n) is the number of regions thus created. See Comments for details.

The programs for A338122, there is no canonical definition to state claims against.
-/

/-! ## A338122.P2430440693867496201

`A338124(n+1)+1-A338123(n+1)`
-/

namespace A338122.P2430440693867496201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338124 (n + 1) + (1 - A338123 (n + 1))

end

end A338122.P2430440693867496201

/-! ## A338122.P9152766359419330359

`A338124(n+1)+A024000(A338123(n+1))`
-/

namespace A338122.P9152766359419330359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338124 (n + 1) + A024000 (A338123 (n + 1)).toNat

end

end A338122.P9152766359419330359

/-!
# A338123: Place three points evenly spaced around a circle, draw n evenly spaced rays from each of the points, a(n) is the number of vertices thus created. See Comments for details.

The programs for A338123, there is no canonical definition to state claims against.
-/

/-! ## A338123.P3766670908272070347

`A338124(n+1)+1-A338122(n+1)`
-/

namespace A338123.P3766670908272070347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338124 (n + 1) + (1 - A338122 (n + 1))

end

end A338123.P3766670908272070347

/-! ## A338123.P15691178588536350629

`A338124(n+1)+A024000(A338122(n+1))`
-/

namespace A338123.P15691178588536350629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338124 (n + 1) + A024000 (A338122 (n + 1)).toNat

end

end A338123.P15691178588536350629

/-! ## A338123.P9231398216246577014

`A020725(A338124(n+1)-A338122(n+1))`
-/

namespace A338123.P9231398216246577014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A338124 (n + 1) - A338122 (n + 1)).toNat

end

end A338123.P9231398216246577014

/-! ## A338123.P13807365062413454185

`A065475(A338124(n+1)-A338122(n+1))`
-/

namespace A338123.P13807365062413454185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A338124 (n + 1) - A338122 (n + 1)).toNat

end

end A338123.P13807365062413454185

/-! ## A338123.P9490706350848330621

`A338124(A077168(n))-A338122(n+1)+1`
-/

namespace A338123.P9490706350848330621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338124 (A077168 n).toNat - A338122 (n + 1) + 1

end

end A338123.P9490706350848330621

/-!
# A338124: Place three points evenly spaced around a circle, draw n evenly spaced rays from each of the points, a(n) is the number of edges thus created. See Comments for details.

The programs for A338124, there is no canonical definition to state claims against.
-/

/-! ## A338124.P17602300249472768574

`A338122(n+1)+A338123(n+1)-1`
-/

namespace A338124.P17602300249472768574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338122 (n + 1) + (A338123 (n + 1) - 1)

end

end A338124.P17602300249472768574

/-! ## A338124.P13893963030604115081

`A338122(n+1)+A023443(A338123(n+1))`
-/

namespace A338124.P13893963030604115081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338122 (n + 1) + A023443 (A338123 (n + 1)).toNat

end

end A338124.P13893963030604115081

/-! ## A338124.P7391361548039113569

`A143097(A338123(n+1)+A338122(n+1))`
-/

namespace A338124.P7391361548039113569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143097 (A338123 (n + 1) + A338122 (n + 1)).toNat

end

end A338124.P7391361548039113569

/-! ## A338124.P15442907859046171389

`-A024000(A338123(n+1)+A338122(n+1))`
-/

namespace A338124.P15442907859046171389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A024000 (A338123 (n + 1) + A338122 (n + 1)).toNat

end

end A338124.P15442907859046171389

/-!
# A338125: Triangle read by rows: T(n,w) is the number of n-step self avoiding walks on a 3D cubic lattice confined between two infinite planes a distance 2w apart where the walk starts at the middle point between the planes.

The programs for A338125, there is no canonical definition to state claims against.
-/

/-! ## A338125.P3459477015818957847

`or(4, A321908(A352488(3*n+5)))`
-/

namespace A338125.P3459477015818957847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 4 (A321908 (A352488 (3 * n + 5)).toNat)

end

end A338125.P3459477015818957847

/-!
# A338127: Triangle read by rows: T(n,w) is the number of n-step self avoiding walks on a 3D cubic lattice confined between two infinite horizontal planes a distance 2w apart and an orthogonal plane on the y-z axes, where the walk starts at the middle point between the planes on the y-z plane.

The programs for A338127, there is no canonical definition to state claims against.
-/

/-! ## A338127.P15179104480204656728

`or(A007953(A143554(n+1)), A337401(n+1))`
-/

namespace A338127.P15179104480204656728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007953 (A143554 (n + 1)).toNat) (A337401 (n + 1))

end

end A338127.P15179104480204656728

/-! ## A338127.P15306498785343100973

`or(A109375(A084635(n)), A337401(n+1))`
-/

namespace A338127.P15306498785343100973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A109375 (A084635 n).toNat) (A337401 (n + 1))

end

end A338127.P15306498785343100973

/-! ## A338127.P8735238587901759017

`or(A337375(A337356(n+1)), A337401(n+1))`
-/

namespace A338127.P8735238587901759017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A337375 (A337356 (n + 1)).toNat) (A337401 (n + 1))

end

end A338127.P8735238587901759017

/-!
# A338129: Positive numbers k such that the binary representation of k^k ends with that of k.

The programs for A338129, the canonical program `A338129.P15268239734116948781` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338129 has offset 1).

The definition of A338129 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A338129.P15268239734116948781

`∪[A080075(1+n), A126646(n)]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A338129

/-- `∪[A080075(1+n), A126646(n)]` -/
def P15268239734116948781.Spec : Prop :=
  ∀ n, (P15268239734116948781.a n : ℤ) = A338129 (n + 1)

theorem P15268239734116948781.correct : P15268239734116948781.Spec := by
  intro n
  simp only [A338129, Nat.add_sub_cancel]

end A338129

/-! ## A338129.P8889177527229195470

`∪[∑[A000079(n)], A080075(n+1)]`
-/

namespace A338129.P8889177527229195470
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A338129.P8889177527229195470

namespace A338129

/-- `∪[∑[A000079(n)], A080075(n+1)]` -/
def P8889177527229195470.Spec : Prop :=
  ∀ n, (P8889177527229195470.a n : ℤ) = A338129 (n + 1)

end A338129

/-! ## A338129.P5448186607715990185

`record[or(A135521(n+1), A331985(n))]`
-/

namespace A338129.P5448186607715990185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A135521 (n + 1)) (A331985 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338129.P5448186607715990185

namespace A338129

/-- `record[or(A135521(n+1), A331985(n))]` -/
def P5448186607715990185.Spec : Prop :=
  ∀ n, P5448186607715990185.a n = A338129 (n + 1)

end A338129

/-! ## A338129.P13905043045640495658

`record[gcd(A139708(n+1), A320561(n+1))]`
-/

namespace A338129.P13905043045640495658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A139708 (n + 1)) (A320561 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338129.P13905043045640495658

namespace A338129

/-- `record[gcd(A139708(n+1), A320561(n+1))]` -/
def P13905043045640495658.Spec : Prop :=
  ∀ n, (P13905043045640495658.a n : ℤ) = A338129 (n + 1)

end A338129

/-! ## A338129.P805715562545551380

`∪[A080075(n+1), A400562(A016116(2*(n+1)))]`
-/

namespace A338129.P805715562545551380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400562 (A016116 (2 * (n + 1))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A338129.P805715562545551380

namespace A338129

/-- `∪[A080075(n+1), A400562(A016116(2*(n+1)))]` -/
def P805715562545551380.Spec : Prop :=
  ∀ n, (P805715562545551380.a n : ℤ) = A338129 (n + 1)

end A338129

/-! ## A338129.P17731819112154564705

`eq[n, A320561(A132196(n))]`
-/

namespace A338129.P17731819112154564705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320561 (A132196 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A338129.P17731819112154564705

namespace A338129

/-- `eq[n, A320561(A132196(n))]` -/
def P17731819112154564705.Spec : Prop :=
  ∀ n, (P17731819112154564705.a n : ℤ) = A338129 (n + 1)

end A338129

/-! ## A338129.P15057381050105280695

`record[A331985(2*n+1)-A079945(n)]`
-/

namespace A338129.P15057381050105280695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331985 (2 * n + 1) - A079945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338129.P15057381050105280695

namespace A338129

/-- `record[A331985(2*n+1)-A079945(n)]` -/
def P15057381050105280695.Spec : Prop :=
  ∀ n, P15057381050105280695.a n = A338129 (n + 1)

end A338129

/-!
# A338130: Positive numbers k such that the ternary representation of k^k ends with that of k.

The programs for A338130, the canonical program `A338130.P9338611160572617900` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338130 has offset 1).

The definition of A338130 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A338130.P16054157388229141344

`∑[3^∑[char[A003946(n)]]]`
-/

namespace A338130.P16054157388229141344
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338130.P16054157388229141344

namespace A338130

/-- `∑[3^∑[char[A003946(n)]]]` -/
def P16054157388229141344.Spec : Prop :=
  ∀ n, (P16054157388229141344.a n : ℤ) = A338130 (n + 1)

end A338130

/-! ## A338130.P16567387586622760428

`∑[3^∑[char[A052156(n)]]]`
-/

namespace A338130.P16567387586622760428
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052156 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338130.P16567387586622760428

namespace A338130

/-- `∑[3^∑[char[A052156(n)]]]` -/
def P16567387586622760428.Spec : Prop :=
  ∀ n, (P16567387586622760428.a n : ℤ) = A338130 (n + 1)

end A338130

/-! ## A338130.P3906339819554846870

`∑[3^∑[char[A147582(1+n)]]]`
-/

namespace A338130.P3906339819554846870
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147582 (1 + n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338130.P3906339819554846870

namespace A338130

/-- `∑[3^∑[char[A147582(1+n)]]]` -/
def P3906339819554846870.Spec : Prop :=
  ∀ n, (P3906339819554846870.a n : ℤ) = A338130 (n + 1)

end A338130

/-! ## A338130.P9338611160572617900

`∑[3*a(A004524(A004396(n)))]` with `a(0)=1`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A338130

/-- `∑[3*a(A004524(A004396(n)))]` -/
def P9338611160572617900.Spec : Prop :=
  ∀ n, (P9338611160572617900.a n : ℤ) = A338130 (n + 1)

theorem P9338611160572617900.correct : P9338611160572617900.Spec := by
  intro n
  simp only [A338130, Nat.add_sub_cancel]

end A338130

/-! ## A338130.P5478094157334898440

`∑[3*a(A004523(A004526(n)))]` with `a(0)=1`
-/

namespace A338130.P5478094157334898440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (A004523 (A004526 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338130.P5478094157334898440

namespace A338130

/-- `∑[3*a(A004523(A004526(n)))]` -/
def P5478094157334898440.Spec : Prop :=
  ∀ n, (P5478094157334898440.a n : ℤ) = A338130 (n + 1)

end A338130

/-! ## A338130.P3368761716935261930

`record[(n+1)%A038500(n+1)²+1]`
-/

namespace A338130.P3368761716935261930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A038500 (n + 1) ^ 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338130.P3368761716935261930

namespace A338130

/-- `record[(n+1)%A038500(n+1)²+1]` -/
def P3368761716935261930.Spec : Prop :=
  ∀ n, P3368761716935261930.a n = A338130 (n + 1)

end A338130

/-! ## A338130.P1058208467454749032

`lt[n, A038500(A028310(n))²]+1`
-/

namespace A338130.P1058208467454749032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038500 (A028310 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A338130.P1058208467454749032

namespace A338130

/-- `lt[n, A038500(A028310(n))²]+1` -/
def P1058208467454749032.Spec : Prop :=
  ∀ n, (P1058208467454749032.a n : ℤ) = A338130 (n + 1)

end A338130

/-!
# A338131: Triangle read by rows, T(n, k) = k^(n - k) + Sum_{i = 1..n-k} k^(n - k - i)*2^(i - 1), for 0 <= k <= n.

The programs for A338131, there is no canonical definition to state claims against.
-/

/-! ## A338131.P12005600723117368750

`A104040(n)+A033886(A208673(n))`
-/

namespace A338131.P12005600723117368750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104040 n + A033886 (A208673 n).toNat

end

end A338131.P12005600723117368750

/-! ## A338131.P7488734103963797512

`or(A104040(n), A326453(A267479(n)))`
-/

namespace A338131.P7488734103963797512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A104040 n) (A326453 (A267479 n).toNat)

end

end A338131.P7488734103963797512

/-! ## A338131.P186300155398405917

`A349797(A342096(n+1))+A104040(n)`
-/

namespace A338131.P186300155398405917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349797 (A342096 (n + 1)).toNat + A104040 n

end

end A338131.P186300155398405917

/-! ## A338131.P13250214954240255989

`A104040(n)+A096158(A107876(n))`
-/

namespace A338131.P13250214954240255989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104040 n + A096158 (A107876 n).toNat

end

end A338131.P13250214954240255989

/-!
# A338132: List of lengths of subsequences of the characteristic function of those primes for which the minimum cyclic self-convolution is 1. Also n such that A337802(n)=1.

The programs for A338132, there is no canonical definition to state claims against.
-/

/-! ## A338132.P17792782993283753244

`lt[0, A337802(n+1)]+1`
-/

namespace A338132.P17792782993283753244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337802 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A338132.P17792782993283753244

/-! ## A338132.P14241270828112786569

`eq[1, A337802(n+2)]+2`
-/

namespace A338132.P14241270828112786569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337802 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A338132.P14241270828112786569

/-! ## A338132.P1684209904224848837

`filter[2*n+1, A337802(#)]`
-/

namespace A338132.P1684209904224848837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A337802 (f1 j) = 1) n)

end

end A338132.P1684209904224848837

/-! ## A338132.P9603263857421415881

`A166333(eq[1, A337802(n+1)])`
-/

namespace A338132.P9603263857421415881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337802 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A338132.P9603263857421415881

/-!
# A338133: Primitive nondeficient numbers sorted by largest prime factor then by increasing size. Irregular triangle T(n, k), n >= 2, k >= 1, read by rows, row n listing those with largest prime factor = prime(n).

The programs for A338133, there is no canonical definition to state claims against.
-/

/-! ## A338133.P9375481951661489644

`filter[A006039(n+1), A086299(#)]`
-/

namespace A338133.P9375481951661489644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006039 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A086299 (f1 j).toNat = 1) n)

end

end A338133.P9375481951661489644

/-! ## A338133.P6929587959146257346

`filter[A180332(n+1), A086299(#)]`
-/

namespace A338133.P6929587959146257346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180332 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A086299 (f1 j).toNat = 1) n)

end

end A338133.P6929587959146257346

/-! ## A338133.P11850661382060732752

`filter[A002473(n+1), A341619(#)]`
-/

namespace A338133.P11850661382060732752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A341619 (f1 j).toNat = 1) n)

end

end A338133.P11850661382060732752

/-!
# A338134: Initial terms are the first 11 odd prime numbers. After that each new term in the sequence is the sum of whichever subset of the previous 11 terms gives the smallest prime number that is larger than the largest term so far.

The programs for A338134, there is no canonical definition to state claims against.
-/

/-! ## A338134.P5501985969801038774

`A230775(A204631(n)+A001248(n+1))`
-/

namespace A338134.P5501985969801038774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230775 (A204631 n + A001248 (n + 1)).toNat

end

end A338134.P5501985969801038774

/-! ## A338134.P6484352085332587546

`A065091(lt[A114267(n+5), A001043(3*n+2)])`
-/

namespace A338134.P6484352085332587546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114267 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A338134.P6484352085332587546

/-! ## A338134.P7072761826764067530

`A325390(A049561(n+1))`
-/

namespace A338134.P7072761826764067530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325390 (A049561 (n + 1)).toNat

end

end A338134.P7072761826764067530

/-!
# A338138: Nested cube root (b(n) + (b(n-1) + ... + (b(1))^(1/3)...)^(1/3))^(1/3), where b(n) = A338137(n).

The programs for A338138, there is no canonical definition to state claims against.
-/

/-! ## A338138.P17463493463456222536

`(a(n-1)+A338137(n+1))^(1/3)` with `a(0)=1`
-/

namespace A338138.P17463493463456222536
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + (A338137 (n + 1) : ℝ)) ^ ((1 : ℚ) / 3 : ℝ)

end

end A338138.P17463493463456222536

/-! ## A338138.P17900860594109443130

`ceil(root(A338137(1+n), 3))`
-/

namespace A338138.P17900860594109443130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A338137 (1 + n) : ℝ) ^ (1 / (3 : ℝ))⌉

end

end A338138.P17900860594109443130

/-! ## A338138.P9683392433305967333

`A134914(A338137(1+n))`
-/

namespace A338138.P9683392433305967333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134914 (A338137 (1 + n)).toNat

end

end A338138.P9683392433305967333

/-! ## A338138.P1834721650280091644

`A048766(A338137(n+1)-1)+1`
-/

namespace A338138.P1834721650280091644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A338137 (n + 1) - 1).toNat + 1

end

end A338138.P1834721650280091644

/-! ## A338138.P17027237871521774108

`floor(A057427(n)+root(A338137(n+1), 3))`
-/

namespace A338138.P17027237871521774108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A057427 n : ℝ) + (A338137 (n + 1) : ℝ) ^ (1 / (3 : ℝ))⌋

end

end A338138.P17027237871521774108

/-! ## A338138.P15332285588706722553

`A048766(A338137(n+1)+A005378(n))`
-/

namespace A338138.P15332285588706722553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A338137 (n + 1) + A005378 n).toNat

end

end A338138.P15332285588706722553

/-! ## A338138.P11026090642824762366

`A057427(n)+A048766(A338137(n+1))`
-/

namespace A338138.P11026090642824762366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A048766 (A338137 (n + 1)).toNat

end

end A338138.P11026090642824762366

/-! ## A338138.P9531392265580799076

`A048766(A338137(n+1))-A057428(n)`
-/

namespace A338138.P9531392265580799076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A338137 (n + 1)).toNat - A057428 n

end

end A338138.P9531392265580799076

/-! ## A338138.P11347144774966592780

`A333884(A338137(n+2))`
-/

namespace A338138.P11347144774966592780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333884 (A338137 (n + 2)).toNat

end

end A338138.P11347144774966592780

/-!
# A338139: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x^2 + 26*y^2 - 11*x*y a power of two (including 2^0 = 1), where x, y, z, w are nonnegative integers with z <= w.

The programs for A338139, there is no canonical definition to state claims against.
-/

/-! ## A338139.P7724230582163426610

`A267263(A077812(n+1)+3)`
-/

namespace A338139.P7724230582163426610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267263 (A077812 (n + 1) + 3).toNat

end

end A338139.P7724230582163426610

/-! ## A338139.P351114240087102229

`A294903(A003945(n)+A001221(n+1))`
-/

namespace A338139.P351114240087102229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294903 (A003945 n + A001221 (n + 1)).toNat

end

end A338139.P351114240087102229

/-! ## A338139.P10440278140920263023

`A001221(A032972(n+1)*A319953(n))`
-/

namespace A338139.P10440278140920263023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A032972 (n + 1) * A319953 n).toNat

end

end A338139.P10440278140920263023

/-!
# A338140: a(n) is the smallest number with n refactorable divisors.

The programs for A338140, there is no canonical definition to state claims against.
-/

/-! ## A338140.P10192905640095234113

`fo[A336041(n+1)-1]+1`
-/

namespace A338140.P10192905640095234113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336041 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A338140.P10192905640095234113

/-! ## A338140.P10198047146170283597

`A352104(A003179(2*(n+1)))*A352107(n+1)`
-/

namespace A338140.P10198047146170283597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352104 (A003179 (2 * (n + 1))).toNat * A352107 (n + 1)

end

end A338140.P10198047146170283597

/-! ## A338140.P2920168289884443251

`record[A037226(∑[A274709(n+2)])]`
-/

namespace A338140.P2920168289884443251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274709 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037226 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338140.P2920168289884443251

/-!
# A338141: Let R_1 = {1, 2, ...}; for any n > 0, let r_n be the colexicographically earliest finite subset of R_n summing to a prime number, say p; a(n) = p and R_{n+1} = R_n \ r_n.

The programs for A338141, there is no canonical definition to state claims against.
-/

/-! ## A338141.P9217200419017597150

`A000040(A269098(n)%A095471(n))`
-/

namespace A338141.P9217200419017597150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Int.tmod (A269098 n) (A095471 n)).toNat

end

end A338141.P9217200419017597150

/-! ## A338141.P677269156681033496

`A138117(A226023(n)+1)`
-/

namespace A338141.P677269156681033496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138117 (A226023 n + 1).toNat

end

end A338141.P677269156681033496

/-! ## A338141.P5592926567344574374

`A385707(A385726(n)+A297256(n+2))`
-/

namespace A338141.P5592926567344574374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385707 (A385726 n + A297256 (n + 2)).toNat

end

end A338141.P5592926567344574374

/-!
# A338142: Triangle read by rows: T(n,k) is the number of oriented colorings of the edges of a regular n-D orthotope (or ridges of a regular n-D orthoplex) using exactly k colors. Row n has n*2^(n-1) columns.

The programs for A338142, there is no canonical definition to state claims against.
-/

/-! ## A338142.P1629915571627956606

`A338144(n+1)+A338143(n+1)`
-/

namespace A338142.P1629915571627956606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338144 (n + 1) + A338143 (n + 1)

end

end A338142.P1629915571627956606

/-! ## A338142.P16657332740226088023

`A338145(n+1)+2*A338144(n+1)`
-/

namespace A338142.P16657332740226088023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338145 (n + 1) + 2 * A338144 (n + 1)

end

end A338142.P16657332740226088023

/-! ## A338142.P13547015479750240821

`2*A338143(n+1)-A338145(n+1)`
-/

namespace A338142.P13547015479750240821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A338143 (n + 1) - A338145 (n + 1)

end

end A338142.P13547015479750240821

/-! ## A338142.P10090870829474537596

`A338144(A000027(n+1))+A338145(n+1)+A338144(n+1)`
-/

namespace A338142.P10090870829474537596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338144 (A000027 (n + 1)).toNat + (A338145 (n + 1) + A338144 (n + 1))

end

end A338142.P10090870829474537596

/-! ## A338142.P2855863293501014240

`A338143(A000027(n+1))+A338143(n+1)-A338145(n+1)`
-/

namespace A338142.P2855863293501014240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338143 (A000027 (n + 1)).toNat + (A338143 (n + 1) - A338145 (n + 1))

end

end A338142.P2855863293501014240

/-!
# A338143: Triangle read by rows: T(n,k) is the number of unoriented colorings of the edges of a regular n-D orthotope (or ridges of a regular n-D orthoplex) using exactly k colors. Row n has n*2^(n-1) columns.

The programs for A338143, there is no canonical definition to state claims against.
-/

/-! ## A338143.P4755088305442388450

`A338145(n+1)+A338144(n+1)`
-/

namespace A338143.P4755088305442388450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338145 (n + 1) + A338144 (n + 1)

end

end A338143.P4755088305442388450

/-! ## A338143.P12748276861502067822

`A338142(n+1)-A338144(n+1)`
-/

namespace A338143.P12748276861502067822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338142 (n + 1) - A338144 (n + 1)

end

end A338143.P12748276861502067822

/-! ## A338143.P12736344073076546075

`(A338145(n+1)+A338142(n+1))/2`
-/

namespace A338143.P12736344073076546075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338145 (n + 1) + A338142 (n + 1) : ℚ) / 2

end

end A338143.P12736344073076546075

/-! ## A338143.P8574514360154547586

`A338142(n+1)+A057428(n)*A338144(n+1)`
-/

namespace A338143.P8574514360154547586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338142 (n + 1) + A057428 n * A338144 (n + 1)

end

end A338143.P8574514360154547586

/-! ## A338143.P1734642030088685196

`A338147(A269172(n+1))`
-/

namespace A338143.P1734642030088685196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338147 (A269172 (n + 1)).toNat

end

end A338143.P1734642030088685196

/-!
# A338144: Triangle read by rows: T(n,k) is the number of chiral pairs of colorings of the edges of a regular n-D orthotope (or ridges of a regular n-D orthoplex) using exactly k colors. Row n has n*2^(n-1) columns.

The programs for A338144, there is no canonical definition to state claims against.
-/

/-! ## A338144.P14422033647262035256

`A338142(n+1)-A338143(n+1)`
-/

namespace A338144.P14422033647262035256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338142 (n + 1) - A338143 (n + 1)

end

end A338144.P14422033647262035256

/-! ## A338144.P14928572688902665913

`A338143(n+1)-A338145(n+1)`
-/

namespace A338144.P14928572688902665913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338143 (n + 1) - A338145 (n + 1)

end

end A338144.P14928572688902665913

/-! ## A338144.P17611344543511048079

`(A338142(n+1)-A338145(n+1))/2`
-/

namespace A338144.P17611344543511048079
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338142 (n + 1) - A338145 (n + 1) : ℚ) / 2

end

end A338144.P17611344543511048079

/-!
# A338145: Triangle read by rows: T(n,k) is the number of achiral colorings of the edges of a regular n-D orthotope (or ridges of a regular n-D orthoplex) using exactly k colors. Row n has n*2^(n-1) columns.

The programs for A338145, there is no canonical definition to state claims against.
-/

/-! ## A338145.P17848147232645588020

`A338143(n+1)-A338144(n+1)`
-/

namespace A338145.P17848147232645588020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338143 (n + 1) - A338144 (n + 1)

end

end A338145.P17848147232645588020

/-! ## A338145.P7702177741859987160

`2*A338143(n+1)-A338142(n+1)`
-/

namespace A338145.P7702177741859987160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A338143 (n + 1) - A338142 (n + 1)

end

end A338145.P7702177741859987160

/-! ## A338145.P8464035248134753408

`A338142(n+1)-2*A338144(n+1)`
-/

namespace A338145.P8464035248134753408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338142 (n + 1) - 2 * A338144 (n + 1)

end

end A338145.P8464035248134753408

/-! ## A338145.P4490830721520134197

`A338143(n+1)+A057428(n)*A338144(n+1)`
-/

namespace A338145.P4490830721520134197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338143 (n + 1) + A057428 n * A338144 (n + 1)

end

end A338145.P4490830721520134197

/-! ## A338145.P18124107014044917531

`A338142(n+1)-A338144(n+1)-A338144(A000027(n+1))`
-/

namespace A338145.P18124107014044917531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338142 (n + 1) - A338144 (n + 1) - A338144 (A000027 (n + 1)).toNat

end

end A338145.P18124107014044917531

/-!
# A338146: Triangle read by rows: T(n,k) is the number of oriented colorings of the edges of a regular n-D orthoplex (or ridges of a regular n-D orthotope) using exactly k colors. Row 1 has 1 column; row n>1 has 2*n*(n-1) columns.

The programs for A338146, there is no canonical definition to state claims against.
-/

/-! ## A338146.P11374180495792858619

`A338148(n+1)+A338147(n+1)`
-/

namespace A338146.P11374180495792858619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338148 (n + 1) + A338147 (n + 1)

end

end A338146.P11374180495792858619

/-! ## A338146.P15492289966999631206

`A338149(n+1)+2*A338148(n+1)`
-/

namespace A338146.P15492289966999631206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338149 (n + 1) + 2 * A338148 (n + 1)

end

end A338146.P15492289966999631206

/-! ## A338146.P2563022018179242375

`2*A338147(n+1)-A338149(n+1)`
-/

namespace A338146.P2563022018179242375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A338147 (n + 1) - A338149 (n + 1)

end

end A338146.P2563022018179242375

/-! ## A338146.P8637777629814636413

`A338148(A000027(n+1))+A338149(n+1)+A338148(n+1)`
-/

namespace A338146.P8637777629814636413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338148 (A000027 (n + 1)).toNat + (A338149 (n + 1) + A338148 (n + 1))

end

end A338146.P8637777629814636413

/-! ## A338146.P1944540538214528800

`A338147(A000027(n+1))+A338147(n+1)-A338149(n+1)`
-/

namespace A338146.P1944540538214528800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338147 (A000027 (n + 1)).toNat + (A338147 (n + 1) - A338149 (n + 1))

end

end A338146.P1944540538214528800

/-!
# A338147: Triangle read by rows: T(n,k) is the number of unoriented colorings of the edges of a regular n-D orthoplex (or ridges of a regular n-D orthotope) using exactly k colors. Row 1 has 1 column; row n>1 has 2*n*(n-1) columns.

The programs for A338147, there is no canonical definition to state claims against.
-/

/-! ## A338147.P14468027381960708006

`A338149(n+1)+A338148(n+1)`
-/

namespace A338147.P14468027381960708006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338149 (n + 1) + A338148 (n + 1)

end

end A338147.P14468027381960708006

/-! ## A338147.P12222137668774537881

`A338146(n+1)-A338148(n+1)`
-/

namespace A338147.P12222137668774537881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338146 (n + 1) - A338148 (n + 1)

end

end A338147.P12222137668774537881

/-! ## A338147.P14103532784263021696

`(A338149(n+1)+A338146(n+1))/2`
-/

namespace A338147.P14103532784263021696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338149 (n + 1) + A338146 (n + 1) : ℚ) / 2

end

end A338147.P14103532784263021696

/-! ## A338147.P18098107928528099161

`A338146(n+1)+A057428(n)*A338148(n+1)`
-/

namespace A338147.P18098107928528099161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338146 (n + 1) + A057428 n * A338148 (n + 1)

end

end A338147.P18098107928528099161

/-!
# A338148: Triangle read by rows: T(n,k) is the number of chiral pairs of colorings of the edges of a regular n-D orthoplex (or ridges of a regular n-D orthotope) using exactly k colors. Row 1 has 1 column; row n>1 has 2*n*(n-1) columns.

The programs for A338148, there is no canonical definition to state claims against.
-/

/-! ## A338148.P17729768103903446832

`A338146(n+1)-A338147(n+1)`
-/

namespace A338148.P17729768103903446832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338146 (n + 1) - A338147 (n + 1)

end

end A338148.P17729768103903446832

/-! ## A338148.P2014435571839351722

`A338147(n+1)-A338149(n+1)`
-/

namespace A338148.P2014435571839351722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338147 (n + 1) - A338149 (n + 1)

end

end A338148.P2014435571839351722

/-! ## A338148.P2688946811638636638

`(A338146(n+1)-A338149(n+1))/2`
-/

namespace A338148.P2688946811638636638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338146 (n + 1) - A338149 (n + 1) : ℚ) / 2

end

end A338148.P2688946811638636638

/-!
# A338149: Triangle read by rows: T(n,k) is the number of achiral colorings of the edges of a regular n-D orthoplex (or ridges of a regular n-D orthotope) using exactly k colors. Row 1 has 1 column; row n>1 has 2*n*(n-1) columns.

The programs for A338149, there is no canonical definition to state claims against.
-/

/-! ## A338149.P5634741906784692938

`A338147(n+1)-A338148(n+1)`
-/

namespace A338149.P5634741906784692938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338147 (n + 1) - A338148 (n + 1)

end

end A338149.P5634741906784692938

/-! ## A338149.P2031307807012311432

`2*A338147(n+1)-A338146(n+1)`
-/

namespace A338149.P2031307807012311432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A338147 (n + 1) - A338146 (n + 1)

end

end A338149.P2031307807012311432

/-! ## A338149.P12116588041970564215

`A338146(n+1)-2*A338148(n+1)`
-/

namespace A338149.P12116588041970564215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338146 (n + 1) - 2 * A338148 (n + 1)

end

end A338149.P12116588041970564215

/-! ## A338149.P17485987493202033834

`A338147(n+1)+A057428(n)*A338148(n+1)`
-/

namespace A338149.P17485987493202033834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338147 (n + 1) + A057428 n * A338148 (n + 1)

end

end A338149.P17485987493202033834

/-! ## A338149.P6732288351179805991

`A338146(n+1)-A338148(n+1)-A338148(A000027(n+1))`
-/

namespace A338149.P6732288351179805991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338146 (n + 1) - A338148 (n + 1) - A338148 (A000027 (n + 1)).toNat

end

end A338149.P6732288351179805991

/-!
# A338150: a(n) is the least j >= 2 such that (n+1)^A338136(n) mod n^j is a perfect power > 1.

The programs for A338150, there is no canonical definition to state claims against.
-/

/-! ## A338150.P13440924069976750159

`A039969(A142200(n+1))+2`
-/

namespace A338150.P13440924069976750159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039969 (A142200 (n + 1)).toNat + 2

end

end A338150.P13440924069976750159

/-! ## A338150.P11127983067180997317

`A325273(A325253(2*n)+A003622(2*(n+2)))`
-/

namespace A338150.P11127983067180997317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325273 (A325253 (2 * n) + A003622 (2 * (n + 2))).toNat

end

end A338150.P11127983067180997317

/-! ## A338150.P14439109441770794264

`A120875(A032920(n+1))%5`
-/

namespace A338150.P14439109441770794264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A120875 (A032920 (n + 1)).toNat) 5

end

end A338150.P14439109441770794264

/-! ## A338150.P266722852468341934

`p?[A256282(n)]*A000034(A324922(n+1))`
-/

namespace A338150.P266722852468341934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256282 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A000034 (A324922 (n + 1)).toNat

end

end A338150.P266722852468341934

/-!
# A338151: a(n) = (n+1)^A338136(n) mod n^A338150(n).

The programs for A338151, there is no canonical definition to state claims against.
-/

/-! ## A338151.P13288565660629348417

`((n+3)^A338136(n+2))%((n+2)^A338150(n+2))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A338151.P13288565660629348417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((n + 3 : ℚ) ^ (A338136 (n + 2) : ℤ))) (SequenceMachineLib.roundAway ((n + 2 : ℚ) ^ (A338150 (n + 2) : ℤ)))

end

end A338151.P13288565660629348417

/-! ## A338151.P14478865803979685963

`(∑{d}[p?[2^n+1]+1, #%2]+1)²`
-/

namespace A338151.P14478865803979685963
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d % 2 + 1) ^ 2

end

end A338151.P14478865803979685963

/-!
# A338153: a(n) is the number of acyclic orientations of the edges of the n-prism.

The programs for A338153, the canonical program `A338153.P2842018614664350467` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338153 has offset 3).

The definition of A338153 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338153.P2842018614664350467

`5+7^(n+3)-2^(n+4)-2*4^(n+3)`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A338153

/-- `5+7^(n+3)-2^(n+4)-2*4^(n+3)` -/
def P2842018614664350467.Spec : Prop :=
  ∀ n, P2842018614664350467.a n = A338153 (n + 3)

theorem P2842018614664350467.correct : P2842018614664350467.Spec := by
  intro n
  simp only [A338153, Nat.add_sub_cancel]

end A338153

/-!
# A338155: (Smallest prime >= 3^n) - (largest prime <= 3^n).

The programs for A338155, there is no canonical definition to state claims against.
-/

/-! ## A338155.P9647219654840859149

`A104081(n+1)-A104088(n+1)`
-/

namespace A338155.P9647219654840859149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104081 (n + 1) - A104088 (n + 1)

end

end A338155.P9647219654840859149

/-! ## A338155.P3281435736515951784

`A104081(1+n)%A104088(n+1)`
-/

namespace A338155.P3281435736515951784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104081 (1 + n)) (A104088 (n + 1))

end

end A338155.P3281435736515951784

/-!
# A338156: Irregular triangle read by rows in which row n lists n blocks, where the m-th block consists of A000041(m-1) copies of the divisors of (n - m + 1), with 1 <= m <= n.

The programs for A338156, there is no canonical definition to state claims against.
-/

/-! ## A338156.P9164243485953742895

`A340031(lt[0, A340031(n+1)]+1)`
-/

namespace A338156.P9164243485953742895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340031 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340031 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A338156.P9164243485953742895

/-! ## A338156.P16549194873346178923

`gcd(A195082(n+1), A330420(A278355(n)))`
-/

namespace A338156.P16549194873346178923
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A195082 (n + 1)) (A330420 (A278355 n).toNat)

end

end A338156.P16549194873346178923

/-! ## A338156.P2396975076361621272

`A334442(A255021(n+1)%A122111(n+1))`
-/

namespace A338156.P2396975076361621272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334442 (Int.tmod (A255021 (n + 1)) (A122111 (n + 1))).toNat

end

end A338156.P2396975076361621272

/-! ## A338156.P3360794858759217734

`gcd(A091287(A091310(n+1)), A194976(n+1))`
-/

namespace A338156.P3360794858759217734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A091287 (A091310 (n + 1)).toNat) (A194976 (n + 1))

end

end A338156.P3360794858759217734

/-! ## A338156.P2163311960237955355

`gcd(A325032(2*n+1), A384583(A187224(2*n+5)))`
-/

namespace A338156.P2163311960237955355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A325032 (2 * n + 1)) (A384583 (A187224 (2 * n + 5)).toNat)

end

end A338156.P2163311960237955355

/-!
# A338157: Numbers that follow from the alternating series a(n) = d(1) - d(2) + d(3) -d(4) + ... + (-1)^(n+1) d(n), where d(k) denotes the k-th term of the digit sequence of the Golden Ratio.

The programs for A338157, there is no canonical definition to state claims against.
-/

/-! ## A338157.P1863795726012506294

`∑[(-1)^n*floor(ϕ*10^n)%10]`
-/

namespace A338157.P1863795726012506294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * Int.tmod ⌊Real.goldenRatio * (10 ^ n : ℝ)⌋ 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338157.P1863795726012506294

/-! ## A338157.P14798541749342028954

`∑[(-1)^n*A001622(n)]`
-/

namespace A338157.P14798541749342028954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A001622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338157.P14798541749342028954

/-! ## A338157.P8923089290457681432

`∑[(-1)^n*A098369(∑[n])]`
-/

namespace A338157.P8923089290457681432
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A098369 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338157.P8923089290457681432

/-! ## A338157.P6256148766276391888

`∑[(-1)^n*A104457(n)]-1`
-/

namespace A338157.P6256148766276391888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A104457 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A338157.P6256148766276391888

/-! ## A338157.P12877075823208890929

`∑[(-1)^n*A094214(abs(1-n))]`
-/

namespace A338157.P12877075823208890929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A094214 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338157.P12877075823208890929

/-! ## A338157.P17821953412333899332

`∑[A094214(abs(n-1))/(-1)^n]`
-/

namespace A338157.P17821953412333899332
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094214 |(n : ℤ) - 1|.toNat : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338157.P17821953412333899332

/-! ## A338157.P16247967766834827760

`∑[(9-A109866(n+1))*(-1)^n]`
-/

namespace A338157.P16247967766834827760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 - A109866 (n + 1)) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338157.P16247967766834827760

/-! ## A338157.P4111127445286926836

`∑[A001622(n)*A033999(n)]`
-/

namespace A338157.P4111127445286926836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001622 (n + 1) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338157.P4111127445286926836

/-! ## A338157.P9463623928971047358

`∑[A001622(n)*A087960(n²)]`
-/

namespace A338157.P9463623928971047358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001622 (n + 1) * A087960 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338157.P9463623928971047358

/-!
# A338159: The least number which can be represented as a product of the greatest number of distinct positive integers in exactly n ways.

The programs for A338159, there is no canonical definition to state claims against.
-/

/-! ## A338159.P1198054903422065543

`filter[A077566(2*n+1), A276394(#)]`
-/

namespace A338159.P1198054903422065543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077566 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276394 (f1 j).toNat = 1) n)

end

end A338159.P1198054903422065543

/-! ## A338159.P10088271872692795726

`A298031(n)*A299701(A337010(n))`
-/

namespace A338159.P10088271872692795726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298031 n * A299701 (A337010 n).toNat

end

end A338159.P10088271872692795726

/-!
# A338160: Number of ways to represent n as a product of the greatest number of distinct factors.

The programs for A338160, there is no canonical definition to state claims against.
-/

/-! ## A338160.P10412494929728788161

`∑{e}[A007837(A045778(n+1)+1)+1, #]`
-/

namespace A338160.P10412494929728788161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007837 (A045778 (n + 1) + 1).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A338160.P10412494929728788161

/-! ## A338160.P15793371624868918956

`A332288(∏{e}[1+n, A007055(#)+1])`
-/

namespace A338160.P15793371624868918956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332288 (∏ p ∈ Nat.primeFactors (f1 n), (A007055 (Nat.factorization (f1 n) p) + 1)).toNat

end

end A338160.P15793371624868918956

/-! ## A338160.P14938941681172909998

`A035170(A045778(n+1)%A239933(n+1))`
-/

namespace A338160.P14938941681172909998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035170 (Int.tmod (A045778 (n + 1)) (A239933 (n + 1))).toNat

end

end A338160.P14938941681172909998

/-! ## A338160.P8576738115733812122

`A008480(A000005(n+1)^A270419(n+4))`
-/

namespace A338160.P8576738115733812122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (SequenceMachineLib.roundAway ((A000005 (n + 1) : ℚ) ^ (A270419 (n + 4) : ℤ))).toNat

end

end A338160.P8576738115733812122

/-! ## A338160.P951554097588409963

`A303707(A000005(n+1)%A069246(3*n+1))`
-/

namespace A338160.P951554097588409963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303707 (Int.tmod (A000005 (n + 1)) (A069246 (3 * n + 1))).toNat

end

end A338160.P951554097588409963

/-! ## A338160.P16582798686953499884

`A335450(A335453(n+2)+A000005(n+1))`
-/

namespace A338160.P16582798686953499884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335450 (A335453 (n + 2) + A000005 (n + 1)).toNat

end

end A338160.P16582798686953499884

/-!
# A338162: Number of ways to write 4*n + 1 as x^2 + y^2 + z^2 + w^2 with x^2 + 7*y^2 = 2^k for some k = 0,1,2,..., where x, y, z, w are nonnegative integers with z <= w.

The programs for A338162, there is no canonical definition to state claims against.
-/

/-! ## A338162.P5527246520545033642

`A001222(lcm(A005767(n+1), A008998(n)))`
-/

namespace A338162.P5527246520545033642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.lcm (A005767 (n + 1)) (A008998 n))

end

end A338162.P5527246520545033642

/-! ## A338162.P9996484789666877528

`A000120(lcm(A014217(n), A096909(2*(n+2))))`
-/

namespace A338162.P9996484789666877528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.lcm (A014217 n) (A096909 (2 * (n + 2))))

end

end A338162.P9996484789666877528

/-! ## A338162.P4119098010471021357

`A348772(lt[A372980(3*n+2), A225118(2*(n+1))])`
-/

namespace A338162.P4119098010471021357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372980 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225118 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348772 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A338162.P4119098010471021357

/-!
# A338163: O.g.f. A(x) satisfies: A(x) = 1 + Integral (x/A(x)^5)' / (x/A(x)^9)' dx.

The programs for A338163, there is no canonical definition to state claims against.
-/

/-! ## A338163.P8145108802133001071

`A292728(2^(n+1)+1)-n`
-/

namespace A338163.P8145108802133001071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292728 (2 ^ (n + 1) + 1) - (n : ℤ)

end

end A338163.P8145108802133001071

/-!
# A338164: Dirichlet g.f.: (zeta(s-2) / zeta(s))^2.

The programs for A338164, the canonical program `A338164.P17459768937475414766` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338164 has offset 1).

The definition of A338164 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A321322, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A338164.P17459768937475414766

`∑{d}[n+1, #²*A321322((n+1)/#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A338164

/-- `∑{d}[n+1, #²*A321322((n+1)/#)]` -/
def P17459768937475414766.Spec : Prop :=
  ∀ n, P17459768937475414766.a n = A338164 (n + 1)

theorem P17459768937475414766.correct : P17459768937475414766.Spec := by
  intro n
  simp only [A338164, Nat.add_sub_cancel]

end A338164

/-! ## A338164.P14810153117719804408

`∑{d}[n+1, #²*A000005(#)*A007427((n+1)/#)]`
-/

namespace A338164.P14810153117719804408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d ^ 2 : ℤ) * A000005 d * A007427 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P14810153117719804408

namespace A338164

/-- `∑{d}[n+1, #²*A000005(#)*A007427((n+1)/#)]` -/
def P14810153117719804408.Spec : Prop :=
  ∀ n, P14810153117719804408.a n = A338164 (n + 1)

end A338164

/-! ## A338164.P7873539205622448732

`A007434(n+1)/(n+1)*A322577(n+1)`
-/

namespace A338164.P7873539205622448732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007434 (n + 1) : ℚ) / (n + 1 : ℚ) * (A322577 (n + 1) : ℚ)

end

end A338164.P7873539205622448732

namespace A338164

/-- `A007434(n+1)/(n+1)*A322577(n+1)` -/
def P7873539205622448732.Spec : Prop :=
  ∀ n, P7873539205622448732.a n = (A338164 (n + 1) : ℚ)

end A338164

/-! ## A338164.P14438336829278191188

`∑{d}[n+1, A007434(#)*A007434((n+1)/#)]`
-/

namespace A338164.P14438336829278191188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007434 d * A007434 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P14438336829278191188

namespace A338164

/-- `∑{d}[n+1, A007434(#)*A007434((n+1)/#)]` -/
def P14438336829278191188.Spec : Prop :=
  ∀ n, P14438336829278191188.a n = A338164 (n + 1)

end A338164

/-! ## A338164.P17006398966591208624

`∑{d}[n+1, A007427(#)*A034714((n+1)/#)]`
-/

namespace A338164.P17006398966591208624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A034714 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P17006398966591208624

namespace A338164

/-- `∑{d}[n+1, A007427(#)*A034714((n+1)/#)]` -/
def P17006398966591208624.Spec : Prop :=
  ∀ n, P17006398966591208624.a n = A338164 (n + 1)

end A338164

/-! ## A338164.P2872676038417997267

`∑{d}[n+1, A063445(#)*A069097((n+1)/#)]`
-/

namespace A338164.P2872676038417997267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063445 d * A069097 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P2872676038417997267

namespace A338164

/-- `∑{d}[n+1, A063445(#)*A069097((n+1)/#)]` -/
def P2872676038417997267.Spec : Prop :=
  ∀ n, P2872676038417997267.a n = A338164 (n + 1)

end A338164

/-! ## A338164.P8870499963933237219

`∑{d}[n+1, A002618(#)*A341772((n+1)/#)]`
-/

namespace A338164.P8870499963933237219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002618 d * A341772 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P8870499963933237219

namespace A338164

/-- `∑{d}[n+1, A002618(#)*A341772((n+1)/#)]` -/
def P8870499963933237219.Spec : Prop :=
  ∀ n, P8870499963933237219.a n = A338164 (n + 1)

end A338164

/-! ## A338164.P18034183985677825977

`∑{d}[n+1, A007428(#)*A360429((n+1)/#)]`
-/

namespace A338164.P18034183985677825977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007428 d * A360429 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P18034183985677825977

namespace A338164

/-- `∑{d}[n+1, A007428(#)*A360429((n+1)/#)]` -/
def P18034183985677825977.Spec : Prop :=
  ∀ n, P18034183985677825977.a n = A338164 (n + 1)

end A338164

/-! ## A338164.P1882961493424864812

`∑{d}[n+1, A008683(#)*A360428((n+1)/#)]`
-/

namespace A338164.P1882961493424864812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A360428 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P1882961493424864812

namespace A338164

/-- `∑{d}[n+1, A008683(#)*A360428((n+1)/#)]` -/
def P1882961493424864812.Spec : Prop :=
  ∀ n, P1882961493424864812.a n = A338164 (n + 1)

end A338164

/-! ## A338164.P9656246326590409172

`∑{d}[n+1, A143275(#)*A373059((n+1)/#)]`
-/

namespace A338164.P9656246326590409172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A143275 d * A373059 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P9656246326590409172

namespace A338164

/-- `∑{d}[n+1, A143275(#)*A373059((n+1)/#)]` -/
def P9656246326590409172.Spec : Prop :=
  ∀ n, P9656246326590409172.a n = A338164 (n + 1)

end A338164

/-! ## A338164.P17066351456648636097

`∑{d}[n+1, A247343(#)*A328490((n+1)/#)]`
-/

namespace A338164.P17066351456648636097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A247343 d * A328490 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338164.P17066351456648636097

namespace A338164

/-- `∑{d}[n+1, A247343(#)*A328490((n+1)/#)]` -/
def P17066351456648636097.Spec : Prop :=
  ∀ n, P17066351456648636097.a n = A338164 (n + 1)

end A338164

/-!
# A338165: Dirichlet g.f.: (zeta(s-3) / zeta(s))^2.

The programs for A338165, the canonical program `A338165.P15522451946904584631` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338165 has offset 1).

The definition of A338165 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338165.P15522451946904584631

`∑{d}[n+1, #^3*A000005(#)*A007427((n+1)/#)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A338165

/-- `∑{d}[n+1, #^3*A000005(#)*A007427((n+1)/#)]` -/
def P15522451946904584631.Spec : Prop :=
  ∀ n, P15522451946904584631.a n = A338165 (n + 1)

theorem P15522451946904584631.correct : P15522451946904584631.Spec := by
  intro n
  simp only [A338165, Nat.add_sub_cancel]

end A338165

/-! ## A338165.P14176460917609793064

`∑{d}[n+1, A059376(#)*A059376((n+1)/#)]`
-/

namespace A338165.P14176460917609793064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A059376 d * A059376 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338165.P14176460917609793064

namespace A338165

/-- `∑{d}[n+1, A059376(#)*A059376((n+1)/#)]` -/
def P14176460917609793064.Spec : Prop :=
  ∀ n, P14176460917609793064.a n = A338165 (n + 1)

end A338165

/-! ## A338165.P17014881338940813123

`∑{d}[n+1, A008683(#)*A372928((n+1)/#)]`
-/

namespace A338165.P17014881338940813123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A372928 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338165.P17014881338940813123

namespace A338165

/-- `∑{d}[n+1, A008683(#)*A372928((n+1)/#)]` -/
def P17014881338940813123.Spec : Prop :=
  ∀ n, P17014881338940813123.a n = A338165 (n + 1)

end A338165

/-! ## A338165.P8330913596448352248

`∑{d}[n+1, A007427(#)*A386012((n+1)/#)]`
-/

namespace A338165.P8330913596448352248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A386012 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A338165.P8330913596448352248

namespace A338165

/-- `∑{d}[n+1, A007427(#)*A386012((n+1)/#)]` -/
def P8330913596448352248.Spec : Prop :=
  ∀ n, P8330913596448352248.a n = A338165 (n + 1)

end A338165

/-!
# A338169: A list of all finite sequences of distinct positive integers sorted by their maximum value, then lexicographically.

The programs for A338169, there is no canonical definition to state claims against.
-/

/-! ## A338169.P4431902104415863366

`A327239(A154228(n)+A001583(n+1))`
-/

namespace A338169.P4431902104415863366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327239 (A154228 n + A001583 (n + 1)).toNat

end

end A338169.P4431902104415863366

/-! ## A338169.P3898289668184863359

`A322156(∑[A000034(A001630(n))])`
-/

namespace A338169.P3898289668184863359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A001630 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322156 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A338169.P3898289668184863359

/-! ## A338169.P17657199294756290764

`A001221(or(A056040(n), A350545(n+1)))`
-/

namespace A338169.P17657199294756290764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.lor (A056040 n) (A350545 (n + 1))).toNat

end

end A338169.P17657199294756290764

/-! ## A338169.P10911419420366934003

`gcd(A167831(2*n+1), A338253(A024723(n+2)))`
-/

namespace A338169.P10911419420366934003
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167831 (2 * n + 1)) (A338253 (A024723 (n + 2)).toNat)

end

end A338169.P10911419420366934003

/-! ## A338169.P1488313914089550241

`A115575(A115580(2*n+3)+A004760(2*n+3))`
-/

namespace A338169.P1488313914089550241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115575 (A115580 (2 * n + 3) + A004760 (2 * n + 3)).toNat

end

end A338169.P1488313914089550241

/-!
# A338170: a(n) is the number of divisors d of n such that tau(d) divides sigma(d).

The programs for A338170, the canonical program `A338170.P13165122864049220146` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338170 has offset 1).

The definition of A338170 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A338170.P13165122864049220146

`∑{d}[n+1, A245656(#)]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A338170

/-- `∑{d}[n+1, A245656(#)]` -/
def P13165122864049220146.Spec : Prop :=
  ∀ n, P13165122864049220146.a n = A338170 (n + 1)

theorem P13165122864049220146.correct : P13165122864049220146.Spec := by
  intro n
  simp only [A338170, Nat.add_sub_cancel]

end A338170

/-! ## A338170.P6199425145362085311

`∑{d}[n+1, A000007(A054025(#))]`
-/

namespace A338170.P6199425145362085311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000007 (A054025 d).toNat

end

end A338170.P6199425145362085311

namespace A338170

/-- `∑{d}[n+1, A000007(A054025(#))]` -/
def P6199425145362085311.Spec : Prop :=
  ∀ n, P6199425145362085311.a n = A338170 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6199425145362085311.correct : P6199425145362085311.Spec := by
  sequence_tactic Tactics.offset_window_closers [A338170] [A338170.P6199425145362085311.f1, A338170.P6199425145362085311.a, A338170.P13165122864049220146.f1, A338170.P13165122864049220146.a] []

end A338170

/-! ## A338170.P1495676779328232853

`A086435(2*A338172(n+1))`
-/

namespace A338170.P1495676779328232853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086435 (2 * A338172 (n + 1)).toNat

end

end A338170.P1495676779328232853

namespace A338170

/-- `A086435(2*A338172(n+1))` -/
def P1495676779328232853.Spec : Prop :=
  ∀ n, P1495676779328232853.a n = A338170 (n + 1)

end A338170

/-! ## A338170.P12710381652642585068

`A034444(n+1)-A134022(A158928(n+1))`
-/

namespace A338170.P12710381652642585068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1) - A134022 (A158928 (n + 1)).toNat

end

end A338170.P12710381652642585068

namespace A338170

/-- `A034444(n+1)-A134022(A158928(n+1))` -/
def P12710381652642585068.Spec : Prop :=
  ∀ n, P12710381652642585068.a n = A338170 (n + 1)

end A338170

/-! ## A338170.P17607527319158830006

`A001221(2*(n+1)*A239448(n+1))`
-/

namespace A338170.P17607527319158830006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 ((2 * (n + 1) : ℤ) * A239448 (n + 1)).toNat

end

end A338170.P17607527319158830006

namespace A338170

/-- `A001221(2*(n+1)*A239448(n+1))` -/
def P17607527319158830006.Spec : Prop :=
  ∀ n, P17607527319158830006.a n = A338170 (n + 1)

end A338170

/-!
# A338171: a(n) is the sum of those divisors d of n such that tau(d) divides sigma(d).

The programs for A338171, the canonical program `A338171.P10783673245365028615` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338171 has offset 1).

The definition of A338171 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A338171.P10783673245365028615

`∑{d}[n+1, #*A245656(#)]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A338171

/-- `∑{d}[n+1, #*A245656(#)]` -/
def P10783673245365028615.Spec : Prop :=
  ∀ n, P10783673245365028615.a n = A338171 (n + 1)

theorem P10783673245365028615.correct : P10783673245365028615.Spec := by
  intro n
  simp only [A338171, Nat.add_sub_cancel]

end A338171

/-!
# A338172: a(n) is the product of those divisors d of n such that tau(d) divides sigma(d).

The programs for A338172, there is no canonical definition to state claims against.
-/

/-! ## A338172.P2711889301048175875

`A214681(n+1)*A287957(A081593(n))`
-/

namespace A338172.P2711889301048175875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214681 (n + 1) * A287957 (A081593 n).toNat

end

end A338172.P2711889301048175875

/-! ## A338172.P9155408554951190863

`A026741(A056552(n+1)^A081652(n+1))`
-/

namespace A338172.P9155408554951190863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (SequenceMachineLib.roundAway ((A056552 (n + 1) : ℚ) ^ (A081652 (n + 1) : ℤ))).toNat

end

end A338172.P9155408554951190863

/-! ## A338172.P10811215394524069427

`gcd((n+1)*∏{p}[n+1, #], A124516(∏{p}[n+1, #]+1))`
-/

namespace A338172.P10811215394524069427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p) : ℕ) : ℤ) (A124516 (∏ p ∈ Nat.primeFactors (f2 n), p + 1))

end

end A338172.P10811215394524069427

/-! ## A338172.P2802856975359355649

`A348036(2*(n+1))^A072411(A067282(n+4))/2`
-/

namespace A338172.P2802856975359355649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348036 (2 * (n + 1)) : ℚ) ^ (A072411 (A067282 (n + 4)).toNat : ℤ) / 2

end

end A338172.P2802856975359355649

/-!
# A338175: Primes p such that (p^2+6)/5 is prime.

The programs for A338175, there is no canonical definition to state claims against.
-/

/-! ## A338175.P9657746872153838758

`p?[A110480(n+1)]`
-/

namespace A338175.P9657746872153838758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A338175.P9657746872153838758

/-! ## A338175.P4815487424824553947

`∩[A110480(n+1), A245590(n+1)]`
-/

namespace A338175.P4815487424824553947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P4815487424824553947

/-! ## A338175.P1879814081140331042

`∩[A003631(n+1), A110480(n+1)]`
-/

namespace A338175.P1879814081140331042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003631 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P1879814081140331042

/-! ## A338175.P4742058496968166564

`∩[A042993(n+1), A110480(n+1)]`
-/

namespace A338175.P4742058496968166564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P4742058496968166564

/-! ## A338175.P12070977023714824359

`∩[A003631(n+1), A245590(n+1)]`
-/

namespace A338175.P12070977023714824359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003631 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P12070977023714824359

/-! ## A338175.P15192909666198144396

`∩[A042993(n+1), A245590(n+1)]`
-/

namespace A338175.P15192909666198144396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P15192909666198144396

/-! ## A338175.P2806119108347916663

`∩[A069104(n+1), A245590(n+1)]`
-/

namespace A338175.P2806119108347916663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069104 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P2806119108347916663

/-! ## A338175.P2303617568374480855

`∩[A140971(n+1), A245590(n+1)]`
-/

namespace A338175.P2303617568374480855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140971 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P2303617568374480855

/-! ## A338175.P14284408597828779613

`∩[A110480(n+1), A380468(n+1)]`
-/

namespace A338175.P14284408597828779613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P14284408597828779613

/-! ## A338175.P1585726683473657383

`∩[A042989(n+1), A110480(n+1)]`
-/

namespace A338175.P1585726683473657383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P1585726683473657383

/-! ## A338175.P17379336922400097490

`∩[A042986(n+1), A110480(n+1)]`
-/

namespace A338175.P17379336922400097490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P17379336922400097490

/-! ## A338175.P1195496161114936482

`∩[A042991(n+1), A110480(n+1)]`
-/

namespace A338175.P1195496161114936482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P1195496161114936482

/-! ## A338175.P2539325886500375956

`∩[A045321(n+1), A110480(n+1)]`
-/

namespace A338175.P2539325886500375956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045321 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P2539325886500375956

/-! ## A338175.P12753801059613856508

`∩[A045327(n+1), A110480(n+1)]`
-/

namespace A338175.P12753801059613856508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P12753801059613856508

/-! ## A338175.P2941013705442815541

`∩[A110480(n+1), A216277(n+1)]`
-/

namespace A338175.P2941013705442815541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P2941013705442815541

/-! ## A338175.P229020037196361809

`∩[A110480(n+1), A216286(n+1)]`
-/

namespace A338175.P229020037196361809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216286 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P229020037196361809

/-! ## A338175.P14372799072586447439

`∩[A023162(n+1), A245590(n+1)]`
-/

namespace A338175.P14372799072586447439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023162 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P14372799072586447439

/-! ## A338175.P15081956384576905501

`∩[A049557(n+1), A110480(n+1)]`
-/

namespace A338175.P15081956384576905501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049557 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P15081956384576905501

/-! ## A338175.P18377629404238030709

`∩[A040179(n+1), A110480(n+1)]`
-/

namespace A338175.P18377629404238030709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P18377629404238030709

/-! ## A338175.P623108198452228835

`∩[A040161(n+1), A110480(n+1)]`
-/

namespace A338175.P623108198452228835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110480 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A338175.P623108198452228835

/-!
# A338176: G.f.: Sum_{n>=0} Product_{k=0..n-1} ( (1+x)^(n+k) - 1 ).

The programs for A338176, there is no canonical definition to state claims against.
-/

/-! ## A338176.P6827262858496820807

`A128929(n*∑[n^(n+1)]+4)`
-/

namespace A338176.P6827262858496820807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128929 (n * (∑ j ∈ Finset.range (n + 1), f1 j) + 4)

end

end A338176.P6827262858496820807

/-!
# A338177: E.g.f.: Sum_{n>=0} Product_{k=0..n-1} ( exp((n+k)*x) - 1 ).

The programs for A338177, there is no canonical definition to state claims against.
-/

/-! ## A338177.P1578807283397267096

`A101321(A234461(n)-A326449(n+4))`
-/

namespace A338177.P1578807283397267096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101321 (A234461 n - A326449 (n + 4)).toNat

end

end A338177.P1578807283397267096

/-!
# A338178: G.f.: A(x) satisfies 1 = Sum_{n>=0} Product_{k=n..2*n-1} ( (1+x)^k - A(x) ).

The programs for A338178, there is no canonical definition to state claims against.
-/

/-! ## A338178.P12323148903313240332

`A096607(n!²)`
-/

namespace A338178.P12323148903313240332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096607 (Nat.factorial n ^ 2)

end

end A338178.P12323148903313240332

/-!
# A338179: G.f.: Sum_{n>=0} x^n * Product_{k=0..n-1} ( 1 + (1+x)^(n+k) ).

The programs for A338179, there is no canonical definition to state claims against.
-/

/-! ## A338179.P3424490235200313808

`A338251(n)+A014200(A206639(n))`
-/

namespace A338179.P3424490235200313808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338251 n + A014200 (A206639 n).toNat

end

end A338179.P3424490235200313808

/-! ## A338179.P13310439433740620007

`A165707(A116713(n+1))`
-/

namespace A338179.P13310439433740620007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165707 (A116713 (n + 1)).toNat

end

end A338179.P13310439433740620007

/-!
# A338180: G.f.: Sum_{n>=0} x^n * Product_{k=0..n-1} ( 1 + (1+x)^(2*n+k) ).

The programs for A338180, there is no canonical definition to state claims against.
-/

/-! ## A338180.P17458677588186684874

`A008616(7*A275707(n))`
-/

namespace A338180.P17458677588186684874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (7 * A275707 n).toNat

end

end A338180.P17458677588186684874

/-!
# A338181: G.f.: A(x) satisfies 1 = Sum_{n>=0} Product_{k=2*n..3*n-1} ( (1+x)^k - A(x) ).

The programs for A338181, there is no canonical definition to state claims against.
-/

/-! ## A338181.P14801875500581094772

`A196839(n)+A003796(A020556(n))`
-/

namespace A338181.P14801875500581094772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196839 n + A003796 (A020556 n).toNat

end

end A338181.P14801875500581094772

/-!
# A338182: G.f.: Sum_{n>=0} x^n * Product_{k=3*n..4*n-1} (1 + (1+x)^k).

The programs for A338182, there is no canonical definition to state claims against.
-/

/-! ## A338182.P5693476894422975019

`A367263(n)+A038722(A367281(n))`
-/

namespace A338182.P5693476894422975019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367263 n + A038722 (A367281 n).toNat

end

end A338182.P5693476894422975019

/-! ## A338182.P17485668035254842255

`A287727(A203000(n))-A000001(n)`
-/

namespace A338182.P17485668035254842255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287727 (A203000 n).toNat - A000001 n

end

end A338182.P17485668035254842255

/-!
# A338183: G.f.: A(x) satisfies 1 = Sum_{n>=0} Product_{k=3*n..4*n-1} ( (1+x)^k - A(x) ).

The programs for A338183, there is no canonical definition to state claims against.
-/

/-! ## A338183.P7777260819652168971

`A287947(n)+A249331(A006153(n))`
-/

namespace A338183.P7777260819652168971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287947 n + A249331 (A006153 n).toNat

end

end A338183.P7777260819652168971

/-!
# A338184: G.f. A(x) satisfies: 1 = Sum_{n>=0} (-1)^n * x^(n*(n+1)/2) * A(x)^(n+1) /( Product_{k=1..n+1} 1 + x^k*A(x) ).

The programs for A338184, there is no canonical definition to state claims against.
-/

/-! ## A338184.P7344516683432394050

`A308182(A270561(n))`
-/

namespace A338184.P7344516683432394050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308182 (A270561 n).toNat

end

end A338184.P7344516683432394050

/-! ## A338184.P15897490038089976421

`A348351(n+1)-A025442(A035088(n))`
-/

namespace A338184.P15897490038089976421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348351 (n + 1) - A025442 (A035088 n).toNat

end

end A338184.P15897490038089976421

/-! ## A338184.P8199032279176516970

`A348351(n+1)-A348326(A348377(n))`
-/

namespace A338184.P8199032279176516970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348351 (n + 1) - A348326 (A348377 n).toNat

end

end A338184.P8199032279176516970

/-! ## A338184.P8237845550664171337

`xor(A034330(A034348(n+1)), A348351(n+1))`
-/

namespace A338184.P8237845550664171337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A034330 (A034348 (n + 1)).toNat) (A348351 (n + 1))

end

end A338184.P8237845550664171337

/-!
# A338185: G.f. A(x) satisfies: 1 = Sum_{n>=0} (-1)^n * (n+1) * x^(n*(n+1)/2) * A(x)^(n+1) /( Product_{k=1..n+1} 1 - x^k*A(x) ).

The programs for A338185, there is no canonical definition to state claims against.
-/

/-! ## A338185.P12894429523780649055

`A034887(A389439(n+1))`
-/

namespace A338185.P12894429523780649055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034887 (A389439 (n + 1)).toNat

end

end A338185.P12894429523780649055

/-! ## A338185.P14961794159278183310

`A261221(A274483(n+1))`
-/

namespace A338185.P14961794159278183310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261221 (A274483 (n + 1)).toNat

end

end A338185.P14961794159278183310

/-! ## A338185.P5935932727957675944

`A137588(A054667(n+1)+2)`
-/

namespace A338185.P5935932727957675944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137588 (A054667 (n + 1) + 2).toNat

end

end A338185.P5935932727957675944

/-!
# A338186: Expansion of g.f. 2*(1-3*x-6*x^2)/((1-x)^2*(1-9*x)).

The programs for A338186, the canonical program `A338186.P9868952434657706430` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338186 has offset 0).

The definition of A338186 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-6x-12x^2)/(1-11x+19x^2-9x^3))` (program `A338186.P9868952434657706430`, by `A338186.P9868952434657706430.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A338186.P9868952434657706430

`ogf((2-6x-12x^2)/(1-11x+19x^2-9x^3))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A338186

/-- `ogf((2-6x-12x^2)/(1-11x+19x^2-9x^3))` -/
def P9868952434657706430.Spec : Prop :=
  ∀ n, P9868952434657706430.a n = A338186 n

theorem P9868952434657706430.correct : P9868952434657706430.Spec := by
  intro n
  simp only [A338186]

end A338186

/-! ## A338186.P17091225518477564286

`(3^(2*n+1)+4*n+1)/2`
-/

namespace A338186.P17091225518477564286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (2 * n + 1) + 4 * n + 1 : ℚ) / 2

end

end A338186.P17091225518477564286

namespace A338186

/-- `(3^(2*n+1)+4*n+1)/2` -/
def P17091225518477564286.Spec : Prop :=
  ∀ n, P17091225518477564286.a n = (A338186 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17091225518477564286.correct : P17091225518477564286.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A338186, Nat.add_sub_cancel, A338186.P17091225518477564286.a, A338186.P9868952434657706430.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A338186

/-! ## A338186.P16273133945813133395

`11*a(n-1)-19*a(n-2)+9*a(n-3)` with `a(0)=2, a(1)=16, a(2)=126`
-/

namespace A338186.P16273133945813133395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 16, 126] fun n a =>
  11 * a (n - 1) - 19 * a (n - 2) + 9 * a (n - 3)

end

end A338186.P16273133945813133395

namespace A338186

/-- `11*a(n-1)-19*a(n-2)+9*a(n-3)` -/
def P16273133945813133395.Spec : Prop :=
  ∀ n, P16273133945813133395.a n = A338186 n

/-- Found by the tactic `generating_function`. -/
theorem P16273133945813133395.correct : P16273133945813133395.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A338186, Nat.add_sub_cancel, A338186.P16273133945813133395.a, A338186.P9868952434657706430.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A338186

/-! ## A338186.P3731636288839750527

`∑{#}[2*n, 3^#+1]`
-/

namespace A338186.P3731636288839750527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 ^ k + 1)

end

end A338186.P3731636288839750527

namespace A338186

/-- `∑{#}[2*n, 3^#+1]` -/
def P3731636288839750527.Spec : Prop :=
  ∀ n, (P3731636288839750527.a n : ℤ) = A338186 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3731636288839750527.correct : P3731636288839750527.Spec := by
  sequence_tactic Tactics.keepers_merged [A338186] [A338186.P3731636288839750527.f1, A338186.P3731636288839750527.a, A338186.P9868952434657706430.a] []

end A338186

/-! ## A338186.P5417703542533061511

`record[∑[3^n+1]*char[2*n]]`
-/

namespace A338186.P5417703542533061511
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (if ∃ j, f3 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A338186.P5417703542533061511

namespace A338186

/-- `record[∑[3^n+1]*char[2*n]]` -/
def P5417703542533061511.Spec : Prop :=
  ∀ n, (P5417703542533061511.a n : ℤ) = A338186 n

end A338186

/-! ## A338186.P3060295420983955318

`2*A047926(2*n)`
-/

namespace A338186.P3060295420983955318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A047926 (2 * n)

end

end A338186.P3060295420983955318

namespace A338186

/-- `2*A047926(2*n)` -/
def P3060295420983955318.Spec : Prop :=
  ∀ n, P3060295420983955318.a n = A338186 n

end A338186

/-! ## A338186.P2269142824044466761

`2*(A066443(n)+n)`
-/

namespace A338186.P2269142824044466761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A066443 n + (n : ℤ))

end

end A338186.P2269142824044466761

namespace A338186

/-- `2*(A066443(n)+n)` -/
def P2269142824044466761.Spec : Prop :=
  ∀ n, P2269142824044466761.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2269142824044466761.correct : P2269142824044466761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P2269142824044466761.a, A338186.P9868952434657706430.a] [A066443, A066443.P4391103697561392204.a]

end A338186

/-! ## A338186.P15497806721425420789

`A199560(n)+2*n`
-/

namespace A338186.P15497806721425420789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199560 n + (2 * n : ℤ)

end

end A338186.P15497806721425420789

namespace A338186

/-- `A199560(n)+2*n` -/
def P15497806721425420789.Spec : Prop :=
  ∀ n, P15497806721425420789.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15497806721425420789.correct : P15497806721425420789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P15497806721425420789.a, A338186.P9868952434657706430.a] [A199560, A199560.P13149101358202543068.a]

end A338186

/-! ## A338186.P11840571345379730909

`A378796(Δ[n²])+1`
-/

namespace A338186.P11840571345379730909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378796 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A338186.P11840571345379730909

namespace A338186

/-- `A378796(Δ[n²])+1` -/
def P11840571345379730909.Spec : Prop :=
  ∀ n, P11840571345379730909.a n = A338186 n

end A338186

/-! ## A338186.P5562387405802747469

`A233656(Δ[n²])-1`
-/

namespace A338186.P5562387405802747469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233656 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A338186.P5562387405802747469

namespace A338186

/-- `A233656(Δ[n²])-1` -/
def P5562387405802747469.Spec : Prop :=
  ∀ n, P5562387405802747469.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5562387405802747469.correct : P5562387405802747469.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P5562387405802747469.f1, A338186.P5562387405802747469.a, A338186.P9868952434657706430.a] [A233656, A233656.P9766195256551268886.a]

end A338186

/-! ## A338186.P18399214619707731510

`Δ[A004004(n)+n²]`
-/

namespace A338186.P18399214619707731510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004004 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A338186.P18399214619707731510

namespace A338186

/-- `Δ[A004004(n)+n²]` -/
def P18399214619707731510.Spec : Prop :=
  ∀ n, P18399214619707731510.a n = A338186 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18399214619707731510.correct : P18399214619707731510.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A338186, Nat.add_sub_cancel, A338186.P18399214619707731510.f1, A338186.P18399214619707731510.a, A338186.P9868952434657706430.a, A004004, A004004.P2489811422528045096.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, -6, -12] [1, -11, 19, -9] [1] [1, -11, 19, -9] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A338186

/-! ## A338186.P17515289357951692433

`∑[2*A100702(2*n)]`
-/

namespace A338186.P17515289357951692433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100702 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338186.P17515289357951692433

namespace A338186

/-- `∑[2*A100702(2*n)]` -/
def P17515289357951692433.Spec : Prop :=
  ∀ n, P17515289357951692433.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17515289357951692433.correct : P17515289357951692433.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P17515289357951692433.f1, A338186.P17515289357951692433.a, A338186.P9868952434657706430.a] [A100702, A100702.P932307620097519804.a]

end A338186

/-! ## A338186.P16790982164826541932

`∑[lcm(2, A052919(2*n))]`
-/

namespace A338186.P16790982164826541932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A052919 (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338186.P16790982164826541932

namespace A338186

/-- `∑[lcm(2, A052919(2*n))]` -/
def P16790982164826541932.Spec : Prop :=
  ∀ n, (P16790982164826541932.a n : ℤ) = A338186 n

end A338186

/-! ## A338186.P14023683750150244125

`2*(∑[A092810(n)]+n)`
-/

namespace A338186.P14023683750150244125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092810 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ))

end

end A338186.P14023683750150244125

namespace A338186

/-- `2*(∑[A092810(n)]+n)` -/
def P14023683750150244125.Spec : Prop :=
  ∀ n, P14023683750150244125.a n = A338186 n

end A338186

/-! ## A338186.P17939229304216886724

`A096053(n)+2*n+1`
-/

namespace A338186.P17939229304216886724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096053 n + (2 * n + 1 : ℤ)

end

end A338186.P17939229304216886724

namespace A338186

/-- `A096053(n)+2*n+1` -/
def P17939229304216886724.Spec : Prop :=
  ∀ n, P17939229304216886724.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17939229304216886724.correct : P17939229304216886724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P17939229304216886724.a, A338186.P9868952434657706430.a] [A096053, A096053.P13732010011741541308.a]

end A338186

/-! ## A338186.P1690453273372368236

`A007051(Δ[n²])+2*n`
-/

namespace A338186.P1690453273372368236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + (2 * n : ℤ)

end

end A338186.P1690453273372368236

namespace A338186

/-- `A007051(Δ[n²])+2*n` -/
def P1690453273372368236.Spec : Prop :=
  ∀ n, P1690453273372368236.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1690453273372368236.correct : P1690453273372368236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P1690453273372368236.f1, A338186.P1690453273372368236.a, A338186.P9868952434657706430.a] [A007051, A007051.P7538091996316338365.a]

end A338186

/-! ## A338186.P2664599191006205227

`Δ[A097137(2*n)+n²]`
-/

namespace A338186.P2664599191006205227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097137 (2 * n) + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A338186.P2664599191006205227

namespace A338186

/-- `Δ[A097137(2*n)+n²]` -/
def P2664599191006205227.Spec : Prop :=
  ∀ n, P2664599191006205227.a n = A338186 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P2664599191006205227.correct : P2664599191006205227.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A338186] [A338186.P2664599191006205227.f1, A338186.P2664599191006205227.a, A338186.P9868952434657706430.a] [A097137, A097137.P8341468863373236092.a]

end A338186

/-! ## A338186.P3258932544806852955

`∑[A079003(2*n+1)]-1`
-/

namespace A338186.P3258932544806852955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079003 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A338186.P3258932544806852955

namespace A338186

/-- `∑[A079003(2*n+1)]-1` -/
def P3258932544806852955.Spec : Prop :=
  ∀ n, P3258932544806852955.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3258932544806852955.correct : P3258932544806852955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P3258932544806852955.f1, A338186.P3258932544806852955.a, A338186.P9868952434657706430.a] [A079003, A079003.P3973055864373135510.a]

end A338186

/-! ## A338186.P3322020686420103522

`2*(A164039(2*n+1)-1)`
-/

namespace A338186.P3322020686420103522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A164039 (2 * n + 1) - 1)

end

end A338186.P3322020686420103522

namespace A338186

/-- `2*(A164039(2*n+1)-1)` -/
def P3322020686420103522.Spec : Prop :=
  ∀ n, P3322020686420103522.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3322020686420103522.correct : P3322020686420103522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P3322020686420103522.a, A338186.P9868952434657706430.a] [A164039, A164039.P1648318894588228818.a]

end A338186

/-! ## A338186.P17179133137542352957

`2*(A243513(2*n+1)-2)`
-/

namespace A338186.P17179133137542352957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A243513 (2 * n + 1) - 2)

end

end A338186.P17179133137542352957

namespace A338186

/-- `2*(A243513(2*n+1)-2)` -/
def P17179133137542352957.Spec : Prop :=
  ∀ n, P17179133137542352957.a n = A338186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17179133137542352957.correct : P17179133137542352957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338186] [A338186.P17179133137542352957.a, A338186.P9868952434657706430.a] [A243513, A243513.P18109000410806197889.f1, A243513.P18109000410806197889.a]

end A338186

/-!
# A338187: E.g.f. A(x) satisfies: A(x) = 1 + Integral (x/A(x)^3)' / (x/A(x)^4)' dx.

The programs for A338187, there is no canonical definition to state claims against.
-/

/-! ## A338187.P15045861754811872055

`A181293(A000166(n))+A082491(n)`
-/

namespace A338187.P15045861754811872055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181293 (A000166 n).toNat + A082491 n

end

end A338187.P15045861754811872055

/-! ## A338187.P8775847267031285164

`A181293(A260074(n))+A082491(n)`
-/

namespace A338187.P8775847267031285164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181293 (A260074 n).toNat + A082491 n

end

end A338187.P8775847267031285164

/-!
# A338188: E.g.f. A(x) satisfies: A(x) = 1 + Integral (x/A(x)^8)' / (x/A(x)^9)' dx.

The programs for A338188, there is no canonical definition to state claims against.
-/

/-! ## A338188.P15781411785061852883

`∑[round(a(n-1)/n)!]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=22`
-/

namespace A338188.P15781411785061852883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 22] fun n f1 =>
  Nat.factorial (SequenceMachineLib.roundAway ((f1 (n - 1) : ℚ) / (n : ℚ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A338188.P15781411785061852883

/-!
# A338189: Integers m such that A337454(m) = 1.

The programs for A338189, there is no canonical definition to state claims against.
-/

/-! ## A338189.P11751233651644927828

`eq[1, A337454(n+1)]+1`
-/

namespace A338189.P11751233651644927828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337454 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A338189.P11751233651644927828

/-! ## A338189.P4123157998103179011

`filter[2*n+1, A337454(#)]`
-/

namespace A338189.P4123157998103179011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A337454 (f1 j) = 1) n)

end

end A338189.P4123157998103179011

/-! ## A338189.P7274812920522292542

`A004442(eq[1, A337454(n+1)])`
-/

namespace A338189.P7274812920522292542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337454 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A338189.P7274812920522292542

/-! ## A338189.P10448810506895240330

`eq[A000035(n), A337454(A028310(n))]`
-/

namespace A338189.P10448810506895240330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337454 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A338189.P10448810506895240330

/-! ## A338189.P16405195666669791989

`eq[A057427(n), A337454(A028310(n))]`
-/

namespace A338189.P16405195666669791989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337454 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A338189.P16405195666669791989

/-! ## A338189.P4504548102902577998

`eq[-A337454(A028310(n)), A033999(n)]`
-/

namespace A338189.P4504548102902577998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A337454 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A338189.P4504548102902577998

/-!
# A338190: Integers m such that A337454(m) = tau(m), the number of divisors of n.

The programs for A338190, there is no canonical definition to state claims against.
-/

/-! ## A338190.P1232164171100956168

`eq[Δ[A006218(n)], A337454(n+1)]+1`
-/

namespace A338190.P1232164171100956168
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337454 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n + 1

end

end A338190.P1232164171100956168

/-! ## A338190.P5160693333297052897

`eq[A000005(n+1), A337454(n+1)]+1`
-/

namespace A338190.P5160693333297052897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337454 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A338190.P5160693333297052897

/-! ## A338190.P87712946486961837

`eq[A032741(n+1)+1, A337454(n+1)]+1`
-/

namespace A338190.P87712946486961837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337454 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A338190.P87712946486961837

/-! ## A338190.P10644282827514676501

`A000027(eq[∏{e}[n+1, #+1], A337454(n+1)]+1)`
-/

namespace A338190.P10644282827514676501
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337454 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n + 1)

end

end A338190.P10644282827514676501

/-! ## A338190.P16470137628464823778

`lt[A346607(n+1), A110632(3*n)]+1`
-/

namespace A338190.P16470137628464823778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346607 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110632 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A338190.P16470137628464823778

/-!
# A338191: a(1) = 1, a(n) is the least m not already in a(n) such that m mod 10 = decimal digital root of a(n - 1).

The programs for A338191, there is no canonical definition to state claims against.
-/

/-! ## A338191.P13461180113764547737

`A000041(A151620(n))*A340138(n+3)`
-/

namespace A338191.P13461180113764547737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A151620 n).toNat * A340138 (n + 3)

end

end A338191.P13461180113764547737

/-! ## A338191.P9181539222939638733

`A340138(n+3)+A340090(A000043(n+1))`
-/

namespace A338191.P9181539222939638733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340138 (n + 3) + A340090 (A000043 (n + 1)).toNat

end

end A338191.P9181539222939638733

/-! ## A338191.P1107306884806157621

`A340138(n+3)+A036987(A096452(n+4))`
-/

namespace A338191.P1107306884806157621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340138 (n + 3) + A036987 (A096452 (n + 4)).toNat

end

end A338191.P1107306884806157621

/-! ## A338191.P6908764948472232176

`A340138(n+3)+A296604(A340096(n+5))`
-/

namespace A338191.P6908764948472232176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340138 (n + 3) + A296604 (A340096 (n + 5)).toNat

end

end A338191.P6908764948472232176

/-! ## A338191.P18256607966459797367

`A340138(n+3)+A010052(A057468(n+1))`
-/

namespace A338191.P18256607966459797367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340138 (n + 3) + A010052 (A057468 (n + 1)).toNat

end

end A338191.P18256607966459797367

/-!
# A338192: Sum of Fibonacci and tribonacci numbers: a(n) = A000073(n) + A000045(n).

The programs for A338192, the canonical program `A338192.P8906844135182273752` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338192 has offset 0).

The definition of A338192 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000073(n)+A000045(n)` (program `A338192.P8906844135182273752`, by `A338192.P8906844135182273752.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A338192.P10833095630063237783

`ogf((x-2x^3-2x^4)/(1-2x-x^2+x^3+2x^4+x^5))`
-/

namespace A338192.P10833095630063237783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -2, -2] [1, -2, -1, 1, 2, 1] n

end

end A338192.P10833095630063237783

namespace A338192

/-- `ogf((x-2x^3-2x^4)/(1-2x-x^2+x^3+2x^4+x^5))` -/
def P10833095630063237783.Spec : Prop :=
  ∀ n, P10833095630063237783.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10833095630063237783.correct : P10833095630063237783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P10833095630063237783.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a]

end A338192

/-! ## A338192.P6898680253222432516

`2*a(n-1)+a(n-2)-a(n-3)-2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=5`
-/

namespace A338192.P6898680253222432516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 3, 5] fun n a =>
  2 * a (n - 1) + a (n - 2) - a (n - 3) - 2 * a (n - 4) - a (n - 5)

end

end A338192.P6898680253222432516

namespace A338192

/-- `2*a(n-1)+a(n-2)-a(n-3)-2*a(n-4)-a(n-5)` -/
def P6898680253222432516.Spec : Prop :=
  ∀ n, P6898680253222432516.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6898680253222432516.correct : P6898680253222432516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P6898680253222432516.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a]

end A338192

/-! ## A338192.P8906844135182273752

`A000073(n)+A000045(n)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A338192

/-- `A000073(n)+A000045(n)` -/
def P8906844135182273752.Spec : Prop :=
  ∀ n, P8906844135182273752.a n = A338192 n

theorem P8906844135182273752.correct : P8906844135182273752.Spec := by
  intro n
  simp only [A338192]

end A338192

/-! ## A338192.P14644919394786581074

`A000073(n)+abs(A236191(n))`
-/

namespace A338192.P14644919394786581074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n + |A236191 n|

end

end A338192.P14644919394786581074

namespace A338192

/-- `A000073(n)+abs(A236191(n))` -/
def P14644919394786581074.Spec : Prop :=
  ∀ n, P14644919394786581074.a n = A338192 n

end A338192

/-! ## A338192.P3692183010940801146

`A212804(n+1)+A000073(n)`
-/

namespace A338192.P3692183010940801146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 1) + A000073 n

end

end A338192.P3692183010940801146

namespace A338192

/-- `A212804(n+1)+A000073(n)` -/
def P3692183010940801146.Spec : Prop :=
  ∀ n, P3692183010940801146.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3692183010940801146.correct : P3692183010940801146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P3692183010940801146.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A212804, A212804.P11720252403142705008.a]

end A338192

/-! ## A338192.P12511621822051611580

`A000073(n)+A001611(n)-1`
-/

namespace A338192.P12511621822051611580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n + (A001611 n - 1)

end

end A338192.P12511621822051611580

namespace A338192

/-- `A000073(n)+A001611(n)-1` -/
def P12511621822051611580.Spec : Prop :=
  ∀ n, P12511621822051611580.a n = A338192 n

/-- Found by the tactic `unfold_references`. -/
theorem P12511621822051611580.correct : P12511621822051611580.Spec := by
  intro n
  simp only [A338192, Nat.add_sub_cancel, A338192.P12511621822051611580.a, A338192.P8906844135182273752.a, A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A338192

/-! ## A338192.P1039368501469521356

`A000073(n)+A157725(n)-2`
-/

namespace A338192.P1039368501469521356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n + (A157725 n - 2)

end

end A338192.P1039368501469521356

namespace A338192

/-- `A000073(n)+A157725(n)-2` -/
def P1039368501469521356.Spec : Prop :=
  ∀ n, P1039368501469521356.a n = A338192 n

/-- Found by the tactic `unfold_references`. -/
theorem P1039368501469521356.correct : P1039368501469521356.Spec := by
  intro n
  simp only [A338192, Nat.add_sub_cancel, A338192.P1039368501469521356.a, A338192.P8906844135182273752.a, A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A157725, A157725.P13486500630838488650.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A338192

/-! ## A338192.P17051052034639556897

`A053602(2*n)+A000073(n)`
-/

namespace A338192.P17051052034639556897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * n) + A000073 n

end

end A338192.P17051052034639556897

namespace A338192

/-- `A053602(2*n)+A000073(n)` -/
def P17051052034639556897.Spec : Prop :=
  ∀ n, P17051052034639556897.a n = A338192 n

end A338192

/-! ## A338192.P4281851490845756346

`A103609(2*n)+A000073(n)`
-/

namespace A338192.P4281851490845756346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (2 * n) + A000073 n

end

end A338192.P4281851490845756346

namespace A338192

/-- `A103609(2*n)+A000073(n)` -/
def P4281851490845756346.Spec : Prop :=
  ∀ n, P4281851490845756346.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4281851490845756346.correct : P4281851490845756346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P4281851490845756346.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A103609, A103609.P15544429394990847361.a]

end A338192

/-! ## A338192.P14498081024151600832

`A000073(n)+Δ[A000071(n+1)]`
-/

namespace A338192.P14498081024151600832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n + (f1 (n + 1) - f1 n)

end

end A338192.P14498081024151600832

namespace A338192

/-- `A000073(n)+Δ[A000071(n+1)]` -/
def P14498081024151600832.Spec : Prop :=
  ∀ n, P14498081024151600832.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14498081024151600832.correct : P14498081024151600832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P14498081024151600832.f1, A338192.P14498081024151600832.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000073, A000073.P7141908421961241923.a]

end A338192

/-! ## A338192.P5504721563677983856

`A000073(n)+Δ[A001611(n+1)]`
-/

namespace A338192.P5504721563677983856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n + (f1 (n + 1) - f1 n)

end

end A338192.P5504721563677983856

namespace A338192

/-- `A000073(n)+Δ[A001611(n+1)]` -/
def P5504721563677983856.Spec : Prop :=
  ∀ n, P5504721563677983856.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5504721563677983856.correct : P5504721563677983856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P5504721563677983856.f1, A338192.P5504721563677983856.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A001611, A001611.P16593652898942925329.a]

end A338192

/-! ## A338192.P4522566690057785182

`A000071(n+2)+A000073(n)-A000071(n+1)`
-/

namespace A338192.P4522566690057785182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2) + (A000073 n - A000071 (n + 1))

end

end A338192.P4522566690057785182

namespace A338192

/-- `A000071(n+2)+A000073(n)-A000071(n+1)` -/
def P4522566690057785182.Spec : Prop :=
  ∀ n, P4522566690057785182.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4522566690057785182.correct : P4522566690057785182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P4522566690057785182.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000073, A000073.P7141908421961241923.a]

end A338192

/-! ## A338192.P18153123237742706649

`A000045(n)+Δ[A192804(n)]`
-/

namespace A338192.P18153123237742706649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (f1 (n + 1) - f1 n)

end

end A338192.P18153123237742706649

namespace A338192

/-- `A000045(n)+Δ[A192804(n)]` -/
def P18153123237742706649.Spec : Prop :=
  ∀ n, P18153123237742706649.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18153123237742706649.correct : P18153123237742706649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P18153123237742706649.f1, A338192.P18153123237742706649.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A192804, A192804.P8468806043529360004.a]

end A338192

/-! ## A338192.P17501202135580653373

`A000045(n)+A354784(n)/2`
-/

namespace A338192.P17501202135580653373
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 n : ℚ) + (A354784 n : ℚ) / 2

end

end A338192.P17501202135580653373

namespace A338192

/-- `A000045(n)+A354784(n)/2` -/
def P17501202135580653373.Spec : Prop :=
  ∀ n, P17501202135580653373.a n = (A338192 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17501202135580653373.correct : P17501202135580653373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P17501202135580653373.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A354784, A354784.P12902616897900981970.a]

end A338192

/-! ## A338192.P10174681451794027455

`A000045(n)+A000213(n)-A081172(n)`
-/

namespace A338192.P10174681451794027455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A000213 n - A081172 n)

end

end A338192.P10174681451794027455

namespace A338192

/-- `A000045(n)+A000213(n)-A081172(n)` -/
def P10174681451794027455.Spec : Prop :=
  ∀ n, P10174681451794027455.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10174681451794027455.correct : P10174681451794027455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P10174681451794027455.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A000213, A000213.P15684087444544399495.a, A081172, A081172.P8597232712458185604.a]

end A338192

/-! ## A338192.P16671301111540777245

`A000045(n)+∑[A001590(n)]-A001590(n)`
-/

namespace A338192.P16671301111540777245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (∑ j ∈ Finset.range (n + 1), f1 j - A001590 n)

end

end A338192.P16671301111540777245

namespace A338192

/-- `A000045(n)+∑[A001590(n)]-A001590(n)` -/
def P16671301111540777245.Spec : Prop :=
  ∀ n, P16671301111540777245.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16671301111540777245.correct : P16671301111540777245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P16671301111540777245.f1, A338192.P16671301111540777245.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A001590, A001590.P10373931554695472874.a]

end A338192

/-! ## A338192.P11212304903671344392

`A000045(n)+A192804(n+1)-A192804(n)`
-/

namespace A338192.P11212304903671344392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A192804 (n + 1) - A192804 n)

end

end A338192.P11212304903671344392

namespace A338192

/-- `A000045(n)+A192804(n+1)-A192804(n)` -/
def P11212304903671344392.Spec : Prop :=
  ∀ n, P11212304903671344392.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11212304903671344392.correct : P11212304903671344392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P11212304903671344392.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A192804, A192804.P8468806043529360004.a]

end A338192

/-! ## A338192.P1105691611572911409

`Δ[A000071(n+1)+A000213(n)/2]`
-/

namespace A338192.P1105691611572911409
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000071 (n + 1) : ℚ) + (A000213 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A338192.P1105691611572911409

namespace A338192

/-- `Δ[A000071(n+1)+A000213(n)/2]` -/
def P1105691611572911409.Spec : Prop :=
  ∀ n, P1105691611572911409.a n = (A338192 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1105691611572911409.correct : P1105691611572911409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P1105691611572911409.f1, A338192.P1105691611572911409.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000073, A000073.P7141908421961241923.a, A000213, A000213.P15684087444544399495.a]

end A338192

/-! ## A338192.P6853621139505357925

`A000045(n)+A214899(n)-A141036(n)`
-/

namespace A338192.P6853621139505357925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A214899 n - A141036 n)

end

end A338192.P6853621139505357925

namespace A338192

/-- `A000045(n)+A214899(n)-A141036(n)` -/
def P6853621139505357925.Spec : Prop :=
  ∀ n, P6853621139505357925.a n = A338192 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6853621139505357925.correct : P6853621139505357925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A338192] [A338192.P6853621139505357925.a, A338192.P8906844135182273752.a] [A000045, A000045.P11838749114346432762.a, A000073, A000073.P7141908421961241923.a, A141036, A141036.P12016863932233638323.a, A214899, A214899.P7873589326808880822.a]

end A338192

/-!
# A338193: E.g.f. A(x) satisfies: A(x) = 1 + Integral (x/A(x))' / (x/A(x)^2)' dx.

The programs for A338193, there is no canonical definition to state claims against.
-/

/-! ## A338193.P178335691550105984

`A249816(∏[A293324(n)])`
-/

namespace A338193.P178335691550105984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249816 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A338193.P178335691550105984

/-! ## A338193.P736642535635865424

`A230240(A206830(n))+1`
-/

namespace A338193.P736642535635865424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230240 (A206830 n).toNat + 1

end

end A338193.P736642535635865424

/-!
# A338194: E.g.f. A(x) satisfies: A(x) = 1 + Integral (x/A(x))' / (x/A(x)^3)' dx.

The programs for A338194, there is no canonical definition to state claims against.
-/

/-! ## A338194.P14570067023887864855

`A023022(xor((10^n+26)/9, ∑[floor(10^n/5)]))`
-/

namespace A338194.P14570067023887864855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(10 ^ n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (Int.xor (SequenceMachineLib.roundAway ((10 ^ n + 26 : ℚ) / 9)) (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A338194.P14570067023887864855

/-!
# A338195: Numbers k such that 3/k = 1/x + 1/y has a solution with 0 < x < y < k.

The programs for A338195, there is no canonical definition to state claims against.
-/

/-! ## A338195.P12160071195880191247

`lt[1, A351532(1+n)]+1`
-/

namespace A338195.P12160071195880191247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351532 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A338195.P12160071195880191247

/-! ## A338195.P2402736051025183618

`lt[1, A351532(A028310(n))]`
-/

namespace A338195.P2402736051025183618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351532 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A338195.P2402736051025183618

/-! ## A338195.P18156812047233179503

`A020725(lt[1, A351532(1+n)])`
-/

namespace A338195.P18156812047233179503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351532 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A338195.P18156812047233179503

/-! ## A338195.P16236586723913110210

`A153152(lt[1, A351532(n+1)])`
-/

namespace A338195.P16236586723913110210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A338195.P16236586723913110210

/-! ## A338195.P8077101507664393735

`lt[1, A351532(A000007(n)+n)]`
-/

namespace A338195.P8077101507664393735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351532 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A338195.P8077101507664393735

/-!
# A338197: a(n) is the number of distinct resistances that can be obtained by a network of exactly n equal resistors, but not by any network with fewer than n equal resistors.

The programs for A338197, there is no canonical definition to state claims against.
-/

/-! ## A338197.P770574566008874888

`A180414(n+1)-A180414(n)`
-/

namespace A338197.P770574566008874888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180414 (n + 1) - A180414 n

end

end A338197.P770574566008874888

/-! ## A338197.P12737571839622562992

`Δ[A180414(n)]`
-/

namespace A338197.P12737571839622562992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180414 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A338197.P12737571839622562992

/-! ## A338197.P7243431203092185568

`record[A180414(A193592(n))]-A180414(n)`
-/

namespace A338197.P7243431203092185568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180414 (A193592 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A180414 n

end

end A338197.P7243431203092185568

/-! ## A338197.P6621451283632008677

`A180414(A077168(n))-A340921(A002998(n))`
-/

namespace A338197.P6621451283632008677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180414 (A077168 n).toNat - A340921 (A002998 n).toNat

end

end A338197.P6621451283632008677

/-! ## A338197.P4296942062473133587

`Δ[A340921(A002998(n))]`
-/

namespace A338197.P4296942062473133587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340921 (A002998 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A338197.P4296942062473133587

/-!
# A338198: Triangle read by rows, T(n,k) = ((k+1)*2^(n-k)-(k-2)*(-1)^(n-k))/3 for 0 <= k <= n.

The programs for A338198, the canonical program `A338198.P2848055383051415110` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A338198 has offset 0).

The definition of A338198 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A338198.P2848055383051415110

`((col(n)+1)*2^(row(n)-col(n))-(col(n)-2)*(-1)^(row(n)-col(n)))/3`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A338198

/-- `((col(n)+1)*2^(row(n)-col(n))-(col(n)-2)*(-1)^(row(n)-col(n)))/3` -/
def P2848055383051415110.Spec : Prop :=
  ∀ n, P2848055383051415110.a n = (A338198 n : ℚ)

end A338198

/-! ## A338198.P12336272690899798775

`A091598(n)-A126304(A266921(n+1))`
-/

namespace A338198.P12336272690899798775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091598 n - A126304 (A266921 (n + 1)).toNat

end

end A338198.P12336272690899798775

namespace A338198

/-- `A091598(n)-A126304(A266921(n+1))` -/
def P12336272690899798775.Spec : Prop :=
  ∀ n, P12336272690899798775.a n = A338198 n

end A338198

/-! ## A338198.P18078689779164057623

`A091598(n)+A016389(A022166(n))`
-/

namespace A338198.P18078689779164057623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091598 n + A016389 (A022166 n).toNat

end

end A338198.P18078689779164057623

namespace A338198

/-- `A091598(n)+A016389(A022166(n))` -/
def P18078689779164057623.Spec : Prop :=
  ∀ n, P18078689779164057623.a n = A338198 n

end A338198

/-! ## A338198.P2078941859208669834

`A091598(n)+A016389(A027336(n))`
-/

namespace A338198.P2078941859208669834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091598 n + A016389 (A027336 n).toNat

end

end A338198.P2078941859208669834

namespace A338198

/-- `A091598(n)+A016389(A027336(n))` -/
def P2078941859208669834.Spec : Prop :=
  ∀ n, P2078941859208669834.a n = A338198 n

end A338198

/-! ## A338198.P4397479981935546747

`A091598(n)-A212619(A143007(n))`
-/

namespace A338198.P4397479981935546747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091598 n - A212619 (A143007 n).toNat

end

end A338198.P4397479981935546747

namespace A338198

/-- `A091598(n)-A212619(A143007(n))` -/
def P4397479981935546747.Spec : Prop :=
  ∀ n, P4397479981935546747.a n = A338198 n

end A338198

/-!
# A338199: a(n) = v(1 + F(4*n - 3)), where F(x) = (3*x + 1)/2^v(3*x + 1), x is any odd natural number, and v(y) is the 2-adic valuation of y.

The programs for A338199, there is no canonical definition to state claims against.
-/

/-! ## A338199.P12620760503159881774

`A385507(Δ[n²])`
-/

namespace A338199.P12620760503159881774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385507 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A338199.P12620760503159881774

/-! ## A338199.P1733872043988127485

`A089309(1+3*n)`
-/

namespace A338199.P1733872043988127485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (1 + 3 * n)

end

end A338199.P1733872043988127485

/-! ## A338199.P18332756801963202070

`A337821(3*n+1)+1`
-/

namespace A338199.P18332756801963202070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337821 (3 * n + 1) + 1

end

end A338199.P18332756801963202070

/-! ## A338199.P16835566600502178412

`val(1+A067745(n+1), 2)`
-/

namespace A338199.P16835566600502178412
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + A067745 (n + 1)).toNat 2

end

end A338199.P16835566600502178412

/-! ## A338199.P16335582751112589462

`val(A153733(3*n)+2, 2)`
-/

namespace A338199.P16335582751112589462
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A153733 (3 * n) + 2).toNat 2

end

end A338199.P16335582751112589462

/-! ## A338199.P17188842119389830087

`val(A332815(3*n), 3)+1`
-/

namespace A338199.P17188842119389830087
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A332815 (3 * n)).toNat 3 + 1

end

end A338199.P17188842119389830087

/-! ## A338199.P18273230264109064678

`val(A336962(6*n+2), 2)`
-/

namespace A338199.P18273230264109064678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A336962 (6 * n + 2)).toNat 2

end

end A338199.P18273230264109064678

/-! ## A338199.P5598309231128785460

`val(A075677(Δ[n²])+1, 2)`
-/

namespace A338199.P5598309231128785460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A075677 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1).toNat 2

end

end A338199.P5598309231128785460

/-! ## A338199.P9954458410814612648

`A089310(A017581(n))`
-/

namespace A338199.P9954458410814612648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089310 (A017581 n).toNat

end

end A338199.P9954458410814612648

/-! ## A338199.P2027775529510787315

`A050603(A067745(n+1))`
-/

namespace A338199.P2027775529510787315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050603 (A067745 (n + 1)).toNat

end

end A338199.P2027775529510787315

