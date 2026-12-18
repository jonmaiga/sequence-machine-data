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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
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
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A225301: Number of solutions to rev(x^2) = rev(x)^2 with at most n digits, where the function rev(x) reverses the digits of x.

The programs for A225301, there is no canonical definition to state claims against.
-/

/-! ## A225301.P1590341879108613060

`A098690(n+1)+1`
-/

namespace A225301.P1590341879108613060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098690 (n + 1) + 1

end

end A225301.P1590341879108613060

/-! ## A225301.P10144571902744342426

`∑[A098701(n+1)]+1`
-/

namespace A225301.P10144571902744342426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A225301.P10144571902744342426

/-! ## A225301.P113129821323062110

`A020725(A098690(n+1))`
-/

namespace A225301.P113129821323062110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A098690 (n + 1)).toNat

end

end A225301.P113129821323062110

/-! ## A225301.P8528364329694353431

`A065475(∑[A098701(n+1)])`
-/

namespace A225301.P8528364329694353431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A225301.P8528364329694353431

/-!
# A225303: Primes of the form p + (product of digits of p), where p is a prime.

The programs for A225303, there is no canonical definition to state claims against.
-/

/-! ## A225303.P480784397663057074

`∪[A056709(n+1), A344466(n+1)]`
-/

namespace A225303.P480784397663057074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344466 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225303.P480784397663057074

/-! ## A225303.P6711855254121469147

`p?[A138945(2*(n+2))+A102420(n)]`
-/

namespace A225303.P6711855254121469147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138945 (2 * (n + 2)) + A102420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A225303.P6711855254121469147

/-!
# A225304: Number of nX3 -1,1 arrays such that the sum over i=1..n,j=1..3 of i*x(i,j) is zero and rows are nondecreasing (ways to put 3 thrusters pointing east or west at each of n positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225304, there is no canonical definition to state claims against.
-/

/-! ## A225304.P556106143896325557

`A225310(∑[n+3]+1)`
-/

namespace A225304.P556106143896325557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A225304.P556106143896325557

/-!
# A225305: Number of nX4 -1,1 arrays such that the sum over i=1..n,j=1..4 of i*x(i,j) is zero and rows are nondecreasing (ways to put 4 thrusters pointing east or west at each of n positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225305, there is no canonical definition to state claims against.
-/

/-! ## A225305.P5688563678051620987

`A225310(A027379(n+2))`
-/

namespace A225305.P5688563678051620987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A027379 (n + 2)).toNat

end

end A225305.P5688563678051620987

/-! ## A225305.P2503420780625832580

`A229301(A390830(n))`
-/

namespace A225305.P2503420780625832580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229301 (A390830 n).toNat

end

end A225305.P2503420780625832580

/-!
# A225306: Number of nX5 -1,1 arrays such that the sum over i=1..n,j=1..5 of i*x(i,j) is zero and rows are nondecreasing (ways to put 5 thrusters pointing east or west at each of n positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225306, there is no canonical definition to state claims against.
-/

/-! ## A225306.P7817128892704348705

`A225310(A046691(n+3))`
-/

namespace A225306.P7817128892704348705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A046691 (n + 3)).toNat

end

end A225306.P7817128892704348705

/-!
# A225307: Number of nX6 -1,1 arrays such that the sum over i=1..n,j=1..6 of i*x(i,j) is zero and rows are nondecreasing (ways to put 6 thrusters pointing east or west at each of n positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225307, there is no canonical definition to state claims against.
-/

/-! ## A225307.P11616318406608688279

`A225310(A052905(3+n))`
-/

namespace A225307.P11616318406608688279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A052905 (3 + n)).toNat

end

end A225307.P11616318406608688279

/-!
# A225308: Number of n X 7 -1,1 arrays such that the sum over i=1..n, j=1..7 of i*x(i,j) is zero and rows are nondecreasing (ways to put 7 thrusters pointing east or west at each of n positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225308, there is no canonical definition to state claims against.
-/

/-! ## A225308.P390073233638309469

`A225310(A055999(n+4))`
-/

namespace A225308.P390073233638309469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A055999 (n + 4)).toNat

end

end A225308.P390073233638309469

/-!
# A225309: Number of nX8 -1,1 arrays such that the sum over i=1..n,j=1..8 of i*x(i,j) is zero and rows are nondecreasing (ways to put 8 thrusters pointing east or west at each of n positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225309, there is no canonical definition to state claims against.
-/

/-! ## A225309.P12065258695630432368

`A225310(C(n+8, 2)+n+1)`
-/

namespace A225309.P12065258695630432368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (Nat.choose (n + 8) 2 + n + 1)

end

end A225309.P12065258695630432368

/-!
# A225311: Number of 4 X n -1,1 arrays such that the sum over i=1..4,j=1..n of i*x(i,j) is zero and rows are nondecreasing (ways to put n thrusters pointing east or west at each of 4 positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225311, the canonical program `A225311.P17165674832485001937` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225311 has offset 1).

The definition of A225311 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A225311.P4020300746228417946

`ogf((2+5x+7x^2+8x^3+5x^4+4x^5+x^6+2x^7+x^8-x^9)/(1-x-x^2+2x^5-x^8-x^9+x^10))`
-/

namespace A225311.P4020300746228417946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5, 7, 8, 5, 4, 1, 2, 1, -1] [1, -1, -1, 0, 0, 2, 0, 0, -1, -1, 1] n

end

end A225311.P4020300746228417946

namespace A225311

/-- `ogf((2+5x+7x^2+8x^3+5x^4+4x^5+x^6+2x^7+x^8-x^9)/(1-x-x^2+2x^5-x^8-x^9+x^10))` -/
def P4020300746228417946.Spec : Prop :=
  ∀ n, P4020300746228417946.a n = A225311 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4020300746228417946.correct : P4020300746228417946.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A225311, Nat.add_sub_cancel, A225311.P4020300746228417946.a, A225311.P17165674832485001937.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A225311

/-! ## A225311.P17165674832485001937

`a(n-1)+a(n-2)-2*a(n-5)+a(n-8)+a(n-9)-a(n-10)` with `a(0)=2, a(1)=7, a(2)=16, a(3)=31, a(4)=52, a(5)=83, a(6)=122, a(7)=175, a(8)=238, a(9)=317`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225311

/-- `a(n-1)+a(n-2)-2*a(n-5)+a(n-8)+a(n-9)-a(n-10)` -/
def P17165674832485001937.Spec : Prop :=
  ∀ n, P17165674832485001937.a n = A225311 (n + 1)

theorem P17165674832485001937.correct : P17165674832485001937.Spec := by
  intro n
  simp only [A225311, Nat.add_sub_cancel]

end A225311

/-! ## A225311.P5248620803122972760

`A225310(A052905(n)+9)`
-/

namespace A225311.P5248620803122972760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A052905 n + 9).toNat

end

end A225311.P5248620803122972760

namespace A225311

/-- `A225310(A052905(n)+9)` -/
def P5248620803122972760.Spec : Prop :=
  ∀ n, P5248620803122972760.a n = A225311 (n + 1)

end A225311

/-!
# A225312: Number of 5 X n -1,1 arrays such that the sum over i=1..5,j=1..n of i*x(i,j) is zero and rows are nondecreasing (ways to put n thrusters pointing east or west at each of 5 positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225312, there is no canonical definition to state claims against.
-/

/-! ## A225312.P5813003490230903491

`A225310(A167499(n+3))`
-/

namespace A225312.P5813003490230903491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A167499 (n + 3)).toNat

end

end A225312.P5813003490230903491

/-!
# A225313: Number of 6Xn -1,1 arrays such that the sum over i=1..6,j=1..n of i*x(i,j) is zero and rows are nondecreasing (ways to put n thrusters pointing east or west at each of 6 positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225313, there is no canonical definition to state claims against.
-/

/-! ## A225313.P3888517514770908783

`A225310(A167499(n+4)+1)`
-/

namespace A225313.P3888517514770908783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A167499 (n + 4) + 1).toNat

end

end A225313.P3888517514770908783

/-!
# A225314: Number of 7Xn -1,1 arrays such that the sum over i=1..7,j=1..n of i*x(i,j) is zero and rows are nondecreasing (ways to put n thrusters pointing east or west at each of 7 positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225314, there is no canonical definition to state claims against.
-/

/-! ## A225314.P15603197350659804643

`A225310(A167499(n+5)+2)`
-/

namespace A225314.P15603197350659804643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A167499 (n + 5) + 2).toNat

end

end A225314.P15603197350659804643

/-!
# A225315: Number of 8Xn -1,1 arrays such that the sum over i=1..8,j=1..n of i*x(i,j) is zero and rows are nondecreasing (ways to put n thrusters pointing east or west at each of 8 positions 1..n distance from the hinge of a south-pointing gate without turning the gate).

The programs for A225315, there is no canonical definition to state claims against.
-/

/-! ## A225315.P14712547984107049363

`A225310(A167499(n+6)+3)`
-/

namespace A225315.P14712547984107049363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A167499 (n + 6) + 3).toNat

end

end A225315.P14712547984107049363

/-!
# A225316: a(n) = practical(2^n) where practical(n) is the n-th practical number (A005153).

The programs for A225316, there is no canonical definition to state claims against.
-/

/-! ## A225316.P6754074220428693269

`A005153(A000079(n))`
-/

namespace A225316.P6754074220428693269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (A000079 n).toNat

end

end A225316.P6754074220428693269

/-! ## A225316.P10952529213348952821

`A005153(2^n)`
-/

namespace A225316.P10952529213348952821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (2 ^ n)

end

end A225316.P10952529213348952821

/-! ## A225316.P4552211191608990020

`record[A005153(A001316(n))]`
-/

namespace A225316.P4552211191608990020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (A001316 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A225316.P4552211191608990020

/-! ## A225316.P403941766455480521

`record[A005153(A048483(n))]`
-/

namespace A225316.P403941766455480521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (A048483 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A225316.P403941766455480521

/-! ## A225316.P15209776087647983406

`record[A005153(A055248(n))]`
-/

namespace A225316.P15209776087647983406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (A055248 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A225316.P15209776087647983406

/-!
# A225317: Numbers k such that 10k is a partition number.

The programs for A225317, there is no canonical definition to state claims against.
-/

/-! ## A225317.P12598711262642497230

`A000041(eq[0, A178743(n)])/10`
-/

namespace A225317.P12598711262642497230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178743 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 10

end

end A225317.P12598711262642497230

/-! ## A225317.P15932852498328352283

`A000041(lt[A178743(n), 1])/10`
-/

namespace A225317.P15932852498328352283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178743 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n) : ℚ) / 10

end

end A225317.P15932852498328352283

/-! ## A225317.P11056390572949786416

`A000041(eq[0, A000041(n)%10])/10`
-/

namespace A225317.P11056390572949786416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 n) 10

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 10

end

end A225317.P11056390572949786416

/-! ## A225317.P1455934377209658768

`A000041(lt[5, gcd(10, A000041(n))])/10`
-/

namespace A225317.P1455934377209658768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 10 (A000041 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n) : ℚ) / 10

end

end A225317.P1455934377209658768

/-! ## A225317.P12061328855335855508

`∩[A052001(n+1), A225325(n+1)]/10`
-/

namespace A225317.P12061328855335855508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225325 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 10

end

end A225317.P12061328855335855508

/-!
# A225318: Numbers n such that either prime(n-1) == -1 (mod n) or prime(n+1) == -1 (mod n) but not both.

The programs for A225318, there is no canonical definition to state claims against.
-/

/-! ## A225318.P13018852482436252724

`A354601(A068991(n+1))+A047705(n)`
-/

namespace A225318.P13018852482436252724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354601 ((A068991 (n + 1)).toNat + 10) + A047705 n

end

end A225318.P13018852482436252724

/-! ## A225318.P7136193318977056220

`A327804(A217009(n+1))+A088146(n+1)`
-/

namespace A225318.P7136193318977056220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327804 (A217009 (n + 1)).toNat + A088146 (n + 1)

end

end A225318.P7136193318977056220

/-!
# A225319: Prime numbers p such that p - (product of digits of p) is also prime.

The programs for A225319, there is no canonical definition to state claims against.
-/

/-! ## A225319.P3296791870804620159

`p?[A229221(n+1)]`
-/

namespace A225319.P3296791870804620159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A225319.P3296791870804620159

/-! ## A225319.P17817374010941587259

`p?[eq[0, A007920(A070565(n))]]`
-/

namespace A225319.P17817374010941587259
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A070565 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A225319.P17817374010941587259

/-! ## A225319.P670143488193554294

`filter[A229221(n+1), A001065(#)]`
-/

namespace A225319.P670143488193554294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001065 (f1 j).toNat = 1) n)

end

end A225319.P670143488193554294

/-! ## A225319.P11825789534041890806

`filter[A229221(1+n), A010051(#)]`
-/

namespace A225319.P11825789534041890806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A225319.P11825789534041890806

/-! ## A225319.P3896221711201037935

`filter[A229221(n+1), A080339(#)]`
-/

namespace A225319.P3896221711201037935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A225319.P3896221711201037935

/-! ## A225319.P5848345891207886049

`filter[A229221(n+1), A080545(#)]`
-/

namespace A225319.P5848345891207886049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A225319.P5848345891207886049

/-! ## A225319.P13669214285597470593

`filter[A229221(n+1), A171387(#)]`
-/

namespace A225319.P13669214285597470593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A225319.P13669214285597470593

/-! ## A225319.P13543131475583565180

`filter[A229221(n+1), A252233(#)]`
-/

namespace A225319.P13543131475583565180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j).toNat = 1) n)

end

end A225319.P13543131475583565180

/-! ## A225319.P4271964402597435856

`filter[A229221(n+1), A257531(#)]`
-/

namespace A225319.P4271964402597435856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A225319.P4271964402597435856

/-! ## A225319.P15423501156222161426

`filter[A229221(n+1), A323152(#)]`
-/

namespace A225319.P15423501156222161426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A225319.P15423501156222161426

/-!
# A225320: The number of iterations of the bi-unitary totient A116550 needed to reach 1 starting with n.

The programs for A225320, there is no canonical definition to state claims against.
-/

/-! ## A225320.P17271028906669802011

`1+a(A116550(n+1)-1)` with `a(0)=0`
-/

namespace A225320.P17271028906669802011
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (A116550 (n + 1) - 1).toNat

end

end A225320.P17271028906669802011

/-! ## A225320.P18116108302652695802

`a(Δ[A306070(abs(1-n)+1)]-1)+1` with `a(0)=0`
-/

namespace A225320.P18116108302652695802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306070 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (f1 (n + 1) - f1 n - 1).toNat + 1

end

end A225320.P18116108302652695802

/-!
# A225322: Lucky numbers that are prime powers.

The programs for A225322, there is no canonical definition to state claims against.
-/

/-! ## A225322.P18389626454975543014

`∩[A000959(n+1), A025475(n+1)]`
-/

namespace A225322.P18389626454975543014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225322.P18389626454975543014

/-! ## A225322.P8775845061578355058

`∩[A025475(n+1), A031879(n+1)]`
-/

namespace A225322.P8775845061578355058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031879 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225322.P8775845061578355058

/-! ## A225322.P907434043050209918

`∩[A031879(n+1), A134611(n+1)]`
-/

namespace A225322.P907434043050209918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031879 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225322.P907434043050209918

/-! ## A225322.P10097118387878821624

`∩[A031879(n+1), A244623(n+1)]`
-/

namespace A225322.P10097118387878821624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031879 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244623 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225322.P10097118387878821624

/-! ## A225322.P13113602552870182758

`filter[A025475(n+1), A145649(#)]`
-/

namespace A225322.P13113602552870182758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145649 (f1 j).toNat = 1) n)

end

end A225322.P13113602552870182758

/-!
# A225323: Numbers n such that 11n is a partition number.

The programs for A225323, there is no canonical definition to state claims against.
-/

/-! ## A225323.P11839589473411686046

`A225361(1+n)/11`
-/

namespace A225323.P11839589473411686046
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A225361 (1 + n) : ℚ) / 11

end

end A225323.P11839589473411686046

/-! ## A225323.P10488219701604204838

`A000041(A027827(n+1))/11`
-/

namespace A225323.P10488219701604204838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (A027827 (n + 1)).toNat : ℚ) / 11

end

end A225323.P10488219701604204838

/-! ## A225323.P1085824818502383190

`A000041(eq[0, A020919(n)])/11`
-/

namespace A225323.P1085824818502383190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020919 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 11

end

end A225323.P1085824818502383190

/-! ## A225323.P7088481487579218183

`A035444(4*A027827(n+1))/11`
-/

namespace A225323.P7088481487579218183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035444 (4 * A027827 (n + 1)).toNat : ℚ) / 11

end

end A225323.P7088481487579218183

/-! ## A225323.P13679830050173765390

`A000041(eq[0, A000041(n)%11])/11`
-/

namespace A225323.P13679830050173765390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 n) 11

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 11

end

end A225323.P13679830050173765390

/-!
# A225324: Partition numbers of the form 4k.

The programs for A225324, there is no canonical definition to state claims against.
-/

/-! ## A225324.P2438702364654325894

`A000041(A237278(n+1))`
-/

namespace A225324.P2438702364654325894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A237278 (n + 1)).toNat

end

end A225324.P2438702364654325894

/-! ## A225324.P3187668978296404347

`4*A216258(n+1)`
-/

namespace A225324.P3187668978296404347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A216258 (n + 1)

end

end A225324.P3187668978296404347

/-! ## A225324.P9870244616183414451

`filter[A000041(n), (#+1)%4]`
-/

namespace A225324.P9870244616183414451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j + 1) 4 = 1) n)

end

end A225324.P9870244616183414451

/-! ## A225324.P17292854322125428639

`A000065(lt[1, A278478(n)])+1`
-/

namespace A225324.P17292854322125428639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) + 1

end

end A225324.P17292854322125428639

/-! ## A225324.P6213997430737071867

`∪[A225358(n+1), A278196(n+1)]`
-/

namespace A225324.P6213997430737071867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278196 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225324.P6213997430737071867

/-!
# A225325: Partition numbers of the form 5k.

The programs for A225325, there is no canonical definition to state claims against.
-/

/-! ## A225325.P11396310027019123856

`5*A217725(n+1)`
-/

namespace A225325.P11396310027019123856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A217725 (n + 1)

end

end A225325.P11396310027019123856

/-! ## A225325.P12316081789215821126

`A000041(A243935(1+n))`
-/

namespace A225325.P12316081789215821126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A243935 (1 + n)).toNat

end

end A225325.P12316081789215821126

/-! ## A225325.P14751667754870088624

`A000065(A243935(A000027(n+1)))+1`
-/

namespace A225325.P14751667754870088624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 (A243935 (A000027 (n + 1)).toNat).toNat + 1

end

end A225325.P14751667754870088624

/-! ## A225325.P1505087172503743230

`A035363(2*A243935(n+1))`
-/

namespace A225325.P1505087172503743230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * A243935 (n + 1)).toNat

end

end A225325.P1505087172503743230

/-! ## A225325.P13105699149607634489

`A008587(A217725(n+1))`
-/

namespace A225325.P13105699149607634489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 (A217725 (n + 1)).toNat

end

end A225325.P13105699149607634489

/-!
# A225326: Partition numbers of the form 6k.

The programs for A225326, there is no canonical definition to state claims against.
-/

/-! ## A225326.P4243795139298541326

`6*A217726(n+1)`
-/

namespace A225326.P4243795139298541326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A217726 (n + 1)

end

end A225326.P4243795139298541326

/-! ## A225326.P4765169269013337027

`A000041(eq[0, A000041(n)%6])`
-/

namespace A225326.P4765169269013337027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 n) 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A225326.P4765169269013337027

/-! ## A225326.P11541007507253625598

`∩[A052001(n+1), A087183(n+1)]`
-/

namespace A225326.P11541007507253625598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225326.P11541007507253625598

/-! ## A225326.P15918552874417824587

`∩[2*A213179(n+1), A087183(n+1)]`
-/

namespace A225326.P15918552874417824587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225326.P15918552874417824587

/-! ## A225326.P17878625165212756314

`∩[A000041(A001560(n+1)), A087183(n+1)]`
-/

namespace A225326.P17878625165212756314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A001560 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225326.P17878625165212756314

/-! ## A225326.P8722926780384225945

`∩[A052001(n+1), A000041(A083214(n+1))]`
-/

namespace A225326.P8722926780384225945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A083214 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225326.P8722926780384225945

/-!
# A225327: Partition numbers of the form 7k.

The programs for A225327, there is no canonical definition to state claims against.
-/

/-! ## A225327.P10019011631035140849

`7*A222175(n+1)`
-/

namespace A225327.P10019011631035140849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A222175 (n + 1)

end

end A225327.P10019011631035140849

/-! ## A225327.P906237171210440630

`A000041(A243936(1+n))`
-/

namespace A225327.P906237171210440630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A243936 (1 + n)).toNat

end

end A225327.P906237171210440630

/-! ## A225327.P17354759182621160286

`A035363(2*A243936(n+1))`
-/

namespace A225327.P17354759182621160286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * A243936 (n + 1)).toNat

end

end A225327.P17354759182621160286

/-! ## A225327.P7488022273003380024

`A119620(2*A243936(n+1))`
-/

namespace A225327.P7488022273003380024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119620 (2 * A243936 (n + 1)).toNat

end

end A225327.P7488022273003380024

/-! ## A225327.P14677481457257187615

`A008589(A222175(n+1))`
-/

namespace A225327.P14677481457257187615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 (A222175 (n + 1)).toNat

end

end A225327.P14677481457257187615

/-!
# A225328: a(n) = A002426(n)^n, where A002426 is the central trinomial coefficients.

The programs for A225328, the canonical program `A225328.P14388853100062003675` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225328 has offset 0).

The definition of A225328 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A225328.P14388853100062003675

`A002426(n)^n`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A225328

/-- `A002426(n)^n` -/
def P14388853100062003675.Spec : Prop :=
  ∀ n, P14388853100062003675.a n = A225328 n

theorem P14388853100062003675.correct : P14388853100062003675.Spec := by
  intro n
  simp only [A225328]

end A225328

/-! ## A225328.P4270294382231164354

`∑{#}[n, C(n, #)*C(#, n-#)]^n`
-/

namespace A225328.P4270294382231164354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose k ((n : ℤ) - (k : ℤ)).toNat) ^ n

end

end A225328.P4270294382231164354

namespace A225328

/-- `∑{#}[n, C(n, #)*C(#, n-#)]^n` -/
def P4270294382231164354.Spec : Prop :=
  ∀ n, (P4270294382231164354.a n : ℤ) = A225328 n

end A225328

/-! ## A225328.P15033860723963211810

`((3/2)^n*∑{#}[n, (1/3)^#*C(n, #)*C(2*#, n)])^n`
-/

namespace A225328.P15033860723963211810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((3 : ℚ) / 2) ^ n * (∑ k ∈ Finset.range (f1 n + 1), ((1 : ℚ) / 3) ^ k * (Nat.choose n k : ℚ) * (Nat.choose (2 * k) n : ℚ))) ^ n

end

end A225328.P15033860723963211810

namespace A225328

/-- `((3/2)^n*∑{#}[n, (1/3)^#*C(n, #)*C(2*#, n)])^n` -/
def P15033860723963211810.Spec : Prop :=
  ∀ n, P15033860723963211810.a n = (A225328 n : ℚ)

end A225328

/-! ## A225328.P12053826539237966896

`sqrt(A168597(n))^n`
-/

namespace A225328.P12053826539237966896
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A168597 n : ℝ) ^ n

end

end A225328.P12053826539237966896

namespace A225328

/-- `sqrt(A168597(n))^n` -/
def P12053826539237966896.Spec : Prop :=
  ∀ n, P12053826539237966896.a n = (A225328 n : ℝ)

end A225328

/-! ## A225328.P3233506908784652389

`A094531(∑[n])^n`
-/

namespace A225328.P3233506908784652389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (∑ j ∈ Finset.range (n + 1), f1 j) ^ n

end

end A225328.P3233506908784652389

namespace A225328

/-- `A094531(∑[n])^n` -/
def P3233506908784652389.Spec : Prop :=
  ∀ n, P3233506908784652389.a n = A225328 n

end A225328

/-!
# A225333: Look-and-repeat: similar to look-and-say except frequency is repeated (seed 2).

The programs for A225333, there is no canonical definition to state claims against.
-/

/-! ## A225333.P9733481236797849765

`A225334(1+n)-1`
-/

namespace A225333.P9733481236797849765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225334 (1 + n) - 1

end

end A225333.P9733481236797849765

/-!
# A225334: Look-and-repeat: similar to look-and-say except frequency is repeated (seed 3).

The programs for A225334, there is no canonical definition to state claims against.
-/

/-! ## A225334.P4924892958140675874

`A225333(n+1)+1`
-/

namespace A225334.P4924892958140675874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225333 (n + 1) + 1

end

end A225334.P4924892958140675874

/-!
# A225337: Incrementally largest terms in the continued fraction of the Golomb-Dickman constant.

The programs for A225337, there is no canonical definition to state claims against.
-/

/-! ## A225337.P8046083032217979473

`record[A225336(n)]`
-/

namespace A225337.P8046083032217979473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225336 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A225337.P8046083032217979473

/-! ## A225337.P7522188283584564917

`A225336(A225363(1+n))`
-/

namespace A225337.P7522188283584564917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225336 (A225363 (1 + n)).toNat

end

end A225337.P7522188283584564917

/-!
# A225338: Number of n X 2 -1,1 arrays such that the sum over i=1..n, j=1..2 of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute 2-across galley oarsmen left-right at n fore-aft positions so that there are no turning moments on the ship).

The programs for A225338, there is no canonical definition to state claims against.
-/

/-! ## A225338.P16925291906569546021

`A225345(A000096(A028310(n)))`
-/

namespace A225338.P16925291906569546021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A000096 (A028310 n).toNat).toNat

end

end A225338.P16925291906569546021

/-! ## A225338.P14440902675963519619

`A338316(A006981(n))`
-/

namespace A225338.P14440902675963519619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338316 (A006981 n).toNat

end

end A225338.P14440902675963519619

/-! ## A225338.P8238640202421436525

`A368729(A004149(n))`
-/

namespace A225338.P8238640202421436525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368729 (A004149 n).toNat

end

end A225338.P8238640202421436525

/-! ## A225338.P12552143456758790764

`A105356(A287776(n))`
-/

namespace A225338.P12552143456758790764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105356 (A287776 n).toNat

end

end A225338.P12552143456758790764

/-! ## A225338.P4140731146471494663

`A294748(A229202(n))`
-/

namespace A225338.P4140731146471494663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294748 (A229202 n).toNat

end

end A225338.P4140731146471494663

/-!
# A225339: Number of nX3 -1,1 arrays such that the sum over i=1..n,j=1..3 of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute 3-across galley oarsmen left-right at n fore-aft positions so that there are no turning moments on the ship).

The programs for A225339, there is no canonical definition to state claims against.
-/

/-! ## A225339.P14651451682974370285

`A225345(A373663(n+1))`
-/

namespace A225339.P14651451682974370285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A373663 (n + 1)).toNat

end

end A225339.P14651451682974370285

/-! ## A225339.P2374417864032579724

`A225345(∑[n+3]+1)`
-/

namespace A225339.P2374417864032579724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A225339.P2374417864032579724

/-! ## A225339.P8929269120425154107

`A339016(A176205(n))`
-/

namespace A225339.P8929269120425154107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339016 (A176205 n).toNat

end

end A225339.P8929269120425154107

/-!
# A225340: Number of nX4 -1,1 arrays such that the sum over i=1..n,j=1..4 of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute 4-across galley oarsmen left-right at n fore-aft positions so that there are no turning moments on the ship).

The programs for A225340, there is no canonical definition to state claims against.
-/

/-! ## A225340.P10268007603101763459

`A225345(A027379(n+2))`
-/

namespace A225340.P10268007603101763459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A027379 (n + 2)).toNat

end

end A225340.P10268007603101763459

/-! ## A225340.P5042370999286243097

`A226762(A151098(n))`
-/

namespace A225340.P5042370999286243097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A151098 n).toNat

end

end A225340.P5042370999286243097

/-!
# A225341: Number of nX5 -1,1 arrays such that the sum over i=1..n,j=1..5 of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute 5-across galley oarsmen left-right at n fore-aft positions so that there are no turning moments on the ship).

The programs for A225341, there is no canonical definition to state claims against.
-/

/-! ## A225341.P8046003626900239559

`A225345(A374005(n+1))`
-/

namespace A225341.P8046003626900239559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A374005 (n + 1)).toNat

end

end A225341.P8046003626900239559

/-! ## A225341.P10836233050042686310

`A052249(A042696(n))`
-/

namespace A225341.P10836233050042686310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052249 (A042696 n).toNat

end

end A225341.P10836233050042686310

/-! ## A225341.P6741626486000099767

`A396544(A383573(n))`
-/

namespace A225341.P6741626486000099767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396544 (A383573 n).toNat

end

end A225341.P6741626486000099767

/-!
# A225342: Number of nX6 -1,1 arrays such that the sum over i=1..n,j=1..6 of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute 6-across galley oarsmen left-right at n fore-aft positions so that there are no turning moments on the ship).

The programs for A225342, there is no canonical definition to state claims against.
-/

/-! ## A225342.P13592582848360331566

`A225345(A052905(n+3))`
-/

namespace A225342.P13592582848360331566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A052905 (n + 3)).toNat

end

end A225342.P13592582848360331566

/-!
# A225343: Number of nX7 -1,1 arrays such that the sum over i=1..n,j=1..7 of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute 7-across galley oarsmen left-right at n fore-aft positions so that there are no turning moments on the ship).

The programs for A225343, there is no canonical definition to state claims against.
-/

/-! ## A225343.P6199085562617511455

`A225345(A374008(n+1))`
-/

namespace A225343.P6199085562617511455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A374008 (n + 1)).toNat

end

end A225343.P6199085562617511455

/-!
# A225344: Number of nX8 -1,1 arrays such that the sum over i=1..n,j=1..8 of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute 8-across galley oarsmen left-right at n fore-aft positions so that there are no turning moments on the ship).

The programs for A225344, there is no canonical definition to state claims against.
-/

/-! ## A225344.P17938002123899719702

`A225345(A046691(6+n)-3)`
-/

namespace A225344.P17938002123899719702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A046691 (6 + n) - 3).toNat

end

end A225344.P17938002123899719702

/-!
# A225345: T(n,k) = Number of n X k {-1,1}-arrays such that the sum over i=1..n,j=1..k of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute k-across galley oarsmen left-right at n fore-aft positions so that there are no turning moments on the ship).

The programs for A225345, there is no canonical definition to state claims against.
-/

/-! ## A225345.P6420000234553405534

`A004723(A104867(n+1))%A000005(n+1)`
-/

namespace A225345.P6420000234553405534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004723 (A104867 (n + 1)).toNat) (A000005 (n + 1))

end

end A225345.P6420000234553405534

/-! ## A225345.P6994844665814665391

`and(A006450(A042950(n)), A014587(n))`
-/

namespace A225345.P6994844665814665391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006450 (A042950 n).toNat) (A014587 n)

end

end A225345.P6994844665814665391

/-! ## A225345.P17314639033702385640

`and(A006530(A069111(n)), A051162(n))`
-/

namespace A225345.P17314639033702385640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006530 (A069111 n).toNat) (A051162 n)

end

end A225345.P17314639033702385640

/-! ## A225345.P18434565014594058563

`and(A006530(A069111(n)), A134478(n))`
-/

namespace A225345.P18434565014594058563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006530 (A069111 n).toNat) (A134478 n)

end

end A225345.P18434565014594058563

/-! ## A225345.P14040633273740178295

`and(A054238(n), A324925(A287215(n)))`
-/

namespace A225345.P14040633273740178295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054238 n) (A324925 (A287215 n).toNat)

end

end A225345.P14040633273740178295

/-!
# A225346: Number of 6Xn -1,1 arrays such that the sum over i=1..6,j=1..n of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute n-across galley oarsmen left-right at 6 fore-aft positions so that there are no turning moments on the ship).

The programs for A225346, there is no canonical definition to state claims against.
-/

/-! ## A225346.P11781828176994012057

`A225345(A000217(n+5)+6)`
-/

namespace A225346.P11781828176994012057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A000217 (n + 5) + 6).toNat

end

end A225346.P11781828176994012057

/-!
# A225347: Number of 7Xn -1,1 arrays such that the sum over i=1..7,j=1..n of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute n-across galley oarsmen left-right at 7 fore-aft positions so that there are no turning moments on the ship).

The programs for A225347, there is no canonical definition to state claims against.
-/

/-! ## A225347.P12956459026086650840

`A225345(A000124(n+6)+6)`
-/

namespace A225347.P12956459026086650840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A000124 (n + 6) + 6).toNat

end

end A225347.P12956459026086650840

/-!
# A225348: Number of 8Xn -1,1 arrays such that the sum over i=1..8,j=1..n of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute n-across galley oarsmen left-right at 8 fore-aft positions so that there are no turning moments on the ship).

The programs for A225348, there is no canonical definition to state claims against.
-/

/-! ## A225348.P16260065780664624729

`A225345(A000217(n+7)+8)`
-/

namespace A225348.P16260065780664624729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A000217 (n + 7) + 8).toNat

end

end A225348.P16260065780664624729

/-!
# A225349: Number of 9Xn -1,1 arrays such that the sum over i=1..9,j=1..n of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute n-across galley oarsmen left-right at 9 fore-aft positions so that there are no turning moments on the ship).

The programs for A225349, there is no canonical definition to state claims against.
-/

/-! ## A225349.P11155417478902579362

`A225345(A000124(n+8)+8)`
-/

namespace A225349.P11155417478902579362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A000124 (n + 8) + 8).toNat

end

end A225349.P11155417478902579362

/-!
# A225350: Number of 10Xn -1,1 arrays such that the sum over i=1..10,j=1..n of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute n-across galley oarsmen left-right at 10 fore-aft positions so that there are no turning moments on the ship).

The programs for A225350, there is no canonical definition to state claims against.
-/

/-! ## A225350.P16788617562840195655

`A225345(A166136(n+8)+4)`
-/

namespace A225350.P16788617562840195655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A166136 (n + 8) + 4).toNat

end

end A225350.P16788617562840195655

/-!
# A225351: Number of 11Xn -1,1 arrays such that the sum over i=1..11,j=1..n of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute n-across galley oarsmen left-right at 11 fore-aft positions so that there are no turning moments on the ship).

The programs for A225351, there is no canonical definition to state claims against.
-/

/-! ## A225351.P6077705043985905583

`A225345(A167499(n+9)+6)`
-/

namespace A225351.P6077705043985905583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (A167499 (n + 9) + 6).toNat

end

end A225351.P6077705043985905583

/-!
# A225352: Number of 12Xn -1,1 arrays such that the sum over i=1..12,j=1..n of i*x(i,j) is zero, the sum of x(i,j) is zero, and rows are nondecreasing (number of ways to distribute n-across galley oarsmen left-right at 12 fore-aft positions so that there are no turning moments on the ship).

The programs for A225352, there is no canonical definition to state claims against.
-/

/-! ## A225352.P3127716770313319487

`A225345(eq[23, A066657(n)])`
-/

namespace A225352.P3127716770313319487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  23

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225345 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A225352.P3127716770313319487

/-!
# A225353: Numbers having no partition into distinct squarefree divisors.

The programs for A225353, there is no canonical definition to state claims against.
-/

/-! ## A225353.P12694221432675160433

`eq[0, A225245(n)]`
-/

namespace A225353.P12694221432675160433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A225353.P12694221432675160433

/-! ## A225353.P9297204346405340246

`eq[0, A378843(n)]`
-/

namespace A225353.P9297204346405340246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378843 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A225353.P9297204346405340246

/-! ## A225353.P6394310169514040586

`lt[A225245(gcd(n, n)), 1]`
-/

namespace A225353.P6394310169514040586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 (Nat.gcd n n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A225353.P6394310169514040586

/-! ## A225353.P17454646691102855923

`lt[A225245(1+n), 1]+1`
-/

namespace A225353.P17454646691102855923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A225353.P17454646691102855923

/-! ## A225353.P6334708549042661509

`lt[A225245(A028310(n)), 1]`
-/

namespace A225353.P6334708549042661509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A225353.P6334708549042661509

/-! ## A225353.P5200835441551560925

`lt[A225245(A105570(n)), 1]`
-/

namespace A225353.P5200835441551560925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 (A105570 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A225353.P5200835441551560925

/-! ## A225353.P14626212098054326376

`lt[A225245(n), A057427(n)]`
-/

namespace A225353.P14626212098054326376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A225353.P14626212098054326376

/-! ## A225353.P706859314165212545

`lt[A225245(n), A087049(n)]`
-/

namespace A225353.P706859314165212545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A225353.P706859314165212545

/-! ## A225353.P17275508108243814468

`lt[A225245(n), acot(A000124(n))]`
-/

namespace A225353.P17275508108243814468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A000124 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P17275508108243814468

/-! ## A225353.P9702308713210439992

`lt[A225245(n), acot(A008621(n))]`
-/

namespace A225353.P9702308713210439992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A008621 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P9702308713210439992

/-! ## A225353.P17995172086956427308

`lt[A225245(n), acot(A008706(n))]`
-/

namespace A225353.P17995172086956427308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A008706 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P17995172086956427308

/-! ## A225353.P298664867235643843

`lt[A225245(n), acot(A052905(n))]`
-/

namespace A225353.P298664867235643843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A052905 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P298664867235643843

/-! ## A225353.P3680511816168696833

`lt[A225245(n), acot(A053438(n))]`
-/

namespace A225353.P3680511816168696833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A053438 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P3680511816168696833

/-! ## A225353.P18331040858090668910

`lt[A225245(n), acot(A101881(n))]`
-/

namespace A225353.P18331040858090668910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A101881 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P18331040858090668910

/-! ## A225353.P6215303773298345205

`lt[A225245(n), acot(A128918(n))]`
-/

namespace A225353.P6215303773298345205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A128918 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P6215303773298345205

/-! ## A225353.P74544305961596539

`lt[A225245(n), acot(A250120(n))]`
-/

namespace A225353.P74544305961596539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A250120 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P74544305961596539

/-! ## A225353.P1523771570469346774

`lt[A225245(n), acot(A284592(n))]`
-/

namespace A225353.P1523771570469346774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A284592 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A225353.P1523771570469346774

/-! ## A225353.P15862280474508919506

`∪[A046790(n+1), A349521(n+1)]`
-/

namespace A225353.P15862280474508919506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046790 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349521 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225353.P15862280474508919506

/-!
# A225354: Numbers that can be written as sum of distinct squarefree divisors.

The programs for A225354, there is no canonical definition to state claims against.
-/

/-! ## A225354.P14603719897040771133

`lt[acot(n), A225245(n)]`
-/

namespace A225354.P14603719897040771133
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A225354.P14603719897040771133

/-! ## A225354.P8214707613235347196

`lt[0, A225245(1+n)]+1`
-/

namespace A225354.P8214707613235347196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A225354.P8214707613235347196

/-! ## A225354.P10649958433416944573

`lt[A000007(n), A225245(n)]`
-/

namespace A225354.P10649958433416944573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A225354.P10649958433416944573

/-! ## A225354.P13003952362555408284

`lt[A000038(n), A225245(n)]`
-/

namespace A225354.P13003952362555408284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A225354.P13003952362555408284

/-! ## A225354.P11755265910150937605

`lt[1, A225245(n)+A057427(n)]`
-/

namespace A225354.P11755265910150937605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n + A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A225354.P11755265910150937605

/-! ## A225354.P16512051803420086452

`lt[1, A000124(n)*A225245(n)]`
-/

namespace A225354.P16512051803420086452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n * A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A225354.P16512051803420086452

/-! ## A225354.P6311685012023844248

`lt[1, A008706(n)*A225245(n)]`
-/

namespace A225354.P6311685012023844248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 n * A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A225354.P6311685012023844248

/-! ## A225354.P14698930822131154019

`lt[1, A052905(n)*A225245(n)]`
-/

namespace A225354.P14698930822131154019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052905 n * A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A225354.P14698930822131154019

/-! ## A225354.P2048325897870650165

`lt[1, A053438(n)*A225245(n)]`
-/

namespace A225354.P2048325897870650165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053438 n * A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A225354.P2048325897870650165

/-! ## A225354.P223712058467394695

`lt[1, A101881(n)*A225245(n)]`
-/

namespace A225354.P223712058467394695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101881 n * A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A225354.P223712058467394695

/-! ## A225354.P9979298762038930812

`lt[1, A225245(n)*A250120(n)]`
-/

namespace A225354.P9979298762038930812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n * A250120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A225354.P9979298762038930812

/-! ## A225354.P10797263563780144767

`lt[2, A225245(n)*A275725(n)]`
-/

namespace A225354.P10797263563780144767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n * A275725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A225354.P10797263563780144767

/-! ## A225354.P15241905308861020719

`lt[A028310(n), A225245(n)+n]`
-/

namespace A225354.P15241905308861020719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 n + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A225354.P15241905308861020719

/-! ## A225354.P5606356441870169984

`lt[A275947(n), n*A225245(n)]`
-/

namespace A225354.P5606356441870169984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275947 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A225245 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A225354.P5606356441870169984

/-! ## A225354.P17287184016516915661

`lt[A105570(n), (n*A225245(n))²]`
-/

namespace A225354.P17287184016516915661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A225245 n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A225354.P17287184016516915661

/-! ## A225354.P11582208812241691001

`eq[A040000(n), A040000(A225245(n))]`
-/

namespace A225354.P11582208812241691001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A225245 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A225354.P11582208812241691001

/-! ## A225354.P5683889967713775541

`eq[A040056(n), A040056(A225245(n))]`
-/

namespace A225354.P5683889967713775541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040056 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040056 (A225245 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A225354.P5683889967713775541

/-!
# A225355: a(n) = A221565(n)/4.

The programs for A225355, there is no canonical definition to state claims against.
-/

/-! ## A225355.P7467956098009434983

`A221565(n)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A225355.P7467956098009434983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221565 n : ℚ) / 4

end

end A225355.P7467956098009434983

/-! ## A225355.P9503497199253704650

`A002265(A221565(n))`
-/

namespace A225355.P9503497199253704650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A221565 n).toNat

end

end A225355.P9503497199253704650

/-! ## A225355.P8451447432406335956

`A008624(A221565(n)+1)`
-/

namespace A225355.P8451447432406335956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A221565 n + 1).toNat

end

end A225355.P8451447432406335956

/-! ## A225355.P13652456275544437937

`A025480(A221565(n)+1)`
-/

namespace A225355.P13652456275544437937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A221565 n + 1).toNat

end

end A225355.P13652456275544437937

/-! ## A225355.P17178112431393077742

`A026922(A221565(n)+1)`
-/

namespace A225355.P17178112431393077742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026922 (A221565 n + 1).toNat

end

end A225355.P17178112431393077742

/-!
# A225357: Decimal expansion of (4/7)*(43/57)^(4/3).

The programs for A225357, there is no canonical definition to state claims against.
-/

/-! ## A225357.P15474736693987923858

`A225359(n+1)`
-/

namespace A225357.P15474736693987923858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225359 (n + 1 + 1)

end

end A225357.P15474736693987923858

/-!
# A225358: Partition numbers of the form 8k.

The programs for A225358, there is no canonical definition to state claims against.
-/

/-! ## A225358.P15284284274087208774

`8*A222178(n+1)`
-/

namespace A225358.P15284284274087208774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A222178 (n + 1)

end

end A225358.P15284284274087208774

/-! ## A225358.P13834633257862974373

`A000041(lt[2, A278478(n)])`
-/

namespace A225358.P13834633257862974373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A225358.P13834633257862974373

/-! ## A225358.P13288840689212994733

`A000065(lt[2, A278478(n)])+1`
-/

namespace A225358.P13288840689212994733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) + 1

end

end A225358.P13288840689212994733

/-!
# A225360: Partition numbers of the form 9k.

The programs for A225360, there is no canonical definition to state claims against.
-/

/-! ## A225360.P7482923524361679623

`9*A222179(n+1)`
-/

namespace A225360.P7482923524361679623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A222179 (n + 1)

end

end A225360.P7482923524361679623

/-! ## A225360.P14663107295030071801

`A000041(lt[8, dr(A000041(n))])`
-/

namespace A225360.P14663107295030071801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A000041 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A225360.P14663107295030071801

/-! ## A225360.P1643270784750646750

`A008591(A222179(n+1))`
-/

namespace A225360.P1643270784750646750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 (A222179 (n + 1)).toNat

end

end A225360.P1643270784750646750

/-!
# A225361: Partition numbers of the form 11k.

The programs for A225361, there is no canonical definition to state claims against.
-/

/-! ## A225361.P5617927576257063079

`11*A225323(n+1)`
-/

namespace A225361.P5617927576257063079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A225323 (n + 1)

end

end A225361.P5617927576257063079

/-! ## A225361.P5727255858417456266

`A000041(A027827(1+n))`
-/

namespace A225361.P5727255858417456266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A027827 (1 + n)).toNat

end

end A225361.P5727255858417456266

/-! ## A225361.P8483057542169491081

`A035363(2*A027827(n+1))`
-/

namespace A225361.P8483057542169491081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * A027827 (n + 1)).toNat

end

end A225361.P8483057542169491081

/-! ## A225361.P7845797552716484071

`A119620(2*A027827(n+1))`
-/

namespace A225361.P7845797552716484071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119620 (2 * A027827 (n + 1)).toNat

end

end A225361.P7845797552716484071

/-! ## A225361.P17776177669255030062

`A035444(4*A027827(n+1))`
-/

namespace A225361.P17776177669255030062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 (4 * A027827 (n + 1)).toNat

end

end A225361.P17776177669255030062

/-!
# A225362: Numbers n with the property that there are integers k, h such that sigma(n) = k^tau(n) = tau(n)^h.

The programs for A225362, there is no canonical definition to state claims against.
-/

/-! ## A225362.P1275871340895461098

`∩[A043305(n+1), A225239(n+1)]`
-/

namespace A225362.P1275871340895461098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043305 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225239 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225362.P1275871340895461098

/-! ## A225362.P1744174859147425832

`∩[A046528(n+1), A225239(n+1)]`
-/

namespace A225362.P1744174859147425832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046528 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225239 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225362.P1744174859147425832

/-! ## A225362.P8569248558761537894

`∩[A051281(n+1), A225239(n+1)]`
-/

namespace A225362.P8569248558761537894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051281 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225239 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225362.P8569248558761537894

/-! ## A225362.P13772499687809297733

`∩[A054784(n+1), A225239(n+1)]`
-/

namespace A225362.P13772499687809297733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225239 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225362.P13772499687809297733

/-!
# A225367: Number of palindromes of length n in base 3 (A118594).

The programs for A225367, the canonical program `A225367.P6319838563113945320` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225367 has offset 1).

The definition of A225367 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A225367.P16701811271559642729

`ogf((3+2x-3x^2)/(1-3x^2))`
-/

namespace A225367.P16701811271559642729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2, -3] [1, 0, -3] n

end

end A225367.P16701811271559642729

namespace A225367

/-- `ogf((3+2x-3x^2)/(1-3x^2))` -/
def P16701811271559642729.Spec : Prop :=
  ∀ n, P16701811271559642729.a n = A225367 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16701811271559642729.correct : P16701811271559642729.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A225367, Nat.add_sub_cancel, A225367.P16701811271559642729.a, A225367.P6319838563113945320.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A225367

/-! ## A225367.P6319838563113945320

`3*a(n-2)` with `a(0)=3, a(1)=2, a(2)=6`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225367

/-- `3*a(n-2)` -/
def P6319838563113945320.Spec : Prop :=
  ∀ n, (P6319838563113945320.a n : ℤ) = A225367 (n + 1)

theorem P6319838563113945320.correct : P6319838563113945320.Spec := by
  intro n
  simp only [A225367, Nat.add_sub_cancel]

end A225367

/-! ## A225367.P1935455857567426516

`a(n-1)/3^∑[(-1)^(n+1)]` with `a(0)=3, a(1)=2`
-/

namespace A225367.P1935455857567426516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 2] fun n a =>
  a (n - 1) / (3 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A225367.P1935455857567426516

namespace A225367

/-- `a(n-1)/3^∑[(-1)^(n+1)]` -/
def P1935455857567426516.Spec : Prop :=
  ∀ n, P1935455857567426516.a n = (A225367 (n + 1) : ℚ)

end A225367

/-! ## A225367.P11079996456304763388

`a(n-2)+a(n-2)+a(n-2)` with `a(0)=3, a(1)=2, a(2)=6`
-/

namespace A225367.P11079996456304763388
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 2, 6] fun n a =>
  a (n - 2) + (a (n - 2) + a (n - 2))

end

end A225367.P11079996456304763388

namespace A225367

/-- `a(n-2)+a(n-2)+a(n-2)` -/
def P11079996456304763388.Spec : Prop :=
  ∀ n, (P11079996456304763388.a n : ℤ) = A225367 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P11079996456304763388.correct : P11079996456304763388.Spec := by
  intro n
  simp only [A225367, Nat.add_sub_cancel, A225367.P11079996456304763388.a, A225367.P6319838563113945320.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A225367

/-! ## A225367.P11688947404577409447

`(gcd(2, n)+1)*A182522(n)`
-/

namespace A225367.P11688947404577409447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n + 1 : ℤ) * A182522 n

end

end A225367.P11688947404577409447

namespace A225367

/-- `(gcd(2, n)+1)*A182522(n)` -/
def P11688947404577409447.Spec : Prop :=
  ∀ n, P11688947404577409447.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P16344121883393587265

`A038754(or(1, n))+floor(acot(n))`
-/

namespace A225367.P16344121883393587265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (Nat.lor 1 n) + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A225367.P16344121883393587265

namespace A225367

/-- `A038754(or(1, n))+floor(acot(n))` -/
def P16344121883393587265.Spec : Prop :=
  ∀ n, P16344121883393587265.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P6756751075439232702

`A068911(or(1, n))+floor(acot(n))`
-/

namespace A225367.P6756751075439232702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068911 (Nat.lor 1 n) + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A225367.P6756751075439232702

namespace A225367

/-- `A068911(or(1, n))+floor(acot(n))` -/
def P6756751075439232702.Spec : Prop :=
  ∀ n, P6756751075439232702.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P3120868349871654626

`A153339(n+1)-a(n-1)` with `a(0)=3, a(1)=2`
-/

namespace A225367.P3120868349871654626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n a =>
  A153339 (n + 1) - a (n - 1)

end

end A225367.P3120868349871654626

namespace A225367

/-- `A153339(n+1)-a(n-1)` -/
def P3120868349871654626.Spec : Prop :=
  ∀ n, P3120868349871654626.a n = A225367 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3120868349871654626.correct : P3120868349871654626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A225367] [A225367.P3120868349871654626.a, A225367.P6319838563113945320.a] [A153339, A153339.P7783239639608075471.a]

end A225367

/-! ## A225367.P1622957640156280214

`A176059(n)*A182522(n)`
-/

namespace A225367.P1622957640156280214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176059 n * A182522 n

end

end A225367.P1622957640156280214

namespace A225367

/-- `A176059(n)*A182522(n)` -/
def P1622957640156280214.Spec : Prop :=
  ∀ n, P1622957640156280214.a n = A225367 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1622957640156280214.correct : P1622957640156280214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A225367] [A225367.P1622957640156280214.a, A225367.P6319838563113945320.a] [A176059, A176059.P3242393250982034900.a, A182522, A182522.P14682687547002529594.a]

end A225367

/-! ## A225367.P18301492830743008187

`lcm(A010123(n), A038754(n))`
-/

namespace A225367.P18301492830743008187
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010123 n) (A038754 n)

end

end A225367.P18301492830743008187

namespace A225367

/-- `lcm(A010123(n), A038754(n))` -/
def P18301492830743008187.Spec : Prop :=
  ∀ n, (P18301492830743008187.a n : ℤ) = A225367 (n + 1)

end A225367

/-! ## A225367.P9245915680134762618

`lcm(A040008(n), A108411(n))`
-/

namespace A225367.P9245915680134762618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A040008 n) (A108411 n)

end

end A225367.P9245915680134762618

namespace A225367

/-- `lcm(A040008(n), A108411(n))` -/
def P9245915680134762618.Spec : Prop :=
  ∀ n, (P9245915680134762618.a n : ℤ) = A225367 (n + 1)

end A225367

/-! ## A225367.P15406265884349837564

`A117855(n+1)+A000007(n)`
-/

namespace A225367.P15406265884349837564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117855 (n + 1) + A000007 n

end

end A225367.P15406265884349837564

namespace A225367

/-- `A117855(n+1)+A000007(n)` -/
def P15406265884349837564.Spec : Prop :=
  ∀ n, P15406265884349837564.a n = A225367 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15406265884349837564.correct : P15406265884349837564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A225367] [A225367.P15406265884349837564.a, A225367.P6319838563113945320.a] [A000007, A000007.P6599383543502402472.a, A117855, A117855.P1819085015410306680.a]

end A225367

/-! ## A225367.P5016532277113448223

`A000007(n)+2*A108411(n)`
-/

namespace A225367.P5016532277113448223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A108411 n

end

end A225367.P5016532277113448223

namespace A225367

/-- `A000007(n)+2*A108411(n)` -/
def P5016532277113448223.Spec : Prop :=
  ∀ n, P5016532277113448223.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P5734959675571636384

`(A056594(n)²+2)*A182522(n)`
-/

namespace A225367.P5734959675571636384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056594 n ^ 2 + 2) * A182522 n

end

end A225367.P5734959675571636384

namespace A225367

/-- `(A056594(n)²+2)*A182522(n)` -/
def P5734959675571636384.Spec : Prop :=
  ∀ n, P5734959675571636384.a n = A225367 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5734959675571636384.correct : P5734959675571636384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A225367] [A225367.P5734959675571636384.a, A225367.P6319838563113945320.a] [A056594, A056594.P16236062631889685808.a, A182522, A182522.P14682687547002529594.a]

end A225367

/-! ## A225367.P7864194186075942579

`A117855(n+1)+A036987(2*n)`
-/

namespace A225367.P7864194186075942579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117855 (n + 1) + A036987 (2 * n)

end

end A225367.P7864194186075942579

namespace A225367

/-- `A117855(n+1)+A036987(2*n)` -/
def P7864194186075942579.Spec : Prop :=
  ∀ n, P7864194186075942579.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P12505330392986254696

`A266220(2*n)+2*A111575(2*n)`
-/

namespace A225367.P12505330392986254696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266220 (2 * n) + 2 * A111575 (2 * n)

end

end A225367.P12505330392986254696

namespace A225367

/-- `A266220(2*n)+2*A111575(2*n)` -/
def P12505330392986254696.Spec : Prop :=
  ∀ n, P12505330392986254696.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P4566865160853995864

`A266437(2*n)+2*A111575(2*n)`
-/

namespace A225367.P4566865160853995864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266437 (2 * n) + 2 * A111575 (2 * n)

end

end A225367.P4566865160853995864

namespace A225367

/-- `A266437(2*n)+2*A111575(2*n)` -/
def P4566865160853995864.Spec : Prop :=
  ∀ n, P4566865160853995864.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P9352550486762629209

`(4*(n+1)-A103517(2*n))*A111575(2*n)`
-/

namespace A225367.P9352550486762629209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * (n + 1) : ℤ) - A103517 (2 * n)) * A111575 (2 * n)

end

end A225367.P9352550486762629209

namespace A225367

/-- `(4*(n+1)-A103517(2*n))*A111575(2*n)` -/
def P9352550486762629209.Spec : Prop :=
  ∀ n, P9352550486762629209.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P1741876046097542882

`A025192(A008619(n))+A000007(n)`
-/

namespace A225367.P1741876046097542882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 (A008619 n).toNat + A000007 n

end

end A225367.P1741876046097542882

namespace A225367

/-- `A025192(A008619(n))+A000007(n)` -/
def P1741876046097542882.Spec : Prop :=
  ∀ n, P1741876046097542882.a n = A225367 (n + 1)

end A225367

/-! ## A225367.P15969570451504893894

`A102457(A000040(n+1)+2)*A108411(n)`
-/

namespace A225367.P15969570451504893894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102457 (A000040 (n + 1) + 2).toNat * A108411 n

end

end A225367.P15969570451504893894

namespace A225367

/-- `A102457(A000040(n+1)+2)*A108411(n)` -/
def P15969570451504893894.Spec : Prop :=
  ∀ n, P15969570451504893894.a n = A225367 (n + 1)

end A225367

/-!
# A225368: Number of minimal palindromic words of length n over {1,2} that begin with 1.

The programs for A225368, there is no canonical definition to state claims against.
-/

/-! ## A225368.P4382571112689987302

`runs[gcd(6, A225189(n+1))]`
-/

namespace A225368.P4382571112689987302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A225189 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A225368.P4382571112689987302

/-!
# A225372: Triangle read by rows: T(n,k) (1 <= k <= n) given by T(n, 1) = T(n,n) = 1, otherwise T(n, k) = (m*n-m*k+1)*T(n-1,k-1) + (m*k-m+1)*T(n-1,k), where m = -2.

The programs for A225372, the canonical program `A225372.P11978310388637628249` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225372 has offset 1).

The definition of A225372 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A225372.P11973613536963978423

`T(row(n)-2, col(n)-2)+T(n-2,k)-2*T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A225372.P11973613536963978423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) + SequenceMachineLib.triUp2 a n - 2 * SequenceMachineLib.triUp2Left a n

end

end A225372.P11973613536963978423

namespace A225372

/-- `T(row(n)-2, col(n)-2)+T(n-2,k)-2*T(n-2,k-1)` -/
def P11973613536963978423.Spec : Prop :=
  ∀ n, P11973613536963978423.a n = A225372 (n + 1)

end A225372

/-! ## A225372.P11978310388637628249

`(2*col(n)+1-2*row(n))*T(n-1,k-1)+(1-2*col(n))*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225372

/-- `(2*col(n)+1-2*row(n))*T(n-1,k-1)+(1-2*col(n))*T(n-1,k)` -/
def P11978310388637628249.Spec : Prop :=
  ∀ n, P11978310388637628249.a n = A225372 (n + 1)

theorem P11978310388637628249.correct : P11978310388637628249.Spec := by
  intro n
  simp only [A225372, Nat.add_sub_cancel]

end A225372

/-! ## A225372.P8341880866161287734

`A352111(A007318(n)%A217294(3*(n+1)))`
-/

namespace A225372.P8341880866161287734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352111 (Int.tmod (A007318 n) (A217294 (3 * (n + 1)))).toNat

end

end A225372.P8341880866161287734

namespace A225372

/-- `A352111(A007318(n)%A217294(3*(n+1)))` -/
def P8341880866161287734.Spec : Prop :=
  ∀ n, P8341880866161287734.a n = A225372 (n + 1)

end A225372

/-!
# A225373: a(n) = 1 + Sum_{i=0..floor(n/2)} phi(n-2*i).

The programs for A225373, the canonical program `A225373.P1027320793838939059` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225373 has offset 0).

The definition of A225373 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A106481, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A225373.P1027320793838939059

`A106481(n)+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A225373

/-- `A106481(n)+1` -/
def P1027320793838939059.Spec : Prop :=
  ∀ n, P1027320793838939059.a n = A225373 n

theorem P1027320793838939059.correct : P1027320793838939059.Spec := by
  intro n
  simp only [A225373]

end A225373

/-! ## A225373.P4498271587202415889

`a(n-2)+A000010(n)` with `a(0)=1, a(1)=2`
-/

namespace A225373.P4498271587202415889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + A000010 n

end

end A225373.P4498271587202415889

namespace A225373

/-- `a(n-2)+A000010(n)` -/
def P4498271587202415889.Spec : Prop :=
  ∀ n, P4498271587202415889.a n = A225373 n

end A225373

/-! ## A225373.P14182070882308249043

`A384710(n)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A225373.P14182070882308249043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A384710 n + a (n - 2)

end

end A225373.P14182070882308249043

namespace A225373

/-- `A384710(n)+a(n-2)` -/
def P14182070882308249043.Spec : Prop :=
  ∀ n, P14182070882308249043.a n = A225373 n

end A225373

/-! ## A225373.P15712302897094112172

`1+A005728(n)-a(n-1)` with `a(0)=1`
-/

namespace A225373.P15712302897094112172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + A005728 n - a (n - 1)

end

end A225373.P15712302897094112172

namespace A225373

/-- `1+A005728(n)-a(n-1)` -/
def P15712302897094112172.Spec : Prop :=
  ∀ n, P15712302897094112172.a n = A225373 n

end A225373

/-! ## A225373.P12295870006021557821

`A049643(n)+1-a(n-1)` with `a(0)=1`
-/

namespace A225373.P12295870006021557821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A049643 n + (1 - a (n - 1))

end

end A225373.P12295870006021557821

namespace A225373

/-- `A049643(n)+1-a(n-1)` -/
def P12295870006021557821.Spec : Prop :=
  ∀ n, P12295870006021557821.a n = A225373 n

end A225373

/-! ## A225373.P18090324919112108789

`A002088(n)+2-a(n-1)` with `a(0)=1`
-/

namespace A225373.P18090324919112108789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002088 n + (2 - a (n - 1))

end

end A225373.P18090324919112108789

namespace A225373

/-- `A002088(n)+2-a(n-1)` -/
def P18090324919112108789.Spec : Prop :=
  ∀ n, P18090324919112108789.a n = A225373 n

end A225373

/-! ## A225373.P7077947674041197696

`∑[A000010(lcm(2, n))-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A225373.P7077947674041197696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A000010 (Nat.lcm 2 n) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225373.P7077947674041197696

namespace A225373

/-- `∑[A000010(lcm(2, n))-a(n-1)]` -/
def P7077947674041197696.Spec : Prop :=
  ∀ n, P7077947674041197696.a n = A225373 n

end A225373

/-! ## A225373.P14053192316033178613

`∑[A000010(2*n-n)-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A225373.P14053192316033178613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A000010 (2 * n - n) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225373.P14053192316033178613

namespace A225373

/-- `∑[A000010(2*n-n)-a(n-1)]` -/
def P14053192316033178613.Spec : Prop :=
  ∀ n, P14053192316033178613.a n = A225373 n

end A225373

/-! ## A225373.P13398262908589466431

`A000010(gcd(n, 2*n))-round(-a(n-2))` with `a(0)=1, a(1)=2`

`round` is left out, it is the identity on integers.
-/

namespace A225373.P13398262908589466431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A000010 (Nat.gcd n (2 * n)) - (-a (n - 2))

end

end A225373.P13398262908589466431

namespace A225373

/-- `A000010(gcd(n, 2*n))-round(-a(n-2))` -/
def P13398262908589466431.Spec : Prop :=
  ∀ n, P13398262908589466431.a n = A225373 n

end A225373

/-! ## A225373.P3297172879227801470

`A092249(n+1)+1-A106477(n)`
-/

namespace A225373.P3297172879227801470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092249 (n + 1) + (1 - A106477 n)

end

end A225373.P3297172879227801470

namespace A225373

/-- `A092249(n+1)+1-A106477(n)` -/
def P3297172879227801470.Spec : Prop :=
  ∀ n, P3297172879227801470.a n = A225373 n

/-- Found by the tactic `unfold_references`. -/
theorem P3297172879227801470.correct : P3297172879227801470.Spec := by
  intro n
  simp only [A225373, Nat.add_sub_cancel, A225373.P3297172879227801470.a, A225373.P1027320793838939059.a, A092249, A092249.P8919152455619656948.f1, A092249.P8919152455619656948.a, A106477, A106477.P792080474902771144.a, A106481, A106481.P12208794138596707601.a, A091369, A091369.P1856684225925382334.f1, A091369.P1856684225925382334.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A225373

/-! ## A225373.P1159130297374401667

`A049643(n+1)-A106477(n)`
-/

namespace A225373.P1159130297374401667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049643 (n + 1) - A106477 n

end

end A225373.P1159130297374401667

namespace A225373

/-- `A049643(n+1)-A106477(n)` -/
def P1159130297374401667.Spec : Prop :=
  ∀ n, P1159130297374401667.a n = A225373 n

end A225373

/-! ## A225373.P7454911000124059620

`1+∑{#}[ceil(n/2)-1, A000010(n-2*#)]`
-/

namespace A225373.P7454911000124059620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ k ∈ Finset.range (f1 n + 1).toNat, A000010 (n - 2 * k)

end

end A225373.P7454911000124059620

namespace A225373

/-- `1+∑{#}[ceil(n/2)-1, A000010(n-2*#)]` -/
def P7454911000124059620.Spec : Prop :=
  ∀ n, P7454911000124059620.a n = A225373 n

end A225373

/-! ## A225373.P13728775054884185471

`A225531(n)-a(n-1)` with `a(0)=1`
-/

namespace A225373.P13728775054884185471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A225531 n - a (n - 1)

end

end A225373.P13728775054884185471

namespace A225373

/-- `A225531(n)-a(n-1)` -/
def P13728775054884185471.Spec : Prop :=
  ∀ n, P13728775054884185471.a n = A225373 n

end A225373

/-! ## A225373.P4778912888689329541

`A225530(n)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A225373.P4778912888689329541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A225530 n + a (n - 2)

end

end A225373.P4778912888689329541

namespace A225373

/-- `A225530(n)+a(n-2)` -/
def P4778912888689329541.Spec : Prop :=
  ∀ n, P4778912888689329541.a n = A225373 n

end A225373

/-! ## A225373.P2211982943373594386

`∑[A000010(n²)/n-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A225373.P2211982943373594386
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (A000010 (n ^ 2) : ℚ) / (n : ℚ) - f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225373.P2211982943373594386

namespace A225373

/-- `∑[A000010(n²)/n-a(n-1)]` -/
def P2211982943373594386.Spec : Prop :=
  ∀ n, P2211982943373594386.a n = (A225373 n : ℚ)

end A225373

/-! ## A225373.P14469061980252753644

`A015906(A106481(n))`
-/

namespace A225373.P14469061980252753644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015906 (A106481 n).toNat

end

end A225373.P14469061980252753644

namespace A225373

/-- `A015906(A106481(n))` -/
def P14469061980252753644.Spec : Prop :=
  ∀ n, P14469061980252753644.a n = A225373 n

end A225373

/-! ## A225373.P10053103313247063332

`A008619(2*A106481(n))`
-/

namespace A225373.P10053103313247063332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A106481 n).toNat

end

end A225373.P10053103313247063332

namespace A225373

/-- `A008619(2*A106481(n))` -/
def P10053103313247063332.Spec : Prop :=
  ∀ n, P10053103313247063332.a n = A225373 n

end A225373

/-!
# A225374: Powers of 111.

The programs for A225374, the canonical program `A225374.P15537685602837840922` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225374 has offset 0).

The definition of A225374 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A225374.anchor (n : ℕ) : A225374 n = 111 ^ n` in `Proof.A225.A225374`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A225374.P15537685602837840922

`111^n`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225374

/-- `111^n` -/
def P15537685602837840922.Spec : Prop :=
  ∀ n, (P15537685602837840922.a n : ℤ) = A225374 n

theorem P15537685602837840922.correct : P15537685602837840922.Spec := by
  intro n
  simp only [A225374]

end A225374

/-!
# A225375: Odd numbers with exactly 2 distinct prime factors.

The programs for A225375, there is no canonical definition to state claims against.
-/

/-! ## A225375.P17940147177393491799

`eq[2, A305614(n)]`
-/

namespace A225375.P17940147177393491799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305614 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A225375.P17940147177393491799

/-! ## A225375.P3533533723977400340

`fp[A346622(n+1)]+1`
-/

namespace A225375.P3533533723977400340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346622 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A225375.P3533533723977400340

/-! ## A225375.P2135026271815808917

`lt[0, A353676(n+1)]+1`
-/

namespace A225375.P2135026271815808917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A225375.P2135026271815808917

/-! ## A225375.P3746227211486819598

`eq[2, A132468(1+n)]+1`
-/

namespace A225375.P3746227211486819598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132468 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A225375.P3746227211486819598

/-! ## A225375.P11659633064891022229

`eq[2, A205745(1+n)]+1`
-/

namespace A225375.P11659633064891022229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205745 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A225375.P11659633064891022229

/-! ## A225375.P15115065331118593946

`eq[3, A048669(n+1)]+1`
-/

namespace A225375.P15115065331118593946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048669 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A225375.P15115065331118593946

/-! ## A225375.P4677781460691494284

`filter[2*n+1, A079275(#)]`
-/

namespace A225375.P4677781460691494284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079275 (f1 j) = 1) n)

end

end A225375.P4677781460691494284

/-! ## A225375.P16935862659885003308

`filter[2*n+1, A081400(#)]`
-/

namespace A225375.P16935862659885003308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A081400 (f1 j) = 1) n)

end

end A225375.P16935862659885003308

/-! ## A225375.P9665957908187541517

`filter[2*n+1, A215480(#)]`
-/

namespace A225375.P9665957908187541517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A215480 (f1 j) = 1) n)

end

end A225375.P9665957908187541517

/-! ## A225375.P14992703141574389005

`filter[2*n+1, A297155(#)]`
-/

namespace A225375.P14992703141574389005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A297155 (f1 j) = 1) n)

end

end A225375.P14992703141574389005

/-!
# A225376: Construct sequences P,Q,R by the rules: Q = first differences of P, R = second differences of P, P starts with 1,5,11, Q starts with 4,6, R starts with 2; at each stage the smallest number not yet present in P,Q,R is appended to R; every number appears exactly once in the union of P,Q,R. Sequence gives P.

The programs for A225376, there is no canonical definition to state claims against.
-/

/-! ## A225376.P516949673021717232

`A225377(n)+a(n-1)` with `a(0)=1`
-/

namespace A225376.P516949673021717232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A225377 n + a (n - 1)

end

end A225376.P516949673021717232

/-! ## A225376.P10876115290170365485

`∑[A225377(A028310(n))]-3`
-/

namespace A225376.P10876115290170365485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225377 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 3

end

end A225376.P10876115290170365485

/-! ## A225376.P2443814348366655314

`∑[A225377(n*a(A000038(n)))]` with `a(0)=1`
-/

namespace A225376.P2443814348366655314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A225377 ((n : ℤ) * f1 (A000038 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225376.P2443814348366655314

/-! ## A225376.P13890738744963300002

`∑[A225377(n+1)]+1-A225377(n+1)`
-/

namespace A225376.P13890738744963300002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225377 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A225377 (n + 1))

end

end A225376.P13890738744963300002

/-! ## A225376.P927418600700203083

`∑[A225377(A028310(n))%A079079(n+1)]`
-/

namespace A225376.P927418600700203083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A225377 (A028310 n).toNat) (A079079 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225376.P927418600700203083

/-!
# A225377: Construct sequences P,Q,R by the rules: Q = first differences of P, R = second differences of P, P starts with 1,5,11, Q starts with 4,6, R starts with 2; at each stage the smallest number not yet present in P,Q,R is appended to R; every number appears exactly once in the union of P,Q,R. Sequence gives Q.

The programs for A225377, there is no canonical definition to state claims against.
-/

/-! ## A225377.P14326877137714783679

`Δ[A225376(1+n)]`
-/

namespace A225377.P14326877137714783679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225376 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225377.P14326877137714783679

/-! ## A225377.P7581019407517175595

`A225378(n)+a(n-1)` with `a(0)=4`
-/

namespace A225377.P7581019407517175595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A225378 n + a (n - 1)

end

end A225377.P7581019407517175595

/-! ## A225377.P6269078458707968981

`∑[A225378(A028310(n))]+2`
-/

namespace A225377.P6269078458707968981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225378 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A225377.P6269078458707968981

/-! ## A225377.P3627412913822915446

`A225376(n+2)-A225376(n+1)`
-/

namespace A225377.P3627412913822915446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225376 (n + 2) - A225376 (n + 1)

end

end A225377.P3627412913822915446

/-! ## A225377.P6808914338411983967

`Δ[record[A225376(A284548(n))]]`
-/

namespace A225377.P6808914338411983967
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225376 (A284548 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225377.P6808914338411983967

/-! ## A225377.P16761603004271359010

`Δ[record[A225376(A284549(n))]]`
-/

namespace A225377.P16761603004271359010
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225376 (A284549 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225377.P16761603004271359010

/-!
# A225378: Construct sequences P,Q,R by the rules: Q = first differences of P, R = second differences of P, P starts with 1,5,11, Q starts with 4,6, R starts with 2; at each stage the smallest number not yet present in P,Q,R is appended to R; every number appears exactly once in the union of P,Q,R. Sequence gives R.

The programs for A225378, there is no canonical definition to state claims against.
-/

/-! ## A225378.P9751876674187371441

`Δ[A225377(1+n)]`
-/

namespace A225378.P9751876674187371441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225377 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225378.P9751876674187371441

/-! ## A225378.P6926816604262383146

`Δ[Δ[A225376(1+n)]]`
-/

namespace A225378.P6926816604262383146
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225376 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225378.P6926816604262383146

/-! ## A225378.P14774070388171716284

`A225377(2+n)-A225377(n+1)`
-/

namespace A225378.P14774070388171716284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225377 (2 + n) - A225377 (n + 1)

end

end A225378.P14774070388171716284

/-! ## A225378.P11068608721219938015

`Δ[record[A225377(A193739(n))]]`
-/

namespace A225378.P11068608721219938015
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225377 (A193739 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225378.P11068608721219938015

/-! ## A225378.P17864012957829409182

`Δ[record[A225377(A176298(n))]]`
-/

namespace A225378.P17864012957829409182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225377 (A176298 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225378.P17864012957829409182

/-!
# A225379: Dimensions of homogeneous components of the universal associative envelope for a certain nonassociative triple system.

The programs for A225379, there is no canonical definition to state claims against.
-/

/-! ## A225379.P8235535505372561350

`A081665(A097786(n))`
-/

namespace A225379.P8235535505372561350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081665 (A097786 n).toNat

end

end A225379.P8235535505372561350

/-!
# A225380: Dimensions of homogeneous components of the universal associative envelope for a certain nonassociative triple system.

The programs for A225380, there is no canonical definition to state claims against.
-/

/-! ## A225380.P17965318195406243900

`∑[A166135(n+1)*(n+1)]*(n+1)`
-/

namespace A225380.P17965318195406243900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166135 (n + 1) * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1 : ℤ)

end

end A225380.P17965318195406243900

/-!
# A225381: Elimination order of the first person in a Josephus problem.

The programs for A225381, the canonical program `A225381.P14980148846678090483` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225381 has offset 1).

The definition of A225381 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A225381.P14980148846678090483

`ceil((n+1)/(1/xor(n, n+1)+1))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225381

/-- `ceil((n+1)/(1/xor(n, n+1)+1))` -/
def P14980148846678090483.Spec : Prop :=
  ∀ n, P14980148846678090483.a n = A225381 (n + 1)

theorem P14980148846678090483.correct : P14980148846678090483.Spec := by
  intro n
  simp only [A225381, Nat.add_sub_cancel]

end A225381

/-! ## A225381.P952069005623572297

`1-floor(n/(xor(n, n+1)+1))+n`
-/

namespace A225381.P952069005623572297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + (n : ℤ)

end

end A225381.P952069005623572297

namespace A225381

/-- `1-floor(n/(xor(n, n+1)+1))+n` -/
def P952069005623572297.Spec : Prop :=
  ∀ n, P952069005623572297.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P11559441745544063094

`n-(round(n/(xor(n, n+1)+1))-1)`
-/

namespace A225381.P11559441745544063094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.roundAway ((n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)) - 1)

end

end A225381.P11559441745544063094

namespace A225381

/-- `n-(round(n/(xor(n, n+1)+1))-1)` -/
def P11559441745544063094.Spec : Prop :=
  ∀ n, P11559441745544063094.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P17366627416471069183

`Δ[a(floor(n/2))+floor(((n+1)/2)²)]` with `a(0)=0`
-/

namespace A225381.P17366627416471069183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + ⌊((n + 1 : ℚ) / 2) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225381.P17366627416471069183

namespace A225381

/-- `Δ[a(floor(n/2))+floor(((n+1)/2)²)]` -/
def P17366627416471069183.Spec : Prop :=
  ∀ n, P17366627416471069183.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P7225713837096134942

`round(n/xor(n+1, -(n+1))+n+1)`
-/

namespace A225381.P7225713837096134942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (Int.xor (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ) + (n + 1 : ℚ))

end

end A225381.P7225713837096134942

namespace A225381

/-- `round(n/xor(n+1, -(n+1))+n+1)` -/
def P7225713837096134942.Spec : Prop :=
  ∀ n, P7225713837096134942.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P12806184659552641418

`abs(floor(n/(xor(n, n+1)+1))+xor(n, -1))`
-/

namespace A225381.P12806184659552641418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + Int.xor (n : ℤ) (-1)|

end

end A225381.P12806184659552641418

namespace A225381

/-- `abs(floor(n/(xor(n, n+1)+1))+xor(n, -1))` -/
def P12806184659552641418.Spec : Prop :=
  ∀ n, P12806184659552641418.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P1660543155956492299

`-(floor(n/(xor(n, n+1)+1))+xor(n, -1))`
-/

namespace A225381.P1660543155956492299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + Int.xor (n : ℤ) (-1))

end

end A225381.P1660543155956492299

namespace A225381

/-- `-(floor(n/(xor(n, n+1)+1))+xor(n, -1))` -/
def P1660543155956492299.Spec : Prop :=
  ∀ n, P1660543155956492299.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P9908396977892565352

`1-(a(n-1)-a(floor((n-1)/2)))+n` with `a(0)=1`
-/

namespace A225381.P9908396977892565352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (a (n - 1) - a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat) + (n : ℤ)

end

end A225381.P9908396977892565352

namespace A225381

/-- `1-(a(n-1)-a(floor((n-1)/2)))+n` -/
def P9908396977892565352.Spec : Prop :=
  ∀ n, P9908396977892565352.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P4320066541734999824

`1-(a(n-1)-a(floor((n-1)/2))-n)` with `a(0)=1`
-/

namespace A225381.P4320066541734999824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (a (n - 1) - a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat - (n : ℤ))

end

end A225381.P4320066541734999824

namespace A225381

/-- `1-(a(n-1)-a(floor((n-1)/2))-n)` -/
def P4320066541734999824.Spec : Prop :=
  ∀ n, P4320066541734999824.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P5754375998952727192

`n+1-floor(n/and(n+1, -(n+1)))/2`
-/

namespace A225381.P5754375998952727192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (⌊(n : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ)⌋ : ℚ) / 2

end

end A225381.P5754375998952727192

namespace A225381

/-- `n+1-floor(n/and(n+1, -(n+1)))/2` -/
def P5754375998952727192.Spec : Prop :=
  ∀ n, P5754375998952727192.a n = (A225381 (n + 1) : ℚ)

end A225381

/-! ## A225381.P2317013252721647976

`1-A025480(n)+n`
-/

namespace A225381.P2317013252721647976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A025480 n + (n : ℤ)

end

end A225381.P2317013252721647976

namespace A225381

/-- `1-A025480(n)+n` -/
def P2317013252721647976.Spec : Prop :=
  ∀ n, P2317013252721647976.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P1677634376967700808

`∑{d}[n+1, A055034(#)]`
-/

namespace A225381.P1677634376967700808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055034 d

end

end A225381.P1677634376967700808

namespace A225381

/-- `∑{d}[n+1, A055034(#)]` -/
def P1677634376967700808.Spec : Prop :=
  ∀ n, P1677634376967700808.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P11604490630513350064

`round(A129527(n+1)/2)`
-/

namespace A225381.P11604490630513350064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A129527 (n + 1) : ℚ) / 2)

end

end A225381.P11604490630513350064

namespace A225381

/-- `round(A129527(n+1)/2)` -/
def P11604490630513350064.Spec : Prop :=
  ∀ n, P11604490630513350064.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P12923659605445321179

`2-A003602(n+1)+n`
-/

namespace A225381.P12923659605445321179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A003602 (n + 1) + (n : ℤ)

end

end A225381.P12923659605445321179

namespace A225381

/-- `2-A003602(n+1)+n` -/
def P12923659605445321179.Spec : Prop :=
  ∀ n, P12923659605445321179.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P6075629830999725947

`3-A103391(n+2)+n`
-/

namespace A225381.P6075629830999725947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A103391 (n + 2) + (n : ℤ)

end

end A225381.P6075629830999725947

namespace A225381

/-- `3-A103391(n+2)+n` -/
def P6075629830999725947.Spec : Prop :=
  ∀ n, P6075629830999725947.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P10248186303719431327

`1-A110962(2*n)+n`
-/

namespace A225381.P10248186303719431327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A110962 (2 * n) + (n : ℤ)

end

end A225381.P10248186303719431327

namespace A225381

/-- `1-A110962(2*n)+n` -/
def P10248186303719431327.Spec : Prop :=
  ∀ n, P10248186303719431327.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P11947744289496675275

`n+1-A153733(n)/2`
-/

namespace A225381.P11947744289496675275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (A153733 n : ℚ) / 2

end

end A225381.P11947744289496675275

namespace A225381

/-- `n+1-A153733(n)/2` -/
def P11947744289496675275.Spec : Prop :=
  ∀ n, P11947744289496675275.a n = (A225381 (n + 1) : ℚ)

end A225381

/-! ## A225381.P9688036494039088231

`n+2-A110963(Δ[n²])`
-/

namespace A225381.P9688036494039088231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A110963 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A225381.P9688036494039088231

namespace A225381

/-- `n+2-A110963(Δ[n²])` -/
def P9688036494039088231.Spec : Prop :=
  ∀ n, P9688036494039088231.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P1600044317027578545

`2-A110963(2*n+1)+n`
-/

namespace A225381.P1600044317027578545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A110963 (2 * n + 1) + (n : ℤ)

end

end A225381.P1600044317027578545

namespace A225381

/-- `2-A110963(2*n+1)+n` -/
def P1600044317027578545.Spec : Prop :=
  ∀ n, P1600044317027578545.a n = A225381 (n + 1)

end A225381

/-! ## A225381.P2422721613346601280

`(A331739(n+1)+n+2)/2`
-/

namespace A225381.P2422721613346601280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331739 (n + 1) + (n + 2 : ℤ) : ℚ) / 2

end

end A225381.P2422721613346601280

namespace A225381

/-- `(A331739(n+1)+n+2)/2` -/
def P2422721613346601280.Spec : Prop :=
  ∀ n, P2422721613346601280.a n = (A225381 (n + 1) : ℚ)

end A225381

/-!
# A225382: Dimensions of homogeneous components of the universal associative envelope for a certain nonassociative triple system.

The programs for A225382, there is no canonical definition to state claims against.
-/

/-! ## A225382.P14166932014822931469

`record[floor((n+1)/(2-sqrt(2)))*A104766(n+1)]`
-/

namespace A225382.P14166932014822931469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / (2 - Real.sqrt (2 : ℝ))⌋ * A104766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A225382.P14166932014822931469

/-!
# A225383: Dimensions of homogeneous components of the universal associative envelope for a certain nonassociative triple system.

The programs for A225383, there is no canonical definition to state claims against.
-/

/-! ## A225383.P5335658336620954081

`ogf((1+2x+4x^2+3x^3+x^4-4x^5)/(1-4x+4x^2+x^3))`
-/

namespace A225383.P5335658336620954081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 4, 3, 1, -4] [1, -4, 4, 1] n

end

end A225383.P5335658336620954081

/-!
# A225384: Dimensions of homogeneous components of the universal associative envelope for a certain nonassociative triple system.

The programs for A225384, there is no canonical definition to state claims against.
-/

/-! ## A225384.P14921955686832097342

`floor(3/acot(n))*record[∏{e}[n+1, #+1]]`
-/

namespace A225384.P14921955686832097342
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋ * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A225384.P14921955686832097342

/-!
# A225385: Construct sequences P,Q,R by the rules: Q = first differences of P, R = second differences of P, P starts with 1,3,9, Q starts with 2,6, R starts with 4; at each stage the smallest number not yet present in P,Q,R is appended to R. Sequence gives P.

The programs for A225385, there is no canonical definition to state claims against.
-/

/-! ## A225385.P12409319066882524742

`A225386(n)+a(n-1)` with `a(0)=1`
-/

namespace A225385.P12409319066882524742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A225386 n + a (n - 1)

end

end A225385.P12409319066882524742

/-! ## A225385.P9143223267703804188

`∑[A225386(floor(sqrt(n²+1)))]-1`
-/

namespace A225385.P9143223267703804188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225386 (Nat.sqrt (n ^ 2 + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A225385.P9143223267703804188

/-! ## A225385.P2697387872825486955

`∑[A225386(n%a(n-1))]` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A225385.P2697387872825486955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n f1 =>
  A225386 (Int.tmod (n : ℤ) (f1 (n - 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225385.P2697387872825486955

/-! ## A225385.P3877217715203087110

`∑[A225386(n*a(A157928(n)-1))]` with `a(0)=1, a(1)=2`
-/

namespace A225385.P3877217715203087110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A225386 ((n : ℤ) * f1 (A157928 n - 1).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225385.P3877217715203087110

/-! ## A225385.P2503868344287372891

`∑[A225386(A028310(n))/A054977(n)]`
-/

namespace A225385.P2503868344287372891
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A225386 (A028310 n).toNat : ℚ) / (A054977 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225385.P2503868344287372891

/-! ## A225385.P8222442156721873534

`∑[A225386(A028310(n))^A178489(n)]`
-/

namespace A225385.P8222442156721873534
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A225386 (A028310 n).toNat : ℚ) ^ (A178489 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A225385.P8222442156721873534

/-!
# A225386: Construct sequences P,Q,R by the rules: Q = first differences of P, R = second differences of P, P starts with 1,3,9, Q starts with 2,6, R starts with 4; at each stage the smallest number not yet present in P,Q,R is appended to R. Sequence gives Q.

The programs for A225386, there is no canonical definition to state claims against.
-/

/-! ## A225386.P12387387201799513965

`Δ[A225385(1+n)]`
-/

namespace A225386.P12387387201799513965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225385 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225386.P12387387201799513965

/-! ## A225386.P4619968215127343707

`A225387(n)+a(n-1)` with `a(0)=2`
-/

namespace A225386.P4619968215127343707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A225387 n + a (n - 1)

end

end A225386.P4619968215127343707

/-! ## A225386.P9173746336817142332

`∑[A225387(round(sqrt(n²+1)))]-2`
-/

namespace A225386.P9173746336817142332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225387 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A225386.P9173746336817142332

/-! ## A225386.P13545875610882789428

`Δ[record[A225385(A344180(n))]]`
-/

namespace A225386.P13545875610882789428
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225385 (A344180 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A225386.P13545875610882789428

/-! ## A225386.P15774804404191361697

`A225385(n+2)-A225385(n+1)`
-/

namespace A225386.P15774804404191361697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225385 (n + 2) - A225385 (n + 1)

end

end A225386.P15774804404191361697

/-!
# A225387: Construct sequences P,Q,R by the rules: Q = first differences of P, R = second differences of P, P starts with 1,3,9, Q starts with 2,6, R starts with 4; at each stage the smallest number not yet present in P,Q,R is appended to R. Sequence gives R.

The programs for A225387, there is no canonical definition to state claims against.
-/

/-! ## A225387.P8795795537318894350

`∪[(n+4)²-9, A037259(n)]`
-/

namespace A225387.P8795795537318894350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 4) ^ 2 : ℤ) - 9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P8795795537318894350

/-! ## A225387.P17982311664789225349

`∪[A037259(n), A016839(n)]`
-/

namespace A225387.P17982311664789225349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016839 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P17982311664789225349

/-! ## A225387.P11874892828847916844

`∪[A037259(n), A016887(n)]`
-/

namespace A225387.P11874892828847916844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016887 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P11874892828847916844

/-! ## A225387.P3825866599200575040

`∪[A037259(n), A016947(n)]`
-/

namespace A225387.P3825866599200575040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016947 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P3825866599200575040

/-! ## A225387.P10015956545555155152

`∪[A037259(n), A017019(n)]`
-/

namespace A225387.P10015956545555155152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017019 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P10015956545555155152

/-! ## A225387.P14951267845851286582

`∪[A037259(n), A017103(n)]`
-/

namespace A225387.P14951267845851286582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017103 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P14951267845851286582

/-! ## A225387.P149990129010538415

`∪[A037259(n), A017199(n)]`
-/

namespace A225387.P149990129010538415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017199 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P149990129010538415

/-! ## A225387.P11226198175413520323

`∪[A037259(n), A017307(n)]`
-/

namespace A225387.P11226198175413520323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017307 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P11226198175413520323

/-! ## A225387.P11504212958117079982

`∪[A037259(n), A017353(n)]`
-/

namespace A225387.P11504212958117079982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P11504212958117079982

/-! ## A225387.P3255300615564541788

`∪[A037259(n), A017427(n)]`
-/

namespace A225387.P3255300615564541788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017427 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A225387.P3255300615564541788

/-!
# A225390: Triangular numbers representable as Tx*Ty, where Tx>1 and Ty>1 are triangular numbers, in two or more ways.

The programs for A225390, there is no canonical definition to state claims against.
-/

/-! ## A225390.P16431033582947071375

`∩[A110904(n+1), A188630(n+1)]`
-/

namespace A225390.P16431033582947071375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188630 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A225390.P16431033582947071375

/-!
# A225391: Expansion of 1/(1 - x - x^2 - x^6 + x^8).

The programs for A225391, the canonical program `A225391.P334697687215651741` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225391 has offset 0).

The definition of A225391 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2-x^6+x^8))` (program `A225391.P334697687215651741`, by `A225391.P334697687215651741.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A225391.P334697687215651741

`ogf(1/(1-x-x^2-x^6+x^8))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225391

/-- `ogf(1/(1-x-x^2-x^6+x^8))` -/
def P334697687215651741.Spec : Prop :=
  ∀ n, P334697687215651741.a n = A225391 n

theorem P334697687215651741.correct : P334697687215651741.Spec := by
  intro n
  simp only [A225391]

end A225391

/-! ## A225391.P8172741043688392133

`a(n-1)+a(n-2)+a(n-6)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=8, a(6)=14, a(7)=23`
-/

namespace A225391.P8172741043688392133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 5, 8, 14, 23] fun n a =>
  a (n - 1) + a (n - 2) + a (n - 6) - a (n - 8)

end

end A225391.P8172741043688392133

namespace A225391

/-- `a(n-1)+a(n-2)+a(n-6)-a(n-8)` -/
def P8172741043688392133.Spec : Prop :=
  ∀ n, P8172741043688392133.a n = A225391 n

/-- Found by the tactic `generating_function`. -/
theorem P8172741043688392133.correct : P8172741043688392133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A225391, Nat.add_sub_cancel, A225391.P8172741043688392133.a, A225391.P334697687215651741.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A225391

/-! ## A225391.P3444201465597749712

`A185283(A358907(n))`
-/

namespace A225391.P3444201465597749712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185283 (A358907 n).toNat

end

end A225391.P3444201465597749712

namespace A225391

/-- `A185283(A358907(n))` -/
def P3444201465597749712.Spec : Prop :=
  ∀ n, P3444201465597749712.a n = A225391 n

end A225391

/-! ## A225391.P14025467975457260496

`A100196(round(sqrt(A067336(n))))`
-/

namespace A225391.P14025467975457260496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (SequenceMachineLib.roundAway (Real.sqrt (A067336 n : ℝ))).toNat

end

end A225391.P14025467975457260496

namespace A225391

/-- `A100196(round(sqrt(A067336(n))))` -/
def P14025467975457260496.Spec : Prop :=
  ∀ n, P14025467975457260496.a n = A225391 n

end A225391

/-! ## A225391.P13664476256571512204

`row(row(A000217(A078679(n))))`
-/

namespace A225391.P13664476256571512204
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A000217 (A078679 n).toNat).toNat)

end

end A225391.P13664476256571512204

namespace A225391

/-- `row(row(A000217(A078679(n))))` -/
def P13664476256571512204.Spec : Prop :=
  ∀ n, (P13664476256571512204.a n : ℤ) = A225391 n

end A225391

/-!
# A225393: Expansion of 1/(1 - x - x^2 + x^6 - x^8).

The programs for A225393, the canonical program `A225393.P18333857980002204837` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225393 has offset 0).

The definition of A225393 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2+x^6-x^8))` (program `A225393.P18333857980002204837`, by `A225393.P18333857980002204837.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A225393.P18333857980002204837

`ogf(1/(1-x-x^2+x^6-x^8))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225393

/-- `ogf(1/(1-x-x^2+x^6-x^8))` -/
def P18333857980002204837.Spec : Prop :=
  ∀ n, P18333857980002204837.a n = A225393 n

theorem P18333857980002204837.correct : P18333857980002204837.Spec := by
  intro n
  simp only [A225393]

end A225393

/-! ## A225393.P17878463121190838797

`a(n-1)+a(n-2)-a(n-6)+a(n-8)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=8, a(6)=12, a(7)=19`
-/

namespace A225393.P17878463121190838797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 5, 8, 12, 19] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 6) + a (n - 8)

end

end A225393.P17878463121190838797

namespace A225393

/-- `a(n-1)+a(n-2)-a(n-6)+a(n-8)` -/
def P17878463121190838797.Spec : Prop :=
  ∀ n, P17878463121190838797.a n = A225393 n

/-- Found by the tactic `generating_function`. -/
theorem P17878463121190838797.correct : P17878463121190838797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A225393, Nat.add_sub_cancel, A225393.P17878463121190838797.a, A225393.P18333857980002204837.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A225393

/-! ## A225393.P10484922975591218926

`A083896(A000079(n))+A060961(n+1)`
-/

namespace A225393.P10484922975591218926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083896 (A000079 n).toNat + A060961 (n + 1)

end

end A225393.P10484922975591218926

namespace A225393

/-- `A083896(A000079(n))+A060961(n+1)` -/
def P10484922975591218926.Spec : Prop :=
  ∀ n, P10484922975591218926.a n = A225393 n

end A225393

/-! ## A225393.P6773512683737337549

`A102681(A080012(n))+A060961(n+1)`
-/

namespace A225393.P6773512683737337549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102681 (A080012 n).toNat + A060961 (n + 1)

end

end A225393.P6773512683737337549

namespace A225393

/-- `A102681(A080012(n))+A060961(n+1)` -/
def P6773512683737337549.Spec : Prop :=
  ∀ n, P6773512683737337549.a n = A225393 n

end A225393

/-! ## A225393.P3906956190922309010

`A083896(A171559(n))+A060961(n+1)`
-/

namespace A225393.P3906956190922309010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083896 (A171559 n).toNat + A060961 (n + 1)

end

end A225393.P3906956190922309010

namespace A225393

/-- `A083896(A171559(n))+A060961(n+1)` -/
def P3906956190922309010.Spec : Prop :=
  ∀ n, P3906956190922309010.a n = A225393 n

end A225393

/-!
# A225394: Expansion of 1/(1 - x - x^2 + x^7 - x^9).

The programs for A225394, the canonical program `A225394.P1074883390637473588` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225394 has offset 0).

The definition of A225394 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2+x^7-x^9))` (program `A225394.P1074883390637473588`, by `A225394.P1074883390637473588.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A225394.P1074883390637473588

`ogf(1/(1-x-x^2+x^7-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225394

/-- `ogf(1/(1-x-x^2+x^7-x^9))` -/
def P1074883390637473588.Spec : Prop :=
  ∀ n, P1074883390637473588.a n = A225394 n

theorem P1074883390637473588.correct : P1074883390637473588.Spec := by
  intro n
  simp only [A225394]

end A225394

/-! ## A225394.P4959232024280338351

`a(n-1)+a(n-2)-a(n-7)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=8, a(6)=13, a(7)=20, a(8)=32`
-/

namespace A225394.P4959232024280338351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 5, 8, 13, 20, 32] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 7) + a (n - 9)

end

end A225394.P4959232024280338351

namespace A225394

/-- `a(n-1)+a(n-2)-a(n-7)+a(n-9)` -/
def P4959232024280338351.Spec : Prop :=
  ∀ n, P4959232024280338351.a n = A225394 n

/-- Found by the tactic `generating_function`. -/
theorem P4959232024280338351.correct : P4959232024280338351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A225394, Nat.add_sub_cancel, A225394.P4959232024280338351.a, A225394.P1074883390637473588.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A225394

/-! ## A225394.P4174633075563440696

`A060961(n)+A212804(n)%A156413(n)`
-/

namespace A225394.P4174633075563440696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060961 n + Int.tmod (A212804 n) (A156413 n)

end

end A225394.P4174633075563440696

namespace A225394

/-- `A060961(n)+A212804(n)%A156413(n)` -/
def P4174633075563440696.Spec : Prop :=
  ∀ n, P4174633075563440696.a n = A225394 n

end A225394

/-! ## A225394.P2017713202592800166

`A013985(A187829(n+1))+A013983(n)`
-/

namespace A225394.P2017713202592800166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013985 (A187829 (n + 1)).toNat + A013983 n

end

end A225394.P2017713202592800166

namespace A225394

/-- `A013985(A187829(n+1))+A013983(n)` -/
def P2017713202592800166.Spec : Prop :=
  ∀ n, P2017713202592800166.a n = A225394 n

end A225394

/-! ## A225394.P43616303958248856

`A013984(n)+A013984(A077168(n))`
-/

namespace A225394.P43616303958248856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013984 n + A013984 (A077168 n).toNat

end

end A225394.P43616303958248856

namespace A225394

/-- `A013984(n)+A013984(A077168(n))` -/
def P43616303958248856.Spec : Prop :=
  ∀ n, P43616303958248856.a n = A225394 n

end A225394

/-!
# A225395: Replace each prime number with its rank in the recursive prime factorization of n.

The programs for A225395, the canonical program `A225395.P6864183412164085682` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225395 has offset 1).

The definition of A225395 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A225395.P6864183412164085682

`A003963(A019554(A331737(n+1)))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A225395

/-- `A003963(A019554(A331737(n+1)))` -/
def P6864183412164085682.Spec : Prop :=
  ∀ n, P6864183412164085682.a n = A225395 (n + 1)

theorem P6864183412164085682.correct : P6864183412164085682.Spec := by
  intro n
  simp only [A225395, Nat.add_sub_cancel]

end A225395

/-! ## A225395.P13149489596345845599

`A003963(A341042((n+1)²))`
-/

namespace A225395.P13149489596345845599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A341042 ((n + 1) ^ 2)).toNat

end

end A225395.P13149489596345845599

namespace A225395

/-- `A003963(A341042((n+1)²))` -/
def P13149489596345845599.Spec : Prop :=
  ∀ n, P13149489596345845599.a n = A225395 (n + 1)

end A225395

/-! ## A225395.P1665225224375538206

`A290106(A007913(n+1)*A007948(n+1))`
-/

namespace A225395.P1665225224375538206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290106 (A007913 (n + 1) * A007948 (n + 1)).toNat

end

end A225395.P1665225224375538206

namespace A225395

/-- `A290106(A007913(n+1)*A007948(n+1))` -/
def P1665225224375538206.Spec : Prop :=
  ∀ n, P1665225224375538206.a n = A225395 (n + 1)

end A225395

/-! ## A225395.P1710605897389553331

`A156061(n+1)²/A156061(A048798(n+1))`
-/

namespace A225395.P1710605897389553331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156061 (n + 1) ^ 2 : ℚ) / (A156061 (A048798 (n + 1)).toNat : ℚ)

end

end A225395.P1710605897389553331

namespace A225395

/-- `A156061(n+1)²/A156061(A048798(n+1))` -/
def P1710605897389553331.Spec : Prop :=
  ∀ n, P1710605897389553331.a n = (A225395 (n + 1) : ℚ)

end A225395

/-! ## A225395.P4717069285026121612

`A290106(2*A087320(n+1))`
-/

namespace A225395.P4717069285026121612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290106 (2 * A087320 (n + 1)).toNat

end

end A225395.P4717069285026121612

namespace A225395

/-- `A290106(2*A087320(n+1))` -/
def P4717069285026121612.Spec : Prop :=
  ∀ n, P4717069285026121612.a n = A225395 (n + 1)

end A225395

/-!
# A225396: Expansion of 1/(1 - x - x^2 + x^10 - x^12).

The programs for A225396, the canonical program `A225396.P8129197900413706299` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225396 has offset 0).

The definition of A225396 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2+x^10-x^12))` (program `A225396.P8129197900413706299`, by `A225396.P8129197900413706299.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A225396.P8129197900413706299

`ogf(1/(1-x-x^2+x^10-x^12))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A225396

/-- `ogf(1/(1-x-x^2+x^10-x^12))` -/
def P8129197900413706299.Spec : Prop :=
  ∀ n, P8129197900413706299.a n = A225396 n

theorem P8129197900413706299.correct : P8129197900413706299.Spec := by
  intro n
  simp only [A225396]

end A225396

/-! ## A225396.P13104075136825999894

`A005843(A000045(n+1))-A147659(n)`
-/

namespace A225396.P13104075136825999894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A000045 (n + 1)).toNat - A147659 n

end

end A225396.P13104075136825999894

namespace A225396

/-- `A005843(A000045(n+1))-A147659(n)` -/
def P13104075136825999894.Spec : Prop :=
  ∀ n, P13104075136825999894.a n = A225396 n

end A225396

/-! ## A225396.P4488372912610516131

`A163563(A363143(n+1))`
-/

namespace A225396.P4488372912610516131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163563 (A363143 (n + 1)).toNat

end

end A225396.P4488372912610516131

namespace A225396

/-- `A163563(A363143(n+1))` -/
def P4488372912610516131.Spec : Prop :=
  ∀ n, P4488372912610516131.a n = A225396 n

end A225396

/-!
# A225398: Triangle read by rows: absolute values of odd-numbered rows of A225433.

The programs for A225398, there is no canonical definition to state claims against.
-/

/-! ## A225398.P17290920900437358509

`abs(A225433(A161983(n)))`
-/

namespace A225398.P17290920900437358509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A225433 (A161983 n).toNat|

end

end A225398.P17290920900437358509

/-! ## A225398.P15120840050600636431

`abs(A225433(A116942(2*n)))`
-/

namespace A225398.P15120840050600636431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A225433 (A116942 (2 * n)).toNat|

end

end A225398.P15120840050600636431

/-! ## A225398.P16772349497020870748

`gcd(A000038(n), A225433(A161983(n)))`
-/

namespace A225398.P16772349497020870748
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A225433 (A161983 n).toNat)

end

end A225398.P16772349497020870748

/-! ## A225398.P4237698517388144090

`abs(A225433(A061887(n)+A000196(n)))`
-/

namespace A225398.P4237698517388144090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A225433 (A061887 n + A000196 n).toNat|

end

end A225398.P4237698517388144090

/-!
# A225399: Number of nontrivial triangular numbers dividing triangular(n).

The programs for A225399, the canonical program `A225399.P2768579610231320138` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A225399 has offset 0).

The definition of A225399 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A225399.P2768579610231320138

`A076982(round(acot(n)+n))-2`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A225399

/-- `A076982(round(acot(n)+n))-2` -/
def P2768579610231320138.Spec : Prop :=
  ∀ n, P2768579610231320138.a n = A225399 n

theorem P2768579610231320138.correct : P2768579610231320138.Spec := by
  intro n
  simp only [A225399]

end A225399

/-! ## A225399.P11349706562813652465

`A076982(A233583(1+n))-2`
-/

namespace A225399.P11349706562813652465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076982 (A233583 (1 + n)).toNat - 2

end

end A225399.P11349706562813652465

namespace A225399

/-- `A076982(A233583(1+n))-2` -/
def P11349706562813652465.Spec : Prop :=
  ∀ n, P11349706562813652465.a n = A225399 n

end A225399

/-! ## A225399.P9905732795590654179

`(A076982(A233583(n+1))+A005843(n))%(n+1)`
-/

namespace A225399.P9905732795590654179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076982 (A233583 (n + 1)).toNat + A005843 n) (n + 1 : ℤ)

end

end A225399.P9905732795590654179

namespace A225399

/-- `(A076982(A233583(n+1))+A005843(n))%(n+1)` -/
def P9905732795590654179.Spec : Prop :=
  ∀ n, P9905732795590654179.a n = A225399 n

end A225399

/-! ## A225399.P4448183563926475346

`A325334(∑[n])-floor(atan(n))`
-/

namespace A225399.P4448183563926475346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325334 (∑ j ∈ Finset.range (n + 1), f1 j) - ⌊Real.arctan (n : ℝ)⌋

end

end A225399.P4448183563926475346

namespace A225399

/-- `A325334(∑[n])-floor(atan(n))` -/
def P4448183563926475346.Spec : Prop :=
  ∀ n, P4448183563926475346.a n = A225399 n

end A225399

/-! ## A225399.P18144945402368861727

`A325334(A000217(n))-A091247(2*n)`
-/

namespace A225399.P18144945402368861727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325334 (A000217 n).toNat - A091247 (2 * n)

end

end A225399.P18144945402368861727

namespace A225399

/-- `A325334(A000217(n))-A091247(2*n)` -/
def P18144945402368861727.Spec : Prop :=
  ∀ n, P18144945402368861727.a n = A225399 n

end A225399

