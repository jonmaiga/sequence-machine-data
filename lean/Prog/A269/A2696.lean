import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C024
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A269600: Number of length-n 0..n arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269600, there is no canonical definition to state claims against.
-/

/-! ## A269600.P12435834381311612977

`A269606((n+1)²+n²)`
-/

namespace A269600.P12435834381311612977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 ((n + 1) ^ 2 + n ^ 2)

end

end A269600.P12435834381311612977

/-! ## A269600.P17880732309005733648

`record[A003982(n)*A269606(n+1)]`
-/

namespace A269600.P17880732309005733648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A269606 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269600.P17880732309005733648

/-! ## A269600.P2800340183103913573

`record[gcd(A114327(n), A269606(n+1))]`
-/

namespace A269600.P2800340183103913573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A269606 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269600.P2800340183103913573

/-! ## A269600.P3141011177346118509

`record[root(A269606(n+1), A113881(n+1))]`
-/

namespace A269600.P3141011177346118509
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A269606 (n + 1) : ℝ) ^ (1 / (A113881 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269600.P3141011177346118509

/-!
# A269601: Number of length-n 0..2 arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269601, the canonical program `A269601.P14206171943154091293` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269601 has offset 1).

The definition of A269601 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 274 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269601.P2446520400918825708

`ogf((3-6x-6x^2+11x^3)/(1-5x+5x^2+8x^3-12x^4))`
-/

namespace A269601.P2446520400918825708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -6, -6, 11] [1, -5, 5, 8, -12] n

end

end A269601.P2446520400918825708

namespace A269601

/-- `ogf((3-6x-6x^2+11x^3)/(1-5x+5x^2+8x^3-12x^4))` -/
def P2446520400918825708.Spec : Prop :=
  ∀ n, P2446520400918825708.a n = A269601 (n + 1)

end A269601

/-! ## A269601.P9860341380023834936

`5*a(n-1)-5*a(n-2)-8*a(n-3)+12*a(n-4)` with `a(0)=3, a(1)=9, a(2)=24, a(3)=62`
-/

namespace A269601.P9860341380023834936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 9, 24, 62] fun n a =>
  5 * a (n - 1) - 5 * a (n - 2) - 8 * a (n - 3) + 12 * a (n - 4)

end

end A269601.P9860341380023834936

namespace A269601

/-- `5*a(n-1)-5*a(n-2)-8*a(n-3)+12*a(n-4)` -/
def P9860341380023834936.Spec : Prop :=
  ∀ n, P9860341380023834936.a n = A269601 (n + 1)

end A269601

/-! ## A269601.P14206171943154091293

`A175654(n+1)+A175654(n)+A001787(n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A269601

/-- `A175654(n+1)+A175654(n)+A001787(n)` -/
def P14206171943154091293.Spec : Prop :=
  ∀ n, P14206171943154091293.a n = A269601 (n + 1)

theorem P14206171943154091293.correct : P14206171943154091293.Spec := by
  intro n
  simp only [A269601, Nat.add_sub_cancel]

end A269601

/-! ## A269601.P6454015146103159754

`A269606(∑[n+2])`
-/

namespace A269601.P6454015146103159754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269601.P6454015146103159754

namespace A269601

/-- `A269606(∑[n+2])` -/
def P6454015146103159754.Spec : Prop :=
  ∀ n, P6454015146103159754.a n = A269601 (n + 1)

end A269601

/-! ## A269601.P9986669625011498221

`record[A269606(A000096(A028920(n)))]`
-/

namespace A269601.P9986669625011498221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A000096 (A028920 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269601.P9986669625011498221

namespace A269601

/-- `record[A269606(A000096(A028920(n)))]` -/
def P9986669625011498221.Spec : Prop :=
  ∀ n, P9986669625011498221.a n = A269601 (n + 1)

end A269601

/-! ## A269601.P17726337953537691410

`record[A269606(A000096(A126759(n)))]`
-/

namespace A269601.P17726337953537691410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A000096 (A126759 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269601.P17726337953537691410

namespace A269601

/-- `record[A269606(A000096(A126759(n)))]` -/
def P17726337953537691410.Spec : Prop :=
  ∀ n, P17726337953537691410.a n = A269601 (n + 1)

end A269601

/-! ## A269601.P2582301403469726031

`record[A269606(A000096(A328399(n)))]`
-/

namespace A269601.P2582301403469726031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A000096 (A328399 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269601.P2582301403469726031

namespace A269601

/-- `record[A269606(A000096(A328399(n)))]` -/
def P2582301403469726031.Spec : Prop :=
  ∀ n, P2582301403469726031.a n = A269601 (n + 1)

end A269601

/-! ## A269601.P7364408568530233794

`record[A269606(A000096(A002260(n+1)))]`
-/

namespace A269601.P7364408568530233794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A000096 (A002260 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269601.P7364408568530233794

namespace A269601

/-- `record[A269606(A000096(A002260(n+1)))]` -/
def P7364408568530233794.Spec : Prop :=
  ∀ n, P7364408568530233794.a n = A269601 (n + 1)

end A269601

/-! ## A269601.P4199284639794856657

`record[A269606(A000096(A054576(n+1)))]`
-/

namespace A269601.P4199284639794856657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A000096 (A054576 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269601.P4199284639794856657

namespace A269601

/-- `record[A269606(A000096(A054576(n+1)))]` -/
def P4199284639794856657.Spec : Prop :=
  ∀ n, P4199284639794856657.a n = A269601 (n + 1)

end A269601

/-! ## A269601.P8696843170522320927

`record[A269606(A000096(A254679(n+1)))]`
-/

namespace A269601.P8696843170522320927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A000096 (A254679 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269601.P8696843170522320927

namespace A269601

/-- `record[A269606(A000096(A254679(n+1)))]` -/
def P8696843170522320927.Spec : Prop :=
  ∀ n, P8696843170522320927.a n = A269601 (n + 1)

end A269601

/-!
# A269602: Number of length-n 0..4 arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269602, the canonical program `A269602.P12667130596771885720` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269602 has offset 1).

The definition of A269602 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269602.P12667130596771885720

`ogf((5-40x+40x^2+262x^3-199x^4-748x^5-362x^6)/(1-13x+49x^2+5x^3-292x^4+70x^5+658x^6+344x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269602

/-- `ogf((5-40x+40x^2+262x^3-199x^4-748x^5-362x^6)/(1-13x+49x^2+5x^3-292x^4+70x^5+658x^6+344x^7))` -/
def P12667130596771885720.Spec : Prop :=
  ∀ n, P12667130596771885720.a n = A269602 (n + 1)

theorem P12667130596771885720.correct : P12667130596771885720.Spec := by
  intro n
  simp only [A269602, Nat.add_sub_cancel]

end A269602

/-! ## A269602.P3725364855591778869

`A269606(A027379(n+2))`
-/

namespace A269602.P3725364855591778869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A027379 (n + 2)).toNat

end

end A269602.P3725364855591778869

namespace A269602

/-- `A269606(A027379(n+2))` -/
def P3725364855591778869.Spec : Prop :=
  ∀ n, P3725364855591778869.a n = A269602 (n + 1)

end A269602

/-!
# A269603: Number of length-n 0..5 arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269603, there is no canonical definition to state claims against.
-/

/-! ## A269603.P5332778714732366745

`A269606(Δ[A264443(n)])`
-/

namespace A269603.P5332778714732366745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (f1 (n + 1) - f1 n).toNat

end

end A269603.P5332778714732366745

/-!
# A269604: Number of length-n 0..6 arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269604, there is no canonical definition to state claims against.
-/

/-! ## A269604.P9171056449703849605

`A269606(A052905(n+3))`
-/

namespace A269604.P9171056449703849605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A052905 (n + 3)).toNat

end

end A269604.P9171056449703849605

/-!
# A269605: Number of length-n 0..7 arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269605, there is no canonical definition to state claims against.
-/

/-! ## A269605.P421783596430081395

`A269606(A055999(n+4))`
-/

namespace A269605.P421783596430081395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A055999 (n + 4)).toNat

end

end A269605.P421783596430081395

/-!
# A269606: T(n,k)=Number of length-n 0..k arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269606, there is no canonical definition to state claims against.
-/

/-! ## A269606.P3694387062567630465

`A269640(n+1)-A044940(A000105(n))`
-/

namespace A269606.P3694387062567630465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (n + 1) - A044940 (A000105 n).toNat

end

end A269606.P3694387062567630465

/-! ## A269606.P13690614982607403833

`A268944(n+1)-A055641(A001255(n))`
-/

namespace A269606.P13690614982607403833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268944 (n + 1) - A055641 (A001255 n).toNat

end

end A269606.P13690614982607403833

/-! ## A269606.P5032694298243422969

`A269467(n+1)-A055641(A001255(n))`
-/

namespace A269606.P5032694298243422969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (n + 1) - A055641 (A001255 n).toNat

end

end A269606.P5032694298243422969

/-! ## A269606.P3203173468925886686

`A269537(n+1)-A055641(A001255(n))`
-/

namespace A269606.P3203173468925886686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269537 (n + 1) - A055641 (A001255 n).toNat

end

end A269606.P3203173468925886686

/-! ## A269606.P1442816868056894857

`A269678(n+1)-A055641(A001255(n))`
-/

namespace A269606.P1442816868056894857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (n + 1) - A055641 (A001255 n).toNat

end

end A269606.P1442816868056894857

/-!
# A269607: Number of length-4 0..n arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269607, the canonical program `A269607.P15879937812924865380` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269607 has offset 1).

The definition of A269607 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269607.P15879937812924865380

`ogf((8+22x-8x^2+2x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269607

/-- `ogf((8+22x-8x^2+2x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P15879937812924865380.Spec : Prop :=
  ∀ n, P15879937812924865380.a n = A269607 (n + 1)

theorem P15879937812924865380.correct : P15879937812924865380.Spec := by
  intro n
  simp only [A269607, Nat.add_sub_cancel]

end A269607

/-! ## A269607.P1483533151246342042

`(n+1)^4+4*(n+1)^3+4*(n+1)²-(n+1)`
-/

namespace A269607.P1483533151246342042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 + 4 * (n + 1) ^ 3 + 4 * (n + 1) ^ 2 : ℤ) - (n + 1 : ℤ)

end

end A269607.P1483533151246342042

namespace A269607

/-- `(n+1)^4+4*(n+1)^3+4*(n+1)²-(n+1)` -/
def P1483533151246342042.Spec : Prop :=
  ∀ n, P1483533151246342042.a n = A269607 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1483533151246342042.correct : P1483533151246342042.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269607, Nat.add_sub_cancel, A269607.P1483533151246342042.a, A269607.P15879937812924865380.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269607

/-! ## A269607.P10143233087199083370

`xor(n, -1)+((n+2)²-1)²`
-/

namespace A269607.P10143233087199083370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1) + (((n + 2) ^ 2 : ℤ) - 1) ^ 2

end

end A269607.P10143233087199083370

namespace A269607

/-- `xor(n, -1)+((n+2)²-1)²` -/
def P10143233087199083370.Spec : Prop :=
  ∀ n, P10143233087199083370.a n = A269607 (n + 1)

end A269607

/-! ## A269607.P132814828479776199

`record[(1-(2-n)²)²]-(n+1)`
-/

namespace A269607.P132814828479776199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (2 - (n : ℤ)) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n + 1 : ℤ)

end

end A269607.P132814828479776199

namespace A269607

/-- `record[(1-(2-n)²)²]-(n+1)` -/
def P132814828479776199.Spec : Prop :=
  ∀ n, P132814828479776199.a n = A269607 (n + 1)

end A269607

/-! ## A269607.P17692956001732574009

`lcm(2, (1-(n+2)²)²-(n+1))`
-/

namespace A269607.P17692956001732574009
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((1 - ((n + 2) ^ 2 : ℤ)) ^ 2 - (n + 1 : ℤ))

end

end A269607.P17692956001732574009

namespace A269607

/-- `lcm(2, (1-(n+2)²)²-(n+1))` -/
def P17692956001732574009.Spec : Prop :=
  ∀ n, (P17692956001732574009.a n : ℤ) = A269607 (n + 1)

end A269607

/-! ## A269607.P2704031409985938557

`2*(C((n+2)², 2)-∑[n+2])`
-/

namespace A269607.P2704031409985938557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((Nat.choose ((n + 2) ^ 2) 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A269607.P2704031409985938557

namespace A269607

/-- `2*(C((n+2)², 2)-∑[n+2])` -/
def P2704031409985938557.Spec : Prop :=
  ∀ n, P2704031409985938557.a n = A269607 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2704031409985938557.correct : P2704031409985938557.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269607, Nat.add_sub_cancel, A269607.P2704031409985938557.f1, A269607.P2704031409985938557.a, A269607.P15879937812924865380.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A269607

/-! ## A269607.P3966618747102696354

`∑[a(n-1)+2]²-(n+1)` with `a(0)=3`
-/

namespace A269607.P3966618747102696354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A269607.P3966618747102696354

namespace A269607

/-- `∑[a(n-1)+2]²-(n+1)` -/
def P3966618747102696354.Spec : Prop :=
  ∀ n, P3966618747102696354.a n = A269607 (n + 1)

end A269607

/-! ## A269607.P14945818865727836899

`(1-(n+2)²)²-C(n+1, n)`
-/

namespace A269607.P14945818865727836899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((n + 2) ^ 2 : ℤ)) ^ 2 - (Nat.choose (n + 1) n : ℤ)

end

end A269607.P14945818865727836899

namespace A269607

/-- `(1-(n+2)²)²-C(n+1, n)` -/
def P14945818865727836899.Spec : Prop :=
  ∀ n, P14945818865727836899.a n = A269607 (n + 1)

end A269607

/-! ## A269607.P3415839572432068657

`or(2, ((n+1)*(n+3))²)-(n+3)`
-/

namespace A269607.P3415839572432068657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 (((n + 1) * (n + 3)) ^ 2) : ℤ) - (n + 3 : ℤ)

end

end A269607.P3415839572432068657

namespace A269607

/-- `or(2, ((n+1)*(n+3))²)-(n+3)` -/
def P3415839572432068657.Spec : Prop :=
  ∀ n, P3415839572432068657.a n = A269607 (n + 1)

end A269607

/-! ## A269607.P2017390608165481595

`((n+2)²-gcd(n, n+1))²-(n+1)`
-/

namespace A269607.P2017390608165481595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2 : ℤ) - (Nat.gcd n (n + 1) : ℤ)) ^ 2 - (n + 1 : ℤ)

end

end A269607.P2017390608165481595

namespace A269607

/-- `((n+2)²-gcd(n, n+1))²-(n+1)` -/
def P2017390608165481595.Spec : Prop :=
  ∀ n, P2017390608165481595.a n = A269607 (n + 1)

end A269607

/-! ## A269607.P9950206247232267293

`((n+1)*(n+3))²-(n+1)%(n+3)`
-/

namespace A269607.P9950206247232267293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 3)) ^ 2 : ℤ) - (((n + 1) % (n + 3) : ℕ) : ℤ)

end

end A269607.P9950206247232267293

namespace A269607

/-- `((n+1)*(n+3))²-(n+1)%(n+3)` -/
def P9950206247232267293.Spec : Prop :=
  ∀ n, P9950206247232267293.a n = A269607 (n + 1)

end A269607

/-! ## A269607.P18202069414138371976

`(and(1, 2*n+1)-(n+2)²)²-(n+1)`
-/

namespace A269607.P18202069414138371976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 1 (2 * n + 1) : ℤ) - ((n + 2) ^ 2 : ℤ)) ^ 2 - (n + 1 : ℤ)

end

end A269607.P18202069414138371976

namespace A269607

/-- `(and(1, 2*n+1)-(n+2)²)²-(n+1)` -/
def P18202069414138371976.Spec : Prop :=
  ∀ n, P18202069414138371976.a n = A269607 (n + 1)

end A269607

/-! ## A269607.P15363705428275427360

`2*∑[lcm(n+2, (2*n+1)*(n+2)²)]`
-/

namespace A269607.P15363705428275427360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 2) ((2 * n + 1) * (n + 2) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269607.P15363705428275427360

namespace A269607

/-- `2*∑[lcm(n+2, (2*n+1)*(n+2)²)]` -/
def P15363705428275427360.Spec : Prop :=
  ∀ n, (P15363705428275427360.a n : ℤ) = A269607 (n + 1)

end A269607

/-! ## A269607.P13157013860820775145

`2*∑[(2*n+1)*C(n+2, n+1)²]`
-/

namespace A269607.P13157013860820775145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.choose (n + 2) (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269607.P13157013860820775145

namespace A269607

/-- `2*∑[(2*n+1)*C(n+2, n+1)²]` -/
def P13157013860820775145.Spec : Prop :=
  ∀ n, (P13157013860820775145.a n : ℤ) = A269607 (n + 1)

end A269607

/-! ## A269607.P5159700804502875293

`(n+1)*(A027620(n)-1)`
-/

namespace A269607.P5159700804502875293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A027620 n - 1)

end

end A269607.P5159700804502875293

namespace A269607

/-- `(n+1)*(A027620(n)-1)` -/
def P5159700804502875293.Spec : Prop :=
  ∀ n, P5159700804502875293.a n = A269607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5159700804502875293.correct : P5159700804502875293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269607] [A269607.P5159700804502875293.a, A269607.P15879937812924865380.a] [A027620, A027620.P6451220114165535432.a]

end A269607

/-! ## A269607.P9311231041480191269

`(n+1)*(A317637(n+1)+n)`
-/

namespace A269607.P9311231041480191269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A317637 (n + 1) + (n : ℤ))

end

end A269607.P9311231041480191269

namespace A269607

/-- `(n+1)*(A317637(n+1)+n)` -/
def P9311231041480191269.Spec : Prop :=
  ∀ n, P9311231041480191269.a n = A269607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9311231041480191269.correct : P9311231041480191269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269607] [A269607.P9311231041480191269.a, A269607.P15879937812924865380.a] [A317637, A317637.P12410921374359631461.a]

end A269607

/-!
# A269608: Number of length-5 0..n arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269608, the canonical program `A269608.P7049146772125459153` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269608 has offset 1).

The definition of A269608 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269608.P16719963204372668142

`ogf((10+94x+30x^2-22x^3+8x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A269608.P16719963204372668142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, 94, 30, -22, 8] [1, -6, 15, -20, 15, -6, 1] n

end

end A269608.P16719963204372668142

namespace A269608

/-- `ogf((10+94x+30x^2-22x^3+8x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P16719963204372668142.Spec : Prop :=
  ∀ n, P16719963204372668142.a n = A269608 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16719963204372668142.correct : P16719963204372668142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269608, Nat.add_sub_cancel, A269608.P16719963204372668142.a, A269608.P7049146772125459153.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269608

/-! ## A269608.P7049146772125459153

`(n+1)^5+5*(n+1)^4+7*(n+1)^3-4*(n+1)²+n+1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269608

/-- `(n+1)^5+5*(n+1)^4+7*(n+1)^3-4*(n+1)²+n+1` -/
def P7049146772125459153.Spec : Prop :=
  ∀ n, P7049146772125459153.a n = A269608 (n + 1)

theorem P7049146772125459153.correct : P7049146772125459153.Spec := by
  intro n
  simp only [A269608, Nat.add_sub_cancel]

end A269608

/-! ## A269608.P14803384944403842512

`A269606(A167499(n+3))`
-/

namespace A269608.P14803384944403842512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A167499 (n + 3)).toNat

end

end A269608.P14803384944403842512

namespace A269608

/-- `A269606(A167499(n+3))` -/
def P14803384944403842512.Spec : Prop :=
  ∀ n, P14803384944403842512.a n = A269608 (n + 1)

end A269608

/-!
# A269609: Number of length-6 0..n arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269609, the canonical program `A269609.P4900998567519712109` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269609 has offset 1).

The definition of A269609 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269609.P3933455575359506757

`ogf((12+292x+498x^2-100x^3-4x^4+24x^5-2x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A269609.P3933455575359506757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 292, 498, -100, -4, 24, -2] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A269609.P3933455575359506757

namespace A269609

/-- `ogf((12+292x+498x^2-100x^3-4x^4+24x^5-2x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P3933455575359506757.Spec : Prop :=
  ∀ n, P3933455575359506757.a n = A269609 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3933455575359506757.correct : P3933455575359506757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269609, Nat.add_sub_cancel, A269609.P3933455575359506757.a, A269609.P4900998567519712109.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269609

/-! ## A269609.P4900998567519712109

`(n+1)^6+6*(n+1)^5+11*(n+1)^4-8*(n+1)^3+(n+1)²+3*(n+1)-2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269609

/-- `(n+1)^6+6*(n+1)^5+11*(n+1)^4-8*(n+1)^3+(n+1)²+3*(n+1)-2` -/
def P4900998567519712109.Spec : Prop :=
  ∀ n, P4900998567519712109.a n = A269609 (n + 1)

theorem P4900998567519712109.correct : P4900998567519712109.Spec := by
  intro n
  simp only [A269609, Nat.add_sub_cancel]

end A269609

/-! ## A269609.P12307226157097259165

`A269606(A167499(n+4)+1)`
-/

namespace A269609.P12307226157097259165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A167499 (n + 4) + 1).toNat

end

end A269609.P12307226157097259165

namespace A269609

/-- `A269606(A167499(n+4)+1)` -/
def P12307226157097259165.Spec : Prop :=
  ∀ n, P12307226157097259165.a n = A269609 (n + 1)

end A269609

/-!
# A269610: Number of length-7 0..n arrays with no repeated value differing from the previous repeated value by one or less.

The programs for A269610, there is no canonical definition to state claims against.
-/

/-! ## A269610.P15816586029040014910

`A269606(A167499(n+5)+2)`
-/

namespace A269610.P15816586029040014910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269606 (A167499 (n + 5) + 2).toNat

end

end A269610.P15816586029040014910

/-!
# A269612: Number of length-n 0..n arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269612, there is no canonical definition to state claims against.
-/

/-! ## A269612.P16738930832519015872

`A269619((n+1)²+n²)`
-/

namespace A269612.P16738930832519015872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 ((n + 1) ^ 2 + n ^ 2)

end

end A269612.P16738930832519015872

/-! ## A269612.P2358190086502340807

`record[A269619(Δ[A235355(n)])]`
-/

namespace A269612.P2358190086502340807
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269612.P2358190086502340807

/-! ## A269612.P7266161145123013149

`record[A214505(n)*A269619(n+1)]`
-/

namespace A269612.P7266161145123013149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A269619 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269612.P7266161145123013149

/-! ## A269612.P5359449859164348875

`record[gcd(A114327(n), A269619(n+1))]`
-/

namespace A269612.P5359449859164348875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A269619 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269612.P5359449859164348875

/-!
# A269613: Number of length-n 0..2 arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269613, the canonical program `A269613.P1399676592344136150` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269613 has offset 1).

The definition of A269613 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 228 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269613.P520752404560518389

`ogf((3-3x-3x^2)/(1-4x+2x^2+4x^3))`
-/

namespace A269613.P520752404560518389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -3, -3] [1, -4, 2, 4] n

end

end A269613.P520752404560518389

namespace A269613

/-- `ogf((3-3x-3x^2)/(1-4x+2x^2+4x^3))` -/
def P520752404560518389.Spec : Prop :=
  ∀ n, P520752404560518389.a n = A269613 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P520752404560518389.correct : P520752404560518389.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269613, Nat.add_sub_cancel, A269613.P520752404560518389.a, A269613.P1399676592344136150.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269613

/-! ## A269613.P1399676592344136150

`4*a(n-1)-2*a(n-2)-4*a(n-3)` with `a(0)=3, a(1)=9, a(2)=27`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269613

/-- `4*a(n-1)-2*a(n-2)-4*a(n-3)` -/
def P1399676592344136150.Spec : Prop :=
  ∀ n, P1399676592344136150.a n = A269613 (n + 1)

theorem P1399676592344136150.correct : P1399676592344136150.Spec := by
  intro n
  simp only [A269613, Nat.add_sub_cancel]

end A269613

/-! ## A269613.P1178190285512782850

`3*A268093(n+1)`
-/

namespace A269613.P1178190285512782850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A268093 (n + 1)

end

end A269613.P1178190285512782850

namespace A269613

/-- `3*A268093(n+1)` -/
def P1178190285512782850.Spec : Prop :=
  ∀ n, P1178190285512782850.a n = A269613 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1178190285512782850.correct : P1178190285512782850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269613] [A269613.P1178190285512782850.a, A269613.P1399676592344136150.a] [A268093, A268093.P10214138090894839707.a]

end A269613

/-! ## A269613.P12620463407562088083

`a(n-1)+A121907(n)+a(n-1)` with `a(0)=3`
-/

namespace A269613.P12620463407562088083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (A121907 n + a (n - 1))

end

end A269613.P12620463407562088083

namespace A269613

/-- `a(n-1)+A121907(n)+a(n-1)` -/
def P12620463407562088083.Spec : Prop :=
  ∀ n, P12620463407562088083.a n = A269613 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12620463407562088083.correct : P12620463407562088083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269613] [A269613.P12620463407562088083.a, A269613.P1399676592344136150.a] [A121907, A121907.P6444750775491400594.a]

end A269613

/-! ## A269613.P159676382624525173

`A094306(n+2)+Δ[A268093(n+1)]`
-/

namespace A269613.P159676382624525173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094306 (n + 2) + (f1 (n + 1) - f1 n)

end

end A269613.P159676382624525173

namespace A269613

/-- `A094306(n+2)+Δ[A268093(n+1)]` -/
def P159676382624525173.Spec : Prop :=
  ∀ n, P159676382624525173.a n = A269613 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P159676382624525173.correct : P159676382624525173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269613] [A269613.P159676382624525173.f1, A269613.P159676382624525173.a, A269613.P1399676592344136150.a] [A094306, A094306.P3055788036748361225.a, A268093, A268093.P10214138090894839707.a]

end A269613

/-! ## A269613.P3846090416221408723

`A052945(n)+A026150(n)+2*a(n-1)` with `a(0)=3`
-/

namespace A269613.P3846090416221408723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A052945 n + (A026150 n + 2 * a (n - 1))

end

end A269613.P3846090416221408723

namespace A269613

/-- `A052945(n)+A026150(n)+2*a(n-1)` -/
def P3846090416221408723.Spec : Prop :=
  ∀ n, P3846090416221408723.a n = A269613 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3846090416221408723.correct : P3846090416221408723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269613] [A269613.P3846090416221408723.a, A269613.P1399676592344136150.a] [A026150, A026150.P9924932656140297593.a, A052945, A052945.P3457878619843099141.a]

end A269613

/-! ## A269613.P18072587401288448903

`sqrt(3*A268094(n+1))`
-/

namespace A269613.P18072587401288448903
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 * A268094 (n + 1) : ℝ)

end

end A269613.P18072587401288448903

namespace A269613

/-- `sqrt(3*A268094(n+1))` -/
def P18072587401288448903.Spec : Prop :=
  ∀ n, P18072587401288448903.a n = (A269613 (n + 1) : ℝ)

end A269613

/-! ## A269613.P7695403530745485470

`A268094(n+1)/A268093(n+1)`
-/

namespace A269613.P7695403530745485470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268094 (n + 1) : ℚ) / (A268093 (n + 1) : ℚ)

end

end A269613.P7695403530745485470

namespace A269613

/-- `A268094(n+1)/A268093(n+1)` -/
def P7695403530745485470.Spec : Prop :=
  ∀ n, P7695403530745485470.a n = (A269613 (n + 1) : ℚ)

end A269613

/-! ## A269613.P4523037329566018637

`A269619(∑[n+2])`
-/

namespace A269613.P4523037329566018637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269613.P4523037329566018637

namespace A269613

/-- `A269619(∑[n+2])` -/
def P4523037329566018637.Spec : Prop :=
  ∀ n, P4523037329566018637.a n = A269613 (n + 1)

end A269613

/-! ## A269613.P1164845090938795157

`A269776(∑[n+2])`
-/

namespace A269613.P1164845090938795157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269776 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269613.P1164845090938795157

namespace A269613

/-- `A269776(∑[n+2])` -/
def P1164845090938795157.Spec : Prop :=
  ∀ n, P1164845090938795157.a n = A269613 (n + 1)

end A269613

/-!
# A269614: Number of length-n 0..3 arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269614, the canonical program `A269614.P294684331675967552` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269614 has offset 1).

The definition of A269614 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 176 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269614.P294684331675967552

`ogf((4-32x+76x^2-27x^3-54x^4-22x^5-7x^6)/(1-12x+51x^2-81x^3+3x^4+63x^5+24x^6+9x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269614

/-- `ogf((4-32x+76x^2-27x^3-54x^4-22x^5-7x^6)/(1-12x+51x^2-81x^3+3x^4+63x^5+24x^6+9x^7))` -/
def P294684331675967552.Spec : Prop :=
  ∀ n, P294684331675967552.a n = A269614 (n + 1)

theorem P294684331675967552.correct : P294684331675967552.Spec := by
  intro n
  simp only [A269614, Nat.add_sub_cancel]

end A269614

/-! ## A269614.P10458958189717856838

`A269619(∑[n+3]+1)`
-/

namespace A269614.P10458958189717856838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269614.P10458958189717856838

namespace A269614

/-- `A269619(∑[n+3]+1)` -/
def P10458958189717856838.Spec : Prop :=
  ∀ n, P10458958189717856838.a n = A269614 (n + 1)

end A269614

/-! ## A269614.P12017520827097773419

`A269619(eq[2, A293808(n)])%A257707(n+1)`
-/

namespace A269614.P12017520827097773419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293808 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A269619 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A257707 (n + 1))

end

end A269614.P12017520827097773419

namespace A269614

/-- `A269619(eq[2, A293808(n)])%A257707(n+1)` -/
def P12017520827097773419.Spec : Prop :=
  ∀ n, P12017520827097773419.a n = A269614 (n + 1)

end A269614

/-!
# A269615: Number of length-n 0..4 arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269615, the canonical program `A269615.P10818310150873569328` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269615 has offset 1).

The definition of A269615 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 150 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269615.P10818310150873569328

`ogf((5-55x+190x^2-163x^3-136x^4-40x^5-12x^6)/(1-16x+93x^2-220x^3+115x^4+168x^5+44x^6+16x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269615

/-- `ogf((5-55x+190x^2-163x^3-136x^4-40x^5-12x^6)/(1-16x+93x^2-220x^3+115x^4+168x^5+44x^6+16x^7))` -/
def P10818310150873569328.Spec : Prop :=
  ∀ n, P10818310150873569328.a n = A269615 (n + 1)

theorem P10818310150873569328.correct : P10818310150873569328.Spec := by
  intro n
  simp only [A269615, Nat.add_sub_cancel]

end A269615

/-! ## A269615.P8170239824293538398

`A269619(A027379(n+2))`
-/

namespace A269615.P8170239824293538398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (A027379 (n + 2)).toNat

end

end A269615.P8170239824293538398

namespace A269615

/-- `A269619(A027379(n+2))` -/
def P8170239824293538398.Spec : Prop :=
  ∀ n, P8170239824293538398.a n = A269615 (n + 1)

end A269615

/-!
# A269616: Number of length-n 0..5 arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269616, there is no canonical definition to state claims against.
-/

/-! ## A269616.P14724801113039374474

`A269619(A046691(n+3))`
-/

namespace A269616.P14724801113039374474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (A046691 (n + 3)).toNat

end

end A269616.P14724801113039374474

/-!
# A269617: Number of length-n 0..6 arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269617, there is no canonical definition to state claims against.
-/

/-! ## A269617.P9994333688739333396

`A269619(A052905(n+3))`
-/

namespace A269617.P9994333688739333396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (A052905 (n + 3)).toNat

end

end A269617.P9994333688739333396

/-!
# A269618: Number of length-n 0..7 arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269618, there is no canonical definition to state claims against.
-/

/-! ## A269618.P7921263965658407788

`A269619(A055999(n+4))`
-/

namespace A269618.P7921263965658407788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (A055999 (n + 4)).toNat

end

end A269618.P7921263965658407788

/-!
# A269619: T(n,k)=Number of length-n 0..k arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269619, there is no canonical definition to state claims against.
-/

/-! ## A269619.P16805588503218033042

`A269435(n+1)-A185238(A098446(n))`
-/

namespace A269619.P16805588503218033042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (n + 1) - A185238 (A098446 n).toNat

end

end A269619.P16805588503218033042

/-! ## A269619.P13625714473676510516

`A269435(n+1)-A337380(A000032(n))`
-/

namespace A269619.P13625714473676510516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (n + 1) - A337380 (A000032 n).toNat

end

end A269619.P13625714473676510516

/-! ## A269619.P17038946554955881155

`A269435(n+1)-A335460(A005709(n))`
-/

namespace A269619.P17038946554955881155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (n + 1) - A335460 (A005709 n).toNat

end

end A269619.P17038946554955881155

/-! ## A269619.P16694515552411532432

`A269435(n+1)-A277007(A288972(n))`
-/

namespace A269619.P16694515552411532432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (n + 1) - A277007 (A288972 n).toNat

end

end A269619.P16694515552411532432

/-! ## A269619.P391311192566930834

`A269435(n+1)-A011719(A320606(n+1))`
-/

namespace A269619.P391311192566930834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269435 (n + 1) - A011719 (A320606 (n + 1)).toNat

end

end A269619.P391311192566930834

/-!
# A269620: Number of length-4 0..n arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269620, the canonical program `A269620.P12595348589741665550` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269620 has offset 1).

The definition of A269620 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269620.P12595348589741665550

`ogf((15+3x+9x^2-3x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269620

/-- `ogf((15+3x+9x^2-3x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12595348589741665550.Spec : Prop :=
  ∀ n, P12595348589741665550.a n = A269620 (n + 1)

theorem P12595348589741665550.correct : P12595348589741665550.Spec := by
  intro n
  simp only [A269620, Nat.add_sub_cancel]

end A269620

/-! ## A269620.P6443449577474215643

`(n+1)^4+4*(n+1)^3+5*(n+1)²+5*(n+1)`
-/

namespace A269620.P6443449577474215643
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 4 + 4 * (n + 1) ^ 3 + 5 * (n + 1) ^ 2 + 5 * (n + 1)

end

end A269620.P6443449577474215643

namespace A269620

/-- `(n+1)^4+4*(n+1)^3+5*(n+1)²+5*(n+1)` -/
def P6443449577474215643.Spec : Prop :=
  ∀ n, (P6443449577474215643.a n : ℤ) = A269620 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6443449577474215643.correct : P6443449577474215643.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269620, Nat.add_sub_cancel, A269620.P6443449577474215643.a, A269620.P12595348589741665550.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269620

/-! ## A269620.P2332457357990959142

`cot(Δ[acot(n)])+(n+2)^4`
-/

namespace A269620.P2332457357990959142
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cot (f1 (n + 1) - f1 n) + ((n + 2) ^ 4 : ℝ)

end

end A269620.P2332457357990959142

namespace A269620

/-- `cot(Δ[acot(n)])+(n+2)^4` -/
def P2332457357990959142.Spec : Prop :=
  ∀ n, P2332457357990959142.a n = (A269620 (n + 1) : ℝ)

end A269620

/-! ## A269620.P3581184334056008066

`(n+2)²²-cot(Δ[atan(n)])`
-/

namespace A269620.P3581184334056008066
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2) ^ 2 : ℝ) - Real.cot (f1 (n + 1) - f1 n)

end

end A269620.P3581184334056008066

namespace A269620

/-- `(n+2)²²-cot(Δ[atan(n)])` -/
def P3581184334056008066.Spec : Prop :=
  ∀ n, P3581184334056008066.a n = (A269620 (n + 1) : ℝ)

end A269620

/-! ## A269620.P9479727684081097894

`(n+2)^4-or(1, ∑[2*n])`
-/

namespace A269620.P9479727684081097894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 4 : ℤ) - (Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A269620.P9479727684081097894

namespace A269620

/-- `(n+2)^4-or(1, ∑[2*n])` -/
def P9479727684081097894.Spec : Prop :=
  ∀ n, P9479727684081097894.a n = A269620 (n + 1)

end A269620

/-! ## A269620.P1209960854018617512

`(n+2)^4-xor(1, ∑[2*n])`
-/

namespace A269620.P1209960854018617512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 4 : ℤ) - (Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A269620.P1209960854018617512

namespace A269620

/-- `(n+2)^4-xor(1, ∑[2*n])` -/
def P1209960854018617512.Spec : Prop :=
  ∀ n, P1209960854018617512.a n = A269620 (n + 1)

end A269620

/-! ## A269620.P3752133753818031207

`(n+2)²²-(lcm(n, n+1)+1)`
-/

namespace A269620.P3752133753818031207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2) ^ 2 : ℤ) - (Nat.lcm n (n + 1) + 1 : ℤ)

end

end A269620.P3752133753818031207

namespace A269620

/-- `(n+2)²²-(lcm(n, n+1)+1)` -/
def P3752133753818031207.Spec : Prop :=
  ∀ n, P3752133753818031207.a n = A269620 (n + 1)

end A269620

/-! ## A269620.P740151458796134498

`(n+1)*(lcm(n+3, (n+2)²)+3)`
-/

namespace A269620.P740151458796134498
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (Nat.lcm (n + 3) ((n + 2) ^ 2) + 3)

end

end A269620.P740151458796134498

namespace A269620

/-- `(n+1)*(lcm(n+3, (n+2)²)+3)` -/
def P740151458796134498.Spec : Prop :=
  ∀ n, (P740151458796134498.a n : ℤ) = A269620 (n + 1)

end A269620

/-! ## A269620.P3073013530251485782

`3*∑[∑[A184635(n+1)]]`
-/

namespace A269620.P3073013530251485782
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184635 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269620.P3073013530251485782

namespace A269620

/-- `3*∑[∑[A184635(n+1)]]` -/
def P3073013530251485782.Spec : Prop :=
  ∀ n, P3073013530251485782.a n = A269620 (n + 1)

end A269620

/-!
# A269621: Number of length-5 0..n arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269621, the canonical program `A269621.P7458014904403275455` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269621 has offset 1).

The definition of A269621 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269621.P156880179796267163

`ogf((28+54x+42x^2+2x^3-6x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A269621.P156880179796267163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [28, 54, 42, 2, -6] [1, -6, 15, -20, 15, -6, 1] n

end

end A269621.P156880179796267163

namespace A269621

/-- `ogf((28+54x+42x^2+2x^3-6x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P156880179796267163.Spec : Prop :=
  ∀ n, P156880179796267163.a n = A269621 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P156880179796267163.correct : P156880179796267163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269621, Nat.add_sub_cancel, A269621.P156880179796267163.a, A269621.P7458014904403275455.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269621

/-! ## A269621.P7458014904403275455

`(n+1)^5+5*(n+1)^4+7*(n+1)^3+12*(n+1)²+3*(n+1)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269621

/-- `(n+1)^5+5*(n+1)^4+7*(n+1)^3+12*(n+1)²+3*(n+1)` -/
def P7458014904403275455.Spec : Prop :=
  ∀ n, (P7458014904403275455.a n : ℤ) = A269621 (n + 1)

theorem P7458014904403275455.correct : P7458014904403275455.Spec := by
  intro n
  simp only [A269621, Nat.add_sub_cancel]

end A269621

/-! ## A269621.P14172248433807037620

`A269619(A167499(n+3))`
-/

namespace A269621.P14172248433807037620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (A167499 (n + 3)).toNat

end

end A269621.P14172248433807037620

namespace A269621

/-- `A269619(A167499(n+3))` -/
def P14172248433807037620.Spec : Prop :=
  ∀ n, P14172248433807037620.a n = A269621 (n + 1)

end A269621

/-!
# A269622: Number of length-6 0..n arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269622, the canonical program `A269622.P15665771151984769480` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269622 has offset 1).

The definition of A269622 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269622.P15665771151984769480

`ogf((51+267x+314x^2+167x^3-86x^4+17x^5-14x^6+5x^7-x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269622

/-- `ogf((51+267x+314x^2+167x^3-86x^4+17x^5-14x^6+5x^7-x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P15665771151984769480.Spec : Prop :=
  ∀ n, P15665771151984769480.a n = A269622 (n + 1)

theorem P15665771151984769480.correct : P15665771151984769480.Spec := by
  intro n
  simp only [A269622, Nat.add_sub_cancel]

end A269622

/-! ## A269622.P18400363782384715353

`A269619(A167499(n+4)+1)`
-/

namespace A269622.P18400363782384715353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (A167499 (n + 4) + 1).toNat

end

end A269622.P18400363782384715353

namespace A269622

/-- `A269619(A167499(n+4)+1)` -/
def P18400363782384715353.Spec : Prop :=
  ∀ n, P18400363782384715353.a n = A269622 (n + 1)

end A269622

/-!
# A269623: Number of length-7 0..n arrays with no repeated value differing from the previous repeated value by other than plus two, zero or minus 1.

The programs for A269623, there is no canonical definition to state claims against.
-/

/-! ## A269623.P11121082418013918879

`A269619(A167499(n+5)+2)`
-/

namespace A269623.P11121082418013918879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269619 (A167499 (n + 5) + 2).toNat

end

end A269623.P11121082418013918879

/-!
# A269624: Length of the shortest generalized Roman numeral representation of n.

The programs for A269624, there is no canonical definition to state claims against.
-/

/-! ## A269624.P12642985790770443296

`A118121(n+1)-A122841(A113340(n))`
-/

namespace A269624.P12642985790770443296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118121 (n + 1) - A122841 (A113340 n).toNat

end

end A269624.P12642985790770443296

/-! ## A269624.P6326737361212230684

`A006968(n+1)-A010054(A196270(2*n+5))`
-/

namespace A269624.P6326737361212230684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006968 (n + 1) - A010054 (A196270 (2 * n + 5)).toNat

end

end A269624.P6326737361212230684

/-!
# A269626: a(n) = A003418(n) / A058312(n) with a(0) = 1.

The programs for A269626, the canonical program `A269626.P17852216031577015444` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269626 has offset 0).

The definition of A269626 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 233 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269626.P2796064462332436545

`gcd(A003418(n), A025530(A028310(n)))`
-/

namespace A269626.P2796064462332436545
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003418 n) (A025530 (A028310 n).toNat)

end

end A269626.P2796064462332436545

namespace A269626

/-- `gcd(A003418(n), A025530(A028310(n)))` -/
def P2796064462332436545.Spec : Prop :=
  ∀ n, (P2796064462332436545.a n : ℤ) = A269626 n

end A269626

/-! ## A269626.P17852216031577015444

`(A075059(n)-1)/A058312(A028310(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A269626

/-- `(A075059(n)-1)/A058312(A028310(n))` -/
def P17852216031577015444.Spec : Prop :=
  ∀ n, P17852216031577015444.a n = (A269626 n : ℚ)

end A269626

/-! ## A269626.P959747830737409396

`gcd(A025530(A233583(n+1)), A025552(n))`
-/

namespace A269626.P959747830737409396
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025530 (A233583 (n + 1)).toNat) (A025552 n)

end

end A269626.P959747830737409396

namespace A269626

/-- `gcd(A025530(A233583(n+1)), A025552(n))` -/
def P959747830737409396.Spec : Prop :=
  ∀ n, (P959747830737409396.a n : ℤ) = A269626 n

end A269626

/-! ## A269626.P4311415234109974329

`(A195507(n+1)-(n+1))/A058312(A028310(n))`
-/

namespace A269626.P4311415234109974329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195507 (n + 1) - (n + 1 : ℤ) : ℚ) / (A058312 (A028310 n).toNat : ℚ)

end

end A269626.P4311415234109974329

namespace A269626

/-- `(A195507(n+1)-(n+1))/A058312(A028310(n))` -/
def P4311415234109974329.Spec : Prop :=
  ∀ n, P4311415234109974329.a n = (A269626 n : ℚ)

end A269626

/-! ## A269626.P6599606408220105417

`∏[A014963(n+1-(n+2)%(n+1))]/A058312(A028310(n))`
-/

namespace A269626.P6599606408220105417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1 - (n + 2) % (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A058312 (A028310 n).toNat : ℚ)

end

end A269626.P6599606408220105417

namespace A269626

/-- `∏[A014963(n+1-(n+2)%(n+1))]/A058312(A028310(n))` -/
def P6599606408220105417.Spec : Prop :=
  ∀ n, P6599606408220105417.a n = (A269626 n : ℚ)

end A269626

/-! ## A269626.P17285498555147611096

`A025530(A233583(n+1))/A058313(A028310(n))`
-/

namespace A269626.P17285498555147611096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025530 (A233583 (n + 1)).toNat : ℚ) / (A058313 (A028310 n).toNat : ℚ)

end

end A269626.P17285498555147611096

namespace A269626

/-- `A025530(A233583(n+1))/A058313(A028310(n))` -/
def P17285498555147611096.Spec : Prop :=
  ∀ n, P17285498555147611096.a n = (A269626 n : ℚ)

end A269626

/-! ## A269626.P14371371550841791108

`gcd(A232982(n), A364870(n))`
-/

namespace A269626.P14371371550841791108
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A232982 n) (A364870 n)

end

end A269626.P14371371550841791108

namespace A269626

/-- `gcd(A232982(n), A364870(n))` -/
def P14371371550841791108.Spec : Prop :=
  ∀ n, (P14371371550841791108.a n : ℤ) = A269626 n

end A269626

/-! ## A269626.P1075162123519697549

`gcd(A364870(n)², A355588(n))`
-/

namespace A269626.P1075162123519697549
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A364870 n ^ 2) (A355588 n)

end

end A269626.P1075162123519697549

namespace A269626

/-- `gcd(A364870(n)², A355588(n))` -/
def P1075162123519697549.Spec : Prop :=
  ∀ n, (P1075162123519697549.a n : ℤ) = A269626 n

end A269626

/-! ## A269626.P11012914016617843349

`gcd(A215130(n+1), A398485(n))`
-/

namespace A269626.P11012914016617843349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A215130 (n + 1)) (A398485 n)

end

end A269626.P11012914016617843349

namespace A269626

/-- `gcd(A215130(n+1), A398485(n))` -/
def P11012914016617843349.Spec : Prop :=
  ∀ n, (P11012914016617843349.a n : ℤ) = A269626 n

end A269626

/-!
# A269628: Dimension of BSym_n.

The programs for A269628, there is no canonical definition to state claims against.
-/

/-! ## A269628.P16631776727761917484

`A275416(A004275(n²)+2)`
-/

namespace A269628.P16631776727761917484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275416 (A004275 (n ^ 2) + 2).toNat

end

end A269628.P16631776727761917484

/-! ## A269628.P6614349679542070288

`A275416(∑[4*n]+1)`
-/

namespace A269628.P6614349679542070288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275416 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269628.P6614349679542070288

/-! ## A269628.P14621747374302720958

`A232746(A248117(n))`
-/

namespace A269628.P14621747374302720958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232746 (A248117 (n + 15)).toNat

end

end A269628.P14621747374302720958

/-!
# A269629: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 630", based on the 5-celled von Neumann neighborhood.

The programs for A269629, there is no canonical definition to state claims against.
-/

/-! ## A269629.P687282502770841766

`Δ[A269523(n)]`
-/

namespace A269629.P687282502770841766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269629.P687282502770841766

/-! ## A269629.P4461425623616490554

`A269523(1+n)-A269523(n)`
-/

namespace A269629.P4461425623616490554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269523 (1 + n) - A269523 n

end

end A269629.P4461425623616490554

/-!
# A269633: Numbers whose arithmetic derivative is equal to their BCR, where BCR = A036044, binary-complement-and-reverse = take one's complement then reverse bit order.

The programs for A269633, there is no canonical definition to state claims against.
-/

/-! ## A269633.P7040087955254817770

`eq[A003415(n), A036044(n)]`
-/

namespace A269633.P7040087955254817770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036044 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A269633.P7040087955254817770

/-!
# A269634: Number of length-n 0..n arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269634, there is no canonical definition to state claims against.
-/

/-! ## A269634.P50414451799906072

`A269640(∑[4*n]+1)`
-/

namespace A269634.P50414451799906072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269634.P50414451799906072

/-! ## A269634.P855841901453995987

`record[gcd(A003987(n), A269640(n+1))]`
-/

namespace A269634.P855841901453995987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A269640 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269634.P855841901453995987

/-!
# A269635: Number of length-n 0..3 arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269635, the canonical program `A269635.P2995635047620047807` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269635 has offset 1).

The definition of A269635 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 189 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269635.P2995635047620047807

`ogf((4-20x+93x^3-x^4-151x^5-89x^6)/(1-9x+21x^2+19x^3-93x^4-27x^5+133x^6+87x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269635

/-- `ogf((4-20x+93x^3-x^4-151x^5-89x^6)/(1-9x+21x^2+19x^3-93x^4-27x^5+133x^6+87x^7))` -/
def P2995635047620047807.Spec : Prop :=
  ∀ n, P2995635047620047807.a n = A269635 (n + 1)

theorem P2995635047620047807.correct : P2995635047620047807.Spec := by
  intro n
  simp only [A269635, Nat.add_sub_cancel]

end A269635

/-! ## A269635.P12341450578363116680

`A269640(∑[n+3]+1)`
-/

namespace A269635.P12341450578363116680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269635.P12341450578363116680

namespace A269635

/-- `A269640(∑[n+3]+1)` -/
def P12341450578363116680.Spec : Prop :=
  ∀ n, P12341450578363116680.a n = A269635 (n + 1)

end A269635

/-!
# A269636: Number of length-n 0..4 arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269636, the canonical program `A269636.P728834822221100236` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269636 has offset 1).

The definition of A269636 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 155 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269636.P728834822221100236

`ogf((5-40x+50x^2+207x^3-189x^4-559x^5-273x^6)/(1-13x+51x^2-15x^3-240x^4+96x^5+509x^6+268x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269636

/-- `ogf((5-40x+50x^2+207x^3-189x^4-559x^5-273x^6)/(1-13x+51x^2-15x^3-240x^4+96x^5+509x^6+268x^7))` -/
def P728834822221100236.Spec : Prop :=
  ∀ n, P728834822221100236.a n = A269636 (n + 1)

theorem P728834822221100236.correct : P728834822221100236.Spec := by
  intro n
  simp only [A269636, Nat.add_sub_cancel]

end A269636

/-! ## A269636.P3253401420605311624

`A269640(A027379(n+2))`
-/

namespace A269636.P3253401420605311624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (A027379 (n + 2)).toNat

end

end A269636.P3253401420605311624

namespace A269636

/-- `A269640(A027379(n+2))` -/
def P3253401420605311624.Spec : Prop :=
  ∀ n, P3253401420605311624.a n = A269636 (n + 1)

end A269636

/-!
# A269637: Number of length-n 0..5 arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269637, there is no canonical definition to state claims against.
-/

/-! ## A269637.P8482445419863554084

`A269640(A046691(n+3))`
-/

namespace A269637.P8482445419863554084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (A046691 (n + 3)).toNat

end

end A269637.P8482445419863554084

/-!
# A269638: Number of length-n 0..6 arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269638, there is no canonical definition to state claims against.
-/

/-! ## A269638.P2736233509619234518

`A269640(∑[n+5]+n+11)`
-/

namespace A269638.P2736233509619234518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (∑ j ∈ Finset.range (n + 1), f1 j + n + 11)

end

end A269638.P2736233509619234518

/-!
# A269639: Number of length-n 0..7 arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269639, there is no canonical definition to state claims against.
-/

/-! ## A269639.P2505086090096257339

`A269640(A055999(4+n))`
-/

namespace A269639.P2505086090096257339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (A055999 (4 + n)).toNat

end

end A269639.P2505086090096257339

/-!
# A269640: T(n,k)=Number of length-n 0..k arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269640, there is no canonical definition to state claims against.
-/

/-! ## A269640.P16920113623611088215

`A269409(n+1)-A033483(A208673(n))`
-/

namespace A269640.P16920113623611088215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (n + 1) - A033483 (A208673 n).toNat

end

end A269640.P16920113623611088215

/-! ## A269640.P15232045708684478362

`A269409(n+1)-A033483(A238010(n))`
-/

namespace A269640.P15232045708684478362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (n + 1) - A033483 (A238010 n).toNat

end

end A269640.P15232045708684478362

/-! ## A269640.P6110153973484215375

`A269409(n+1)-A185238(A098446(n))`
-/

namespace A269640.P6110153973484215375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (n + 1) - A185238 (A098446 n).toNat

end

end A269640.P6110153973484215375

/-! ## A269640.P9604544185630552055

`A269409(n+1)-A025465(A355007(n))`
-/

namespace A269640.P9604544185630552055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (n + 1) - A025465 (A355007 n).toNat

end

end A269640.P9604544185630552055

/-! ## A269640.P12278995000452315217

`A269409(n+1)-A184993(A341981(n))`
-/

namespace A269640.P12278995000452315217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269409 (n + 1) - A184993 (A341981 (n + 101)).toNat

end

end A269640.P12278995000452315217

/-!
# A269641: Number of length-4 0..n arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269641, the canonical program `A269641.P6116820532978289742` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269641 has offset 1).

The definition of A269641 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269641.P6116820532978289742

`ogf((9+18x-4x^2+2x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269641

/-- `ogf((9+18x-4x^2+2x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P6116820532978289742.Spec : Prop :=
  ∀ n, P6116820532978289742.a n = A269641 (n + 1)

theorem P6116820532978289742.correct : P6116820532978289742.Spec := by
  intro n
  simp only [A269641, Nat.add_sub_cancel]

end A269641

/-! ## A269641.P12504569616905620702

`(n+1)^4+4*(n+1)^3+3*(n+1)²+2*(n+1)-1`
-/

namespace A269641.P12504569616905620702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 + 4 * (n + 1) ^ 3 + 3 * (n + 1) ^ 2 + 2 * (n + 1) : ℤ) - 1

end

end A269641.P12504569616905620702

namespace A269641

/-- `(n+1)^4+4*(n+1)^3+3*(n+1)²+2*(n+1)-1` -/
def P12504569616905620702.Spec : Prop :=
  ∀ n, P12504569616905620702.a n = A269641 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12504569616905620702.correct : P12504569616905620702.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269641, Nat.add_sub_cancel, A269641.P12504569616905620702.a, A269641.P6116820532978289742.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269641

/-! ## A269641.P14615342433763383178

`abs(1-A269538(n+1))`
-/

namespace A269641.P14615342433763383178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A269538 (n + 1)|

end

end A269641.P14615342433763383178

namespace A269641

/-- `abs(1-A269538(n+1))` -/
def P14615342433763383178.Spec : Prop :=
  ∀ n, P14615342433763383178.a n = A269641 (n + 1)

end A269641

/-! ## A269641.P16115970939186254809

`((n+1)²+n+2)*A014209(n+1)`
-/

namespace A269641.P16115970939186254809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 + n + 2 : ℤ) * A014209 (n + 1)

end

end A269641.P16115970939186254809

namespace A269641

/-- `((n+1)²+n+2)*A014209(n+1)` -/
def P16115970939186254809.Spec : Prop :=
  ∀ n, P16115970939186254809.a n = A269641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16115970939186254809.correct : P16115970939186254809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269641] [A269641.P16115970939186254809.a, A269641.P6116820532978289742.a] [A014209, A014209.P8391054817103649375.a]

end A269641

/-! ## A269641.P3614839128950776866

`∑[Δ[A005563(n)²]-A004273(n)]`
-/

namespace A269641.P3614839128950776866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269641.P3614839128950776866

namespace A269641

/-- `∑[Δ[A005563(n)²]-A004273(n)]` -/
def P3614839128950776866.Spec : Prop :=
  ∀ n, P3614839128950776866.a n = A269641 (n + 1)

end A269641

/-! ## A269641.P9565757225805190008

`A014209(n+1)/A003215(n+1)*A243201(n+1)`
-/

namespace A269641.P9565757225805190008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014209 (n + 1) : ℚ) / (A003215 (n + 1) : ℚ) * (A243201 (n + 1) : ℚ)

end

end A269641.P9565757225805190008

namespace A269641

/-- `A014209(n+1)/A003215(n+1)*A243201(n+1)` -/
def P9565757225805190008.Spec : Prop :=
  ∀ n, P9565757225805190008.a n = (A269641 (n + 1) : ℚ)

end A269641

/-! ## A269641.P15998091953284995584

`abs(n²-∑[record[A165754(n)]]²)`
-/

namespace A269641.P15998091953284995584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165754 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 2 : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2|

end

end A269641.P15998091953284995584

namespace A269641

/-- `abs(n²-∑[record[A165754(n)]]²)` -/
def P15998091953284995584.Spec : Prop :=
  ∀ n, P15998091953284995584.a n = A269641 (n + 1)

end A269641

/-! ## A269641.P6595631161879148012

`A002061(n+2)*A004116(2*(n+1))`
-/

namespace A269641.P6595631161879148012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (n + 2) * A004116 (2 * (n + 1))

end

end A269641.P6595631161879148012

namespace A269641

/-- `A002061(n+2)*A004116(2*(n+1))` -/
def P6595631161879148012.Spec : Prop :=
  ∀ n, P6595631161879148012.a n = A269641 (n + 1)

end A269641

/-! ## A269641.P6621267533969270224

`(A028387(n+1)-2)*A264754(2*n+1)`
-/

namespace A269641.P6621267533969270224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028387 (n + 1) - 2) * A264754 (2 * n + 1)

end

end A269641.P6621267533969270224

namespace A269641

/-- `(A028387(n+1)-2)*A264754(2*n+1)` -/
def P6621267533969270224.Spec : Prop :=
  ∀ n, P6621267533969270224.a n = A269641 (n + 1)

end A269641

/-! ## A269641.P16909323815577200313

`(A264754(2*n)+2*(n+1))*A264754(2*n+1)`
-/

namespace A269641.P16909323815577200313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A264754 (2 * n) + (2 * (n + 1) : ℤ)) * A264754 (2 * n + 1)

end

end A269641.P16909323815577200313

namespace A269641

/-- `(A264754(2*n)+2*(n+1))*A264754(2*n+1)` -/
def P16909323815577200313.Spec : Prop :=
  ∀ n, P16909323815577200313.a n = A269641 (n + 1)

end A269641

/-!
# A269642: Number of length-5 0..n arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269642, the canonical program `A269642.P14712120908198174048` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269642 has offset 1).

The definition of A269642 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269642.P13494580141585603849

`ogf((12+87x+22x^2+6x^3-6x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A269642.P13494580141585603849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 87, 22, 6, -6, -1] [1, -6, 15, -20, 15, -6, 1] n

end

end A269642.P13494580141585603849

namespace A269642

/-- `ogf((12+87x+22x^2+6x^3-6x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P13494580141585603849.Spec : Prop :=
  ∀ n, P13494580141585603849.a n = A269642 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13494580141585603849.correct : P13494580141585603849.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269642, Nat.add_sub_cancel, A269642.P13494580141585603849.a, A269642.P14712120908198174048.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269642

/-! ## A269642.P14712120908198174048

`(n+1)^5+5*(n+1)^4+4*(n+1)^3+6*(n+1)²-5*(n+1)+1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269642

/-- `(n+1)^5+5*(n+1)^4+4*(n+1)^3+6*(n+1)²-5*(n+1)+1` -/
def P14712120908198174048.Spec : Prop :=
  ∀ n, P14712120908198174048.a n = A269642 (n + 1)

theorem P14712120908198174048.correct : P14712120908198174048.Spec := by
  intro n
  simp only [A269642, Nat.add_sub_cancel]

end A269642

/-! ## A269642.P369932953299179262

`A269640(∑[n+4]+11)`
-/

namespace A269642.P369932953299179262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A269642.P369932953299179262

namespace A269642

/-- `A269640(∑[n+4]+11)` -/
def P369932953299179262.Spec : Prop :=
  ∀ n, P369932953299179262.a n = A269642 (n + 1)

end A269642

/-!
# A269643: Number of length-6 0..n arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269643, the canonical program `A269643.P6141481571977984564` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269643 has offset 1).

The definition of A269643 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269643.P6141481571977984564

`ogf((16+284x+392x^2+85x^3-49x^4+2x^5-14x^6+5x^7-x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269643

/-- `ogf((16+284x+392x^2+85x^3-49x^4+2x^5-14x^6+5x^7-x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P6141481571977984564.Spec : Prop :=
  ∀ n, P6141481571977984564.a n = A269643 (n + 1)

theorem P6141481571977984564.correct : P6141481571977984564.Spec := by
  intro n
  simp only [A269643, Nat.add_sub_cancel]

end A269643

/-! ## A269643.P14716824815527953836

`A269640(A166136(n+4))`
-/

namespace A269643.P14716824815527953836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (A166136 (n + 4)).toNat

end

end A269643.P14716824815527953836

namespace A269643

/-- `A269640(A166136(n+4))` -/
def P14716824815527953836.Spec : Prop :=
  ∀ n, P14716824815527953836.a n = A269643 (n + 1)

end A269643

/-!
# A269644: Number of length-7 0..n arrays with no repeated value differing from the previous repeated value by other than plus two or minus 1.

The programs for A269644, there is no canonical definition to state claims against.
-/

/-! ## A269644.P14595436574180320562

`A269640(A167614(n+5)+4)`
-/

namespace A269644.P14595436574180320562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269640 (A167614 (n + 5) + 4).toNat

end

end A269644.P14595436574180320562

/-!
# A269645: Number of nX3 arrays containing 3 copies of 0..n-1 avoiding the pattern down-up in every row and equal-up in every column.

The programs for A269645, there is no canonical definition to state claims against.
-/

/-! ## A269645.P1534307306535837251

`A269646(∑[n+3]+1)`
-/

namespace A269645.P1534307306535837251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269646 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269645.P1534307306535837251

/-! ## A269645.P2791493527821143273

`record[A269646(A198464(n+1))]`
-/

namespace A269645.P2791493527821143273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269646 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269645.P2791493527821143273

/-! ## A269645.P2870905893112991809

`record[A269646(A128373(n+2))]`
-/

namespace A269645.P2870905893112991809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269646 (A128373 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269645.P2870905893112991809

/-!
# A269647: Number of 3Xn arrays containing n copies of 0..3-1 avoiding the pattern down-up in every row and equal-up in every column.

The programs for A269647, there is no canonical definition to state claims against.
-/

/-! ## A269647.P16809769616033450808

`A269646(∑[n+2]+4)`
-/

namespace A269647.P16809769616033450808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269646 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A269647.P16809769616033450808

/-! ## A269647.P17620637410616913497

`record[A269646(A128373(n+2)+2)]`
-/

namespace A269647.P17620637410616913497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269646 (A128373 (n + 2) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269647.P17620637410616913497

/-!
# A269648: Number of 4Xn arrays containing n copies of 0..4-1 avoiding the pattern down-up in every row and equal-up in every column.

The programs for A269648, there is no canonical definition to state claims against.
-/

/-! ## A269648.P14405750983965807253

`A269646(∑[n+3]+7)`
-/

namespace A269648.P14405750983965807253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269646 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A269648.P14405750983965807253

/-!
# A269649: Number of length-n 0..n arrays with no adjacent pair x,x+1 repeated.

The programs for A269649, there is no canonical definition to state claims against.
-/

/-! ## A269649.P4008074680482163170

`A269656((n+1)²+n²)`
-/

namespace A269649.P4008074680482163170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 ((n + 1) ^ 2 + n ^ 2)

end

end A269649.P4008074680482163170

/-! ## A269649.P948859254454353926

`record[gcd(A114327(n), A269656(n+1))]`
-/

namespace A269649.P948859254454353926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A269656 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269649.P948859254454353926

/-!
# A269650: Number of length-n 0..2 arrays with no adjacent pair x,x+1 repeated.

The programs for A269650, the canonical program `A269650.P17985856445664190111` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269650 has offset 1).

The definition of A269650 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 261 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269650.P17985856445664190111

`ogf((3-18x+45x^2-65x^3+63x^4-43x^5+21x^6-6x^7+x^8)/(1-9x+33x^2-66x^3+84x^4-75x^5+47x^6-21x^7+6x^8-x^9))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269650

/-- `ogf((3-18x+45x^2-65x^3+63x^4-43x^5+21x^6-6x^7+x^8)/(1-9x+33x^2-66x^3+84x^4-75x^5+47x^6-21x^7+6x^8-x^9))` -/
def P17985856445664190111.Spec : Prop :=
  ∀ n, P17985856445664190111.a n = A269650 (n + 1)

theorem P17985856445664190111.correct : P17985856445664190111.Spec := by
  intro n
  simp only [A269650, Nat.add_sub_cancel]

end A269650

/-! ## A269650.P3185396560220083228

`A269656(∑[n+2])`
-/

namespace A269650.P3185396560220083228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269650.P3185396560220083228

namespace A269650

/-- `A269656(∑[n+2])` -/
def P3185396560220083228.Spec : Prop :=
  ∀ n, P3185396560220083228.a n = A269650 (n + 1)

end A269650

/-! ## A269650.P759422893720338089

`record[A269656(A000096(A026261(n+1)))]`
-/

namespace A269650.P759422893720338089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A000096 (A026261 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269650.P759422893720338089

namespace A269650

/-- `record[A269656(A000096(A026261(n+1)))]` -/
def P759422893720338089.Spec : Prop :=
  ∀ n, P759422893720338089.a n = A269650 (n + 1)

end A269650

/-! ## A269650.P17322047508291003533

`record[A269656(A000096(A071797(n+1)))]`
-/

namespace A269650.P17322047508291003533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A000096 (A071797 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269650.P17322047508291003533

namespace A269650

/-- `record[A269656(A000096(A071797(n+1)))]` -/
def P17322047508291003533.Spec : Prop :=
  ∀ n, P17322047508291003533.a n = A269650 (n + 1)

end A269650

/-! ## A269650.P14195472079308881549

`record[A269656(A000096(A293223(n+1)))]`
-/

namespace A269650.P14195472079308881549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A000096 (A293223 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269650.P14195472079308881549

namespace A269650

/-- `record[A269656(A000096(A293223(n+1)))]` -/
def P14195472079308881549.Spec : Prop :=
  ∀ n, P14195472079308881549.a n = A269650 (n + 1)

end A269650

/-!
# A269651: Number of length-n 0..3 arrays with no adjacent pair x,x+1 repeated.

The programs for A269651, there is no canonical definition to state claims against.
-/

/-! ## A269651.P14682487197969033296

`A269656(∑[n+3]+1)`
-/

namespace A269651.P14682487197969033296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269651.P14682487197969033296

/-!
# A269652: Number of length-n 0..4 arrays with no adjacent pair x,x+1 repeated.

The programs for A269652, there is no canonical definition to state claims against.
-/

/-! ## A269652.P18271833474111909557

`A269656(A055998(n+2))`
-/

namespace A269652.P18271833474111909557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A055998 (n + 2)).toNat

end

end A269652.P18271833474111909557

/-!
# A269653: Number of length-n 0..5 arrays with no adjacent pair x,x+1 repeated.

The programs for A269653, there is no canonical definition to state claims against.
-/

/-! ## A269653.P11021532322047379949

`A269656(∑[n+5]+6)`
-/

namespace A269653.P11021532322047379949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A269653.P11021532322047379949

/-!
# A269654: Number of length-n 0..6 arrays with no adjacent pair x,x+1 repeated.

The programs for A269654, there is no canonical definition to state claims against.
-/

/-! ## A269654.P16265525220159726207

`A269656(A052905(n+3))`
-/

namespace A269654.P16265525220159726207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A052905 (n + 3)).toNat

end

end A269654.P16265525220159726207

/-!
# A269655: Number of length-n 0..7 arrays with no adjacent pair x,x+1 repeated.

The programs for A269655, there is no canonical definition to state claims against.
-/

/-! ## A269655.P5855300460982112549

`A269656(A055999(n+4))`
-/

namespace A269655.P5855300460982112549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A055999 (n + 4)).toNat

end

end A269655.P5855300460982112549

/-!
# A269656: T(n,k) = number of length-n 0..k arrays with no adjacent pair x,x+1 repeated: infinite square array read by falling antidiagonals.

The programs for A269656, there is no canonical definition to state claims against.
-/

/-! ## A269656.P15064058346540271819

`A269776(n+1)+A184159(A091977(n))`
-/

namespace A269656.P15064058346540271819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269776 (n + 1) + A184159 (A091977 n).toNat

end

end A269656.P15064058346540271819

/-! ## A269656.P5113010702102804497

`A184159(A091977(n))+A269494(n+1)+A082859(A102480(n))`
-/

namespace A269656.P5113010702102804497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184159 (A091977 n).toNat + (A269494 (n + 1) + A082859 (A102480 n).toNat)

end

end A269656.P5113010702102804497

/-! ## A269656.P11592902078613101961

`A184159(A091977(n))+A269494(n+1)+A082859(A143632(n))`
-/

namespace A269656.P11592902078613101961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184159 (A091977 n).toNat + (A269494 (n + 1) + A082859 (A143632 n).toNat)

end

end A269656.P11592902078613101961

/-! ## A269656.P7205273873311303603

`A184159(A091977(n))+A269690(n+1)+A067898(A217304(n))`
-/

namespace A269656.P7205273873311303603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184159 (A091977 n).toNat + (A269690 (n + 1) + A067898 (A217304 n).toNat)

end

end A269656.P7205273873311303603

/-! ## A269656.P14206312285055039227

`A184159(A091977(n))+A269494(n+1)+A186745(A269129(n))`
-/

namespace A269656.P14206312285055039227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184159 (A091977 n).toNat + (A269494 (n + 1) + A186745 (A269129 n).toNat)

end

end A269656.P14206312285055039227

/-!
# A269657: Number of length-4 0..n arrays with no adjacent pair x,x+1 repeated.

The programs for A269657, the canonical program `A269657.P9434583702918928993` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269657 has offset 0).

The definition of A269657 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269657.P9434583702918928993

`(n+1)^4-n`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269657

/-- `(n+1)^4-n` -/
def P9434583702918928993.Spec : Prop :=
  ∀ n, P9434583702918928993.a n = A269657 n

theorem P9434583702918928993.correct : P9434583702918928993.Spec := by
  intro n
  simp only [A269657]

end A269657

/-! ## A269657.P2399375239285873120

`ogf((1+10x+14x^2-2x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A269657.P2399375239285873120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 14, -2, 1] [1, -5, 10, -10, 5, -1] n

end

end A269657.P2399375239285873120

namespace A269657

/-- `ogf((1+10x+14x^2-2x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2399375239285873120.Spec : Prop :=
  ∀ n, P2399375239285873120.a n = A269657 n

/-- Found by the tactic `generating_function`. -/
theorem P2399375239285873120.correct : P2399375239285873120.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269657, Nat.add_sub_cancel, A269657.P2399375239285873120.a, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269657

/-! ## A269657.P5246344673578526889

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=15, a(2)=79, a(3)=253, a(4)=621`
-/

namespace A269657.P5246344673578526889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15, 79, 253, 621] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A269657.P5246344673578526889

namespace A269657

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P5246344673578526889.Spec : Prop :=
  ∀ n, P5246344673578526889.a n = A269657 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5246344673578526889.correct : P5246344673578526889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A269657, Nat.add_sub_cancel, A269657.P5246344673578526889.a, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A269657, Nat.add_sub_cancel, A269657.P5246344673578526889.a, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A269657

/-! ## A269657.P15641703257554945654

`abs(xor(n, -1)^4-n)`
-/

namespace A269657.P15641703257554945654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-1) ^ 4 - (n : ℤ)|

end

end A269657.P15641703257554945654

namespace A269657

/-- `abs(xor(n, -1)^4-n)` -/
def P15641703257554945654.Spec : Prop :=
  ∀ n, P15641703257554945654.a n = A269657 n

end A269657

/-! ## A269657.P8287147279438120087

`abs(xor(n, -1)²²-n)`
-/

namespace A269657.P8287147279438120087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Int.xor (n : ℤ) (-1) ^ 2) ^ 2 - (n : ℤ)|

end

end A269657.P8287147279438120087

namespace A269657

/-- `abs(xor(n, -1)²²-n)` -/
def P8287147279438120087.Spec : Prop :=
  ∀ n, P8287147279438120087.a n = A269657 n

end A269657

/-! ## A269657.P4258052812734534415

`or(1, ∑[Δ[n^4]-1])`
-/

namespace A269657.P4258052812734534415
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269657.P4258052812734534415

namespace A269657

/-- `or(1, ∑[Δ[n^4]-1])` -/
def P4258052812734534415.Spec : Prop :=
  ∀ n, P4258052812734534415.a n = A269657 n

end A269657

/-! ## A269657.P15263557945378344503

`xor(1, ∑[Δ[n^4]-1])`
-/

namespace A269657.P15263557945378344503
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269657.P15263557945378344503

namespace A269657

/-- `xor(1, ∑[Δ[n^4]-1])` -/
def P15263557945378344503.Spec : Prop :=
  ∀ n, P15263557945378344503.a n = A269657 n

end A269657

/-! ## A269657.P5097624773057151716

`abs(record[(1-n)^4]-n)`
-/

namespace A269657.P5097624773057151716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)|

end

end A269657.P5097624773057151716

namespace A269657

/-- `abs(record[(1-n)^4]-n)` -/
def P5097624773057151716.Spec : Prop :=
  ∀ n, P5097624773057151716.a n = A269657 n

end A269657

/-! ## A269657.P10197563107611383657

`abs(record[(1-n)²]²-n)`
-/

namespace A269657.P10197563107611383657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2 - (n : ℤ)|

end

end A269657.P10197563107611383657

namespace A269657

/-- `abs(record[(1-n)²]²-n)` -/
def P10197563107611383657.Spec : Prop :=
  ∀ n, P10197563107611383657.a n = A269657 n

end A269657

/-! ## A269657.P16562245688847653540

`Δ[∑[n²²]-C(n, 2)]`
-/

namespace A269657.P16562245688847653540
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269657.P16562245688847653540

namespace A269657

/-- `Δ[∑[n²²]-C(n, 2)]` -/
def P16562245688847653540.Spec : Prop :=
  ∀ n, P16562245688847653540.a n = A269657 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16562245688847653540.correct : P16562245688847653540.Spec := by
  sequence_tactic Tactics.keepers_merged [A269657] [A269657.P16562245688847653540.f2, A269657.P16562245688847653540.f1, A269657.P16562245688847653540.a, A269657.P9434583702918928993.a] []

end A269657

/-! ## A269657.P12579443671379563694

`abs(or(1, n-(n+1)²²))`
-/

namespace A269657.P12579443671379563694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 ((n : ℤ) - (((n + 1) ^ 2) ^ 2 : ℤ))|

end

end A269657.P12579443671379563694

namespace A269657

/-- `abs(or(1, n-(n+1)²²))` -/
def P12579443671379563694.Spec : Prop :=
  ∀ n, P12579443671379563694.a n = A269657 n

end A269657

/-! ## A269657.P10973402557458516134

`abs(C(n+1, n)²²-n)`
-/

namespace A269657.P10973402557458516134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((Nat.choose (n + 1) n ^ 2) ^ 2 : ℤ) - (n : ℤ)|

end

end A269657.P10973402557458516134

namespace A269657

/-- `abs(C(n+1, n)²²-n)` -/
def P10973402557458516134.Spec : Prop :=
  ∀ n, P10973402557458516134.a n = A269657 n

end A269657

/-! ## A269657.P12908735487114513954

`lcm(2, (n+1)²²-n)/2`
-/

namespace A269657.P12908735487114513954
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 ((((n + 1) ^ 2) ^ 2 : ℤ) - (n : ℤ)) : ℚ) / 2

end

end A269657.P12908735487114513954

namespace A269657

/-- `lcm(2, (n+1)²²-n)/2` -/
def P12908735487114513954.Spec : Prop :=
  ∀ n, P12908735487114513954.a n = (A269657 n : ℚ)

end A269657

/-! ## A269657.P4669799082984265514

`∑[a(n-1)+2]²-n` with `a(0)=1`
-/

namespace A269657.P4669799082984265514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)

end

end A269657.P4669799082984265514

namespace A269657

/-- `∑[a(n-1)+2]²-n` -/
def P4669799082984265514.Spec : Prop :=
  ∀ n, P4669799082984265514.a n = A269657 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4669799082984265514.correct : P4669799082984265514.Spec := by
  sequence_tactic Tactics.keepers_merged [A269657] [A269657.P4669799082984265514.f1, A269657.P4669799082984265514.a, A269657.P9434583702918928993.a] []

end A269657

/-! ## A269657.P12750118820358590100

`Δ[n²²]+a(n-1)-1` with `a(0)=1`
-/

namespace A269657.P12750118820358590100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + a (n - 1) - 1

end

end A269657.P12750118820358590100

namespace A269657

/-- `Δ[n²²]+a(n-1)-1` -/
def P12750118820358590100.Spec : Prop :=
  ∀ n, P12750118820358590100.a n = A269657 n

/-- Found by the tactic `induction_first_order`. -/
theorem P12750118820358590100.correct : P12750118820358590100.Spec := by
  intro n
  induction n with
  | zero => simp [A269657, A269657.P12750118820358590100.f1, A269657.P12750118820358590100.a, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A269657, Nat.add_sub_cancel, A269657.P12750118820358590100.f1, A269657.P12750118820358590100.a, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A269657

/-! ## A269657.P7376888507597120359

`abs(lcm(n+1, (n+1)²²)-n)`
-/

namespace A269657.P7376888507597120359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.lcm (n + 1) (((n + 1) ^ 2) ^ 2) : ℤ) - (n : ℤ)|

end

end A269657.P7376888507597120359

namespace A269657

/-- `abs(lcm(n+1, (n+1)²²)-n)` -/
def P7376888507597120359.Spec : Prop :=
  ∀ n, P7376888507597120359.a n = A269657 n

end A269657

/-! ## A269657.P7207445167431070769

`abs((n+1)²²-gcd(n, 2*n))`
-/

namespace A269657.P7207445167431070769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(((n + 1) ^ 2) ^ 2 : ℤ) - (Nat.gcd n (2 * n) : ℤ)|

end

end A269657.P7207445167431070769

namespace A269657

/-- `abs((n+1)²²-gcd(n, 2*n))` -/
def P7207445167431070769.Spec : Prop :=
  ∀ n, P7207445167431070769.a n = A269657 n

end A269657

/-! ## A269657.P5792058391933043333

`a(n-1)-Δ[n-n²²]` with `a(0)=1`
-/

namespace A269657.P5792058391933043333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((n ^ 2) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - (f1 (n + 1) - f1 n)

end

end A269657.P5792058391933043333

namespace A269657

/-- `a(n-1)-Δ[n-n²²]` -/
def P5792058391933043333.Spec : Prop :=
  ∀ n, P5792058391933043333.a n = A269657 n

/-- Found by the tactic `induction_first_order`. -/
theorem P5792058391933043333.correct : P5792058391933043333.Spec := by
  intro n
  induction n with
  | zero => simp [A269657, A269657.P5792058391933043333.f1, A269657.P5792058391933043333.a, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A269657, Nat.add_sub_cancel, A269657.P5792058391933043333.f1, A269657.P5792058391933043333.a, A269657.P9434583702918928993.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A269657

/-! ## A269657.P13902549224006507295

`((n+1)^5)%((n+1)^4+1)`
-/

namespace A269657.P13902549224006507295
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 5 % ((n + 1) ^ 4 + 1)

end

end A269657.P13902549224006507295

namespace A269657

/-- `((n+1)^5)%((n+1)^4+1)` -/
def P13902549224006507295.Spec : Prop :=
  ∀ n, (P13902549224006507295.a n : ℤ) = A269657 n

end A269657

/-! ## A269657.P9762749891880573241

`gcd((n+1)²²-n, C(2, n+2))`
-/

namespace A269657.P9762749891880573241
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((((n + 1) ^ 2) ^ 2 : ℤ) - (n : ℤ)) (Nat.choose 2 (n + 2) : ℤ)

end

end A269657.P9762749891880573241

namespace A269657

/-- `gcd((n+1)²²-n, C(2, n+2))` -/
def P9762749891880573241.Spec : Prop :=
  ∀ n, (P9762749891880573241.a n : ℤ) = A269657 n

end A269657

/-!
# A269658: Number of length-5 0..n arrays with no adjacent pair x,x+1 repeated.

The programs for A269658, the canonical program `A269658.P3840257408572801458` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269658 has offset 0).

The definition of A269658 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269658.P3840257408572801458

`(n+1)^5-3*n*(n+1)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269658

/-- `(n+1)^5-3*n*(n+1)` -/
def P3840257408572801458.Spec : Prop :=
  ∀ n, P3840257408572801458.a n = A269658 n

theorem P3840257408572801458.correct : P3840257408572801458.Spec := by
  intro n
  simp only [A269658]

end A269658

/-! ## A269658.P3605420547715297053

`ogf((1+20x+84x^2+8x^3+7x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A269658.P3605420547715297053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 20, 84, 8, 7] [1, -6, 15, -20, 15, -6, 1] n

end

end A269658.P3605420547715297053

namespace A269658

/-- `ogf((1+20x+84x^2+8x^3+7x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3605420547715297053.Spec : Prop :=
  ∀ n, P3605420547715297053.a n = A269658 n

/-- Found by the tactic `generating_function`. -/
theorem P3605420547715297053.correct : P3605420547715297053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269658, Nat.add_sub_cancel, A269658.P3605420547715297053.a, A269658.P3840257408572801458.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269658

/-! ## A269658.P18319109687862935338

`(n+1)^5-∑[a(n-1)+6]` with `a(0)=0`
-/

namespace A269658.P18319109687862935338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 5 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A269658.P18319109687862935338

namespace A269658

/-- `(n+1)^5-∑[a(n-1)+6]` -/
def P18319109687862935338.Spec : Prop :=
  ∀ n, P18319109687862935338.a n = A269658 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18319109687862935338.correct : P18319109687862935338.Spec := by
  sequence_tactic Tactics.keepers_merged [A269658] [A269658.P18319109687862935338.f1, A269658.P18319109687862935338.a, A269658.P3840257408572801458.a] []

end A269658

/-! ## A269658.P8868155656823179109

`∑[A022521(n)-6*n]`
-/

namespace A269658.P8868155656823179109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022521 n - (6 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269658.P8868155656823179109

namespace A269658

/-- `∑[A022521(n)-6*n]` -/
def P8868155656823179109.Spec : Prop :=
  ∀ n, P8868155656823179109.a n = A269658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8868155656823179109.correct : P8868155656823179109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269658] [A269658.P8868155656823179109.f1, A269658.P8868155656823179109.a, A269658.P3840257408572801458.a] [A022521, A022521.P13355079520677844041.a]

end A269658

/-! ## A269658.P1076293936832968471

`(n+1)*(A258402(n)+1+n)`
-/

namespace A269658.P1076293936832968471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A258402 n + 1 + (n : ℤ))

end

end A269658.P1076293936832968471

namespace A269658

/-- `(n+1)*(A258402(n)+1+n)` -/
def P1076293936832968471.Spec : Prop :=
  ∀ n, P1076293936832968471.a n = A269658 n

/-- Found by the tactic `unfold_references`. -/
theorem P1076293936832968471.correct : P1076293936832968471.Spec := by
  intro n
  simp only [A269658, Nat.add_sub_cancel, A269658.P1076293936832968471.a, A269658.P3840257408572801458.a, A258402, A258402.P4882434139232473822.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269658

/-! ## A269658.P13128368948790417641

`abs(2*n-A269657(n))*(n+1)`
-/

namespace A269658.P13128368948790417641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - A269657 n| * (n + 1 : ℤ)

end

end A269658.P13128368948790417641

namespace A269658

/-- `abs(2*n-A269657(n))*(n+1)` -/
def P13128368948790417641.Spec : Prop :=
  ∀ n, P13128368948790417641.a n = A269658 n

end A269658

/-! ## A269658.P13659113487026349145

`(n+1)*((n+1)²²-A008585(n))`
-/

namespace A269658.P13659113487026349145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((((n + 1) ^ 2) ^ 2 : ℤ) - A008585 n)

end

end A269658.P13659113487026349145

namespace A269658

/-- `(n+1)*((n+1)²²-A008585(n))` -/
def P13659113487026349145.Spec : Prop :=
  ∀ n, P13659113487026349145.a n = A269658 n

/-- Found by the tactic `unfold_references`. -/
theorem P13659113487026349145.correct : P13659113487026349145.Spec := by
  intro n
  simp only [A269658, Nat.add_sub_cancel, A269658.P13659113487026349145.a, A269658.P3840257408572801458.a, A008585, A008585.P13732812384316341435.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269658

/-! ## A269658.P11633195638109359044

`((n+1)²²-A016777(n)+1)*(n+1)`
-/

namespace A269658.P11633195638109359044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((n + 1) ^ 2) ^ 2 : ℤ) - A016777 n + 1) * (n + 1 : ℤ)

end

end A269658.P11633195638109359044

namespace A269658

/-- `((n+1)²²-A016777(n)+1)*(n+1)` -/
def P11633195638109359044.Spec : Prop :=
  ∀ n, P11633195638109359044.a n = A269658 n

/-- Found by the tactic `unfold_references`. -/
theorem P11633195638109359044.correct : P11633195638109359044.Spec := by
  intro n
  simp only [A269658, Nat.add_sub_cancel, A269658.P11633195638109359044.a, A269658.P3840257408572801458.a, A016777, A016777.P9931792138852554157.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269658

/-! ## A269658.P9609594618906749642

`(n+1)*(A246767(n+2)-(n-2))`
-/

namespace A269658.P9609594618906749642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A246767 (n + 2) - ((n : ℤ) - 2))

end

end A269658.P9609594618906749642

namespace A269658

/-- `(n+1)*(A246767(n+2)-(n-2))` -/
def P9609594618906749642.Spec : Prop :=
  ∀ n, P9609594618906749642.a n = A269658 n

/-- Found by the tactic `unfold_references`. -/
theorem P9609594618906749642.correct : P9609594618906749642.Spec := by
  intro n
  simp only [A269658, Nat.add_sub_cancel, A269658.P9609594618906749642.a, A269658.P3840257408572801458.a, A246767, A246767.P4788069445635632835.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269658

/-! ## A269658.P9961614524641423781

`∑[Δ[A000584(n)]-A008588(n)]`
-/

namespace A269658.P9961614524641423781
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A008588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269658.P9961614524641423781

namespace A269658

/-- `∑[Δ[A000584(n)]-A008588(n)]` -/
def P9961614524641423781.Spec : Prop :=
  ∀ n, P9961614524641423781.a n = A269658 n

end A269658

/-!
# A269659: Number of length-6 0..n arrays with no adjacent pair x,x+1 repeated.

The programs for A269659, the canonical program `A269659.P8784947065599865962` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269659 has offset 1).

The definition of A269659 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269659.P8171911257279129906

`ogf((42+332x+316x^2+34x^4-4x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A269659.P8171911257279129906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [42, 332, 316, 0, 34, -4] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A269659.P8171911257279129906

namespace A269659

/-- `ogf((42+332x+316x^2+34x^4-4x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P8171911257279129906.Spec : Prop :=
  ∀ n, P8171911257279129906.a n = A269659 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8171911257279129906.correct : P8171911257279129906.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269659, Nat.add_sub_cancel, A269659.P8171911257279129906.a, A269659.P8784947065599865962.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269659

/-! ## A269659.P8784947065599865962

`(n+1)^6+6*(n+1)^5+15*(n+1)^4+14*(n+1)^3+3*(n+1)²+3*(n+1)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269659

/-- `(n+1)^6+6*(n+1)^5+15*(n+1)^4+14*(n+1)^3+3*(n+1)²+3*(n+1)` -/
def P8784947065599865962.Spec : Prop :=
  ∀ n, (P8784947065599865962.a n : ℤ) = A269659 (n + 1)

theorem P8784947065599865962.correct : P8784947065599865962.Spec := by
  intro n
  simp only [A269659, Nat.add_sub_cancel]

end A269659

/-! ## A269659.P11055026364813011896

`A269656(A167499(n+4)+1)`
-/

namespace A269659.P11055026364813011896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A167499 (n + 4) + 1).toNat

end

end A269659.P11055026364813011896

namespace A269659

/-- `A269656(A167499(n+4)+1)` -/
def P11055026364813011896.Spec : Prop :=
  ∀ n, P11055026364813011896.a n = A269659 (n + 1)

end A269659

/-!
# A269660: Number of length-7 0..n arrays with no adjacent pair x,x+1 repeated.

The programs for A269660, there is no canonical definition to state claims against.
-/

/-! ## A269660.P1978359461018516321

`record[A269656(A052905(n)+12)]`
-/

namespace A269660.P1978359461018516321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A052905 n + 12).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269660.P1978359461018516321

/-! ## A269660.P15464219407849145993

`record[A269656(A055999(n)+13)]`
-/

namespace A269660.P15464219407849145993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A055999 n + 13).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269660.P15464219407849145993

/-! ## A269660.P16978465814414905612

`A269656(A000124(n+6)+6)`
-/

namespace A269660.P16978465814414905612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269656 (A000124 (n + 6) + 6).toNat

end

end A269660.P16978465814414905612

/-!
# A269661: a(n) = Product_{i=1..n} (5^i - 4^i).

The programs for A269661, there is no canonical definition to state claims against.
-/

/-! ## A269661.P991961702397501107

`∏[5^(n+1)-4^(n+1)]`
-/

namespace A269661.P991961702397501107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ (n + 1) : ℤ) - (4 ^ (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A269661.P991961702397501107

/-! ## A269661.P14265990389376360485

`(5^(n+1)-4^(n+1))*a(n-1)` with `a(0)=1`
-/

namespace A269661.P14265990389376360485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((5 ^ (n + 1) : ℤ) - (4 ^ (n + 1) : ℤ)) * a (n - 1)

end

end A269661.P14265990389376360485

/-! ## A269661.P15271202317229155011

`a(n-1)*A005060(n+1)` with `a(0)=1`
-/

namespace A269661.P15271202317229155011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A005060 (n + 1)

end

end A269661.P15271202317229155011

/-!
# A269662: Semiprimes which are the sum of a twin prime pair plus one.

The programs for A269662, the canonical program `A269662.P3030284964706936984` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269662 has offset 1).

The definition of A269662 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 532 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269662.P9036097847656615968

`∩[A070552(n+1), A092949(n+1)]`
-/

namespace A269662.P9036097847656615968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269662.P9036097847656615968

namespace A269662

/-- `∩[A070552(n+1), A092949(n+1)]` -/
def P9036097847656615968.Spec : Prop :=
  ∀ n, (P9036097847656615968.a n : ℤ) = A269662 (n + 1)

end A269662

/-! ## A269662.P973380820814680903

`∩[A070552(n+1), A129069(n+1)]`
-/

namespace A269662.P973380820814680903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129069 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269662.P973380820814680903

namespace A269662

/-- `∩[A070552(n+1), A129069(n+1)]` -/
def P973380820814680903.Spec : Prop :=
  ∀ n, (P973380820814680903.a n : ℤ) = A269662 (n + 1)

end A269662

/-! ## A269662.P3030284964706936984

`∩[A033945(n+1), A241764(n+1)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A269662

/-- `∩[A033945(n+1), A241764(n+1)]` -/
def P3030284964706936984.Spec : Prop :=
  ∀ n, (P3030284964706936984.a n : ℤ) = A269662 (n + 1)

theorem P3030284964706936984.correct : P3030284964706936984.Spec := by
  intro n
  simp only [A269662, Nat.add_sub_cancel]

end A269662

/-! ## A269662.P5434561181295313242

`∩[A076274(n+1), A241764(n+1)]`
-/

namespace A269662.P5434561181295313242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076274 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241764 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269662.P5434561181295313242

namespace A269662

/-- `∩[A076274(n+1), A241764(n+1)]` -/
def P5434561181295313242.Spec : Prop :=
  ∀ n, (P5434561181295313242.a n : ℤ) = A269662 (n + 1)

end A269662

/-! ## A269662.P10652636058940543654

`∩[A092949(n+1), A241764(n+1)]`
-/

namespace A269662.P10652636058940543654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241764 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269662.P10652636058940543654

namespace A269662

/-- `∩[A092949(n+1), A241764(n+1)]` -/
def P10652636058940543654.Spec : Prop :=
  ∀ n, (P10652636058940543654.a n : ℤ) = A269662 (n + 1)

end A269662

/-! ## A269662.P11016899543389799009

`∩[A192868(n+1), A241764(n+1)]`
-/

namespace A269662.P11016899543389799009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192868 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241764 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269662.P11016899543389799009

namespace A269662

/-- `∩[A192868(n+1), A241764(n+1)]` -/
def P11016899543389799009.Spec : Prop :=
  ∀ n, (P11016899543389799009.a n : ℤ) = A269662 (n + 1)

end A269662

/-! ## A269662.P2780329700255697525

`∩[A046315(n+1), A105571(n+1)+1]`
-/

namespace A269662.P2780329700255697525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105571 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269662.P2780329700255697525

namespace A269662

/-- `∩[A046315(n+1), A105571(n+1)+1]` -/
def P2780329700255697525.Spec : Prop :=
  ∀ n, (P2780329700255697525.a n : ℤ) = A269662 (n + 1)

end A269662

/-! ## A269662.P7333978966822042396

`∩[A241764(n+1), A013634(n)]`
-/

namespace A269662.P7333978966822042396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241764 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013634 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269662.P7333978966822042396

namespace A269662

/-- `∩[A241764(n+1), A013634(n)]` -/
def P7333978966822042396.Spec : Prop :=
  ∀ n, (P7333978966822042396.a n : ℤ) = A269662 (n + 1)

end A269662

/-! ## A269662.P3743638554144435172

`2*p?[A001414(A123017(n+1))]-1`
-/

namespace A269662.P3743638554144435172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A123017 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A269662.P3743638554144435172

namespace A269662

/-- `2*p?[A001414(A123017(n+1))]-1` -/
def P3743638554144435172.Spec : Prop :=
  ∀ n, P3743638554144435172.a n = A269662 (n + 1)

end A269662

/-! ## A269662.P6443815738638547914

`A317439(p?[A001414(A123017(n+1))])`
-/

namespace A269662.P6443815738638547914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A123017 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A269662.P6443815738638547914

namespace A269662

/-- `A317439(p?[A001414(A123017(n+1))])` -/
def P6443815738638547914.Spec : Prop :=
  ∀ n, P6443815738638547914.a n = A269662 (n + 1)

end A269662

/-!
# A269663: Semiprimes which are the product of a twin prime pair minus one.

The programs for A269663, there is no canonical definition to state claims against.
-/

/-! ## A269663.P2010378437539102622

`2*A086870(n+1)`
-/

namespace A269663.P2010378437539102622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A086870 (n + 1)

end

end A269663.P2010378437539102622

/-! ## A269663.P6870396889845021713

`A107423(1+n)-1`
-/

namespace A269663.P6870396889845021713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107423 (1 + n) - 1

end

end A269663.P6870396889845021713

/-! ## A269663.P5804713428437473545

`(A109945(n+1)+1)²-2`
-/

namespace A269663.P5804713428437473545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109945 (n + 1) + 1) ^ 2 - 2

end

end A269663.P5804713428437473545

/-! ## A269663.P428375442209628029

`A086870(A000027(n+1))+A086870(n+1)`
-/

namespace A269663.P428375442209628029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086870 (A000027 (n + 1)).toNat + A086870 (n + 1)

end

end A269663.P428375442209628029

/-! ## A269663.P14866302546979257449

`A086870(n+1)+A086870(n+1)%A086870(n+2)`
-/

namespace A269663.P14866302546979257449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086870 (n + 1) + Int.tmod (A086870 (n + 1)) (A086870 (n + 2))

end

end A269663.P14866302546979257449

/-! ## A269663.P13781823234818804769

`∩[A103533(n+1), A120875(n+1)]`
-/

namespace A269663.P13781823234818804769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120875 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269663.P13781823234818804769

/-! ## A269663.P9964831867441362072

`2*∩[A066436(n+1), A120876(n+1)]`
-/

namespace A269663.P9964831867441362072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120876 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269663.P9964831867441362072

/-! ## A269663.P3038842564949600132

`2*∩[A066436(n+1), A102770(n+1)]`
-/

namespace A269663.P3038842564949600132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269663.P3038842564949600132

/-! ## A269663.P1111909457158941186

`A000203(A109945(n+1))²-2`
-/

namespace A269663.P1111909457158941186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A109945 (n + 1)).toNat ^ 2 - 2

end

end A269663.P1111909457158941186

/-! ## A269663.P757638274604724095

`2*∩[A102770(n+1), A256917(n+1)]`
-/

namespace A269663.P757638274604724095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269663.P757638274604724095

/-! ## A269663.P1504438775253505224

`2*∩[A120876(n+1), A256917(n+1)]`
-/

namespace A269663.P1504438775253505224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120876 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269663.P1504438775253505224

/-!
# A269664: Number of tilings of a 12 X n rectangle with 4n trominoes of any shape.

The programs for A269664, there is no canonical definition to state claims against.
-/

/-! ## A269664.P4128865916606135606

`A233320(eq[12, A002262(n)])`
-/

namespace A269664.P4128865916606135606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233320 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269664.P4128865916606135606

/-!
# A269665: For n>=0, let A_n be the set of natural numbers k such that (k^n + 1) | k!. If A is nonempty, then a(n) is the least element of A_n; otherwise a(n) = 0.

The programs for A269665, there is no canonical definition to state claims against.
-/

/-! ## A269665.P6422636169850575435

`A058084(A349590(n)+n+1)`
-/

namespace A269665.P6422636169850575435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058084 (A349590 n + (n + 1 : ℤ)).toNat

end

end A269665.P6422636169850575435

/-!
# A269666: Prime sums of five Mersenne primes.

The programs for A269666, there is no canonical definition to state claims against.
-/

/-! ## A269666.P335584776557582910

`p?[A042964(A298303(n+7))]`
-/

namespace A269666.P335584776557582910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042964 (A298303 (n + 7)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A269666.P335584776557582910

/-! ## A269666.P1786743934224077211

`p?[A014601(A114886(n+1)+8)]`
-/

namespace A269666.P1786743934224077211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (A114886 (n + 1) + 8).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A269666.P1786743934224077211

/-! ## A269666.P868869732464285064

`p?[or(3, A355571(2*(n+2)))]`
-/

namespace A269666.P868869732464285064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 (A355571 (2 * (n + 2)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A269666.P868869732464285064

/-! ## A269666.P8626797401717603665

`p?[A123167(A272978(n+5))]`
-/

namespace A269666.P8626797401717603665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123167 (A272978 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A269666.P8626797401717603665

/-! ## A269666.P8867194618585940483

`p?[A029597(A092875(n+5)-1)]`
-/

namespace A269666.P8867194618585940483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029597 (A092875 (n + 5) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A269666.P8867194618585940483

/-!
# A269667: a(n) = A270172(10*n).

The programs for A269667, there is no canonical definition to state claims against.
-/

/-! ## A269667.P11803319810546613824

`A270172(10*n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A269667.P11803319810546613824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270172 (10 * n)

end

end A269667.P11803319810546613824

/-!
# A269668: Smallest k >= 0 such that neither (k + 1)*n - k nor (k + 1)*n + k is prime.

The programs for A269668, there is no canonical definition to state claims against.
-/

/-! ## A269668.P17555592923119115960

`A129338(n+1)%(∑{p}[n+1, C(#, n)]+1)`
-/

namespace A269668.P17555592923119115960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129338 (n + 1)) ((∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n + 1 : ℕ) : ℤ)

end

end A269668.P17555592923119115960

/-! ## A269668.P1123645555909525971

`A129338(n+1)%(A061397(n+1)+1)`
-/

namespace A269668.P1123645555909525971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129338 (n + 1)) (A061397 (n + 1) + 1)

end

end A269668.P1123645555909525971

/-! ## A269668.P7492929272344309890

`(A010051(n+1)*A129338(n+1))%(n+2)`
-/

namespace A269668.P7492929272344309890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010051 (n + 1) * A129338 (n + 1)) (n + 2 : ℤ)

end

end A269668.P7492929272344309890

/-! ## A269668.P16981387787246989459

`dr(A061397(n+1)^A018896(n))`
-/

namespace A269668.P16981387787246989459
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.roundAway ((A061397 (n + 1) : ℚ) ^ (A018896 n : ℤ)))

end

end A269668.P16981387787246989459

/-! ## A269668.P15163356407887111154

`A010888(lcm(A061397(n+1), A064704(n+1)))`
-/

namespace A269668.P15163356407887111154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010888 (Int.lcm (A061397 (n + 1)) (A064704 (n + 1)))

end

end A269668.P15163356407887111154

/-!
# A269669: Numbers whose Euler totient function is equal to the sum of some fixed power of their digits.

The programs for A269669, there is no canonical definition to state claims against.
-/

/-! ## A269669.P15522676143587852123

`A353636(2*A270494(n+2))`
-/

namespace A269669.P15522676143587852123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353636 (2 * A270494 (n + 2)).toNat

end

end A269669.P15522676143587852123

/-! ## A269669.P1025381448177542629

`A032153(2*(n+1))*A260195(A226565(n+1))`
-/

namespace A269669.P1025381448177542629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032153 (2 * (n + 1)) * A260195 (A226565 (n + 1)).toNat

end

end A269669.P1025381448177542629

/-!
# A269670: Numbers whose sum of aliquot parts is equal to the sum of some fixed power of their digits.

The programs for A269670, there is no canonical definition to state claims against.
-/

/-! ## A269670.P331514285228897039

`A392144(a(n-1))` with `a(0)=2, a(1)=3, a(2)=5, a(3)=6, a(4)=7`
-/

namespace A269670.P331514285228897039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 5, 6, 7] fun n a =>
  A392144 (a (n - 1)).toNat

end

end A269670.P331514285228897039

/-! ## A269670.P14937488497402609281

`A037126(A276752(n))+n`
-/

namespace A269670.P14937488497402609281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037126 (A276752 n).toNat + (n : ℤ)

end

end A269670.P14937488497402609281

/-!
# A269671: Integers n such that the concatenation of prime(n) and prime(n+1) and also concatenation of prime(n+1) and prime(n) are prime.

The programs for A269671, there is no canonical definition to state claims against.
-/

/-! ## A269671.P4387604375853776350

`A000720(A225575(1+n))`
-/

namespace A269671.P4387604375853776350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A225575 (1 + n)).toNat

end

end A269671.P4387604375853776350

/-! ## A269671.P2621529374942971948

`A061395(p?[A034595(n+1)])`
-/

namespace A269671.P2621529374942971948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034595 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A269671.P2621529374942971948

/-! ## A269671.P2711604688559223848

`∑{d}[A225575(n+1), A061395(#)]`
-/

namespace A269671.P2711604688559223848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225575 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A269671.P2711604688559223848

/-! ## A269671.P9803502789999785752

`A058933(A225575(n+1))`
-/

namespace A269671.P9803502789999785752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A225575 (n + 1)).toNat

end

end A269671.P9803502789999785752

/-! ## A269671.P14866397297753588677

`A003963(A225575(n+1))`
-/

namespace A269671.P14866397297753588677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A225575 (n + 1)).toNat

end

end A269671.P14866397297753588677

/-!
# A269672: Number of length-n 0..n arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo n+1.

The programs for A269672, there is no canonical definition to state claims against.
-/

/-! ## A269672.P10972913699533747630

`A269678(∑[4*n]+1)`
-/

namespace A269672.P10972913699533747630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269672.P10972913699533747630

/-! ## A269672.P18244163246966576118

`record[A269678(A178218(n+1))]`
-/

namespace A269672.P18244163246966576118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A178218 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269672.P18244163246966576118

/-! ## A269672.P10895049520899174661

`record[gcd(A114327(n), A269678(n+1))]`
-/

namespace A269672.P10895049520899174661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A269678 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269672.P10895049520899174661

/-!
# A269673: Number of length-n 0..3 arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo 3+1.

The programs for A269673, the canonical program `A269673.P13105678414180610087` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269673 has offset 1).

The definition of A269673 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 184 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269673.P3830992550029997167

`ogf((4-4x-16x^2)/(1-5x+x^2+15x^3))`
-/

namespace A269673.P3830992550029997167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -4, -16] [1, -5, 1, 15] n

end

end A269673.P3830992550029997167

namespace A269673

/-- `ogf((4-4x-16x^2)/(1-5x+x^2+15x^3))` -/
def P3830992550029997167.Spec : Prop :=
  ∀ n, P3830992550029997167.a n = A269673 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3830992550029997167.correct : P3830992550029997167.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269673, Nat.add_sub_cancel, A269673.P3830992550029997167.a, A269673.P13105678414180610087.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269673

/-! ## A269673.P13105678414180610087

`5*a(n-1)-a(n-2)-15*a(n-3)` with `a(0)=4, a(1)=16, a(2)=60`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269673

/-- `5*a(n-1)-a(n-2)-15*a(n-3)` -/
def P13105678414180610087.Spec : Prop :=
  ∀ n, P13105678414180610087.a n = A269673 (n + 1)

theorem P13105678414180610087.correct : P13105678414180610087.Spec := by
  intro n
  simp only [A269673, Nat.add_sub_cancel]

end A269673

/-! ## A269673.P13549564152544619586

`A269678(∑[n+3]+1)`
-/

namespace A269673.P13549564152544619586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269673.P13549564152544619586

namespace A269673

/-- `A269678(∑[n+3]+1)` -/
def P13549564152544619586.Spec : Prop :=
  ∀ n, P13549564152544619586.a n = A269673 (n + 1)

end A269673

/-!
# A269674: Number of length-n 0..4 arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo 4+1.

The programs for A269674, the canonical program `A269674.P11858373309272128650` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269674 has offset 1).

The definition of A269674 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 155 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269674.P3730707882847037871

`ogf((5-10x-25x^2)/(1-7x+6x^2+24x^3))`
-/

namespace A269674.P3730707882847037871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -10, -25] [1, -7, 6, 24] n

end

end A269674.P3730707882847037871

namespace A269674

/-- `ogf((5-10x-25x^2)/(1-7x+6x^2+24x^3))` -/
def P3730707882847037871.Spec : Prop :=
  ∀ n, P3730707882847037871.a n = A269674 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3730707882847037871.correct : P3730707882847037871.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269674, Nat.add_sub_cancel, A269674.P3730707882847037871.a, A269674.P11858373309272128650.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269674

/-! ## A269674.P11858373309272128650

`7*a(n-1)-6*a(n-2)-24*a(n-3)` with `a(0)=5, a(1)=25, a(2)=120`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269674

/-- `7*a(n-1)-6*a(n-2)-24*a(n-3)` -/
def P11858373309272128650.Spec : Prop :=
  ∀ n, P11858373309272128650.a n = A269674 (n + 1)

theorem P11858373309272128650.correct : P11858373309272128650.Spec := by
  intro n
  simp only [A269674, Nat.add_sub_cancel]

end A269674

/-! ## A269674.P1863234087664877487

`A269678(A027379(n+2))`
-/

namespace A269674.P1863234087664877487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A027379 (n + 2)).toNat

end

end A269674.P1863234087664877487

namespace A269674

/-- `A269678(A027379(n+2))` -/
def P1863234087664877487.Spec : Prop :=
  ∀ n, P1863234087664877487.a n = A269674 (n + 1)

end A269674

/-!
# A269675: Number of length-n 0..5 arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo 5+1.

The programs for A269675, the canonical program `A269675.P16972765679098655454` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269675 has offset 1).

The definition of A269675 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 136 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269675.P2944291982526902697

`ogf((6-18x-36x^2)/(1-9x+13x^2+35x^3))`
-/

namespace A269675.P2944291982526902697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -18, -36] [1, -9, 13, 35] n

end

end A269675.P2944291982526902697

namespace A269675

/-- `ogf((6-18x-36x^2)/(1-9x+13x^2+35x^3))` -/
def P2944291982526902697.Spec : Prop :=
  ∀ n, P2944291982526902697.a n = A269675 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2944291982526902697.correct : P2944291982526902697.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269675, Nat.add_sub_cancel, A269675.P2944291982526902697.a, A269675.P16972765679098655454.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269675

/-! ## A269675.P16972765679098655454

`9*a(n-1)-13*a(n-2)-35*a(n-3)` with `a(0)=6, a(1)=36, a(2)=210`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269675

/-- `9*a(n-1)-13*a(n-2)-35*a(n-3)` -/
def P16972765679098655454.Spec : Prop :=
  ∀ n, P16972765679098655454.a n = A269675 (n + 1)

theorem P16972765679098655454.correct : P16972765679098655454.Spec := by
  intro n
  simp only [A269675, Nat.add_sub_cancel]

end A269675

/-! ## A269675.P2548995311005972664

`A269678(Δ[A264443(n)])`
-/

namespace A269675.P2548995311005972664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (f1 (n + 1) - f1 n).toNat

end

end A269675.P2548995311005972664

namespace A269675

/-- `A269678(Δ[A264443(n)])` -/
def P2548995311005972664.Spec : Prop :=
  ∀ n, P2548995311005972664.a n = A269675 (n + 1)

end A269675

/-!
# A269676: Number of length-n 0..6 arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo 6+1.

The programs for A269676, the canonical program `A269676.P1367415514169690023` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269676 has offset 1).

The definition of A269676 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 124 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269676.P805305751176524430

`ogf((7-28x-49x^2)/(1-11x+22x^2+48x^3))`
-/

namespace A269676.P805305751176524430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -28, -49] [1, -11, 22, 48] n

end

end A269676.P805305751176524430

namespace A269676

/-- `ogf((7-28x-49x^2)/(1-11x+22x^2+48x^3))` -/
def P805305751176524430.Spec : Prop :=
  ∀ n, P805305751176524430.a n = A269676 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P805305751176524430.correct : P805305751176524430.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269676, Nat.add_sub_cancel, A269676.P805305751176524430.a, A269676.P1367415514169690023.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269676

/-! ## A269676.P1367415514169690023

`11*a(n-1)-22*a(n-2)-48*a(n-3)` with `a(0)=7, a(1)=49, a(2)=336`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269676

/-- `11*a(n-1)-22*a(n-2)-48*a(n-3)` -/
def P1367415514169690023.Spec : Prop :=
  ∀ n, P1367415514169690023.a n = A269676 (n + 1)

theorem P1367415514169690023.correct : P1367415514169690023.Spec := by
  intro n
  simp only [A269676, Nat.add_sub_cancel]

end A269676

/-! ## A269676.P8404996292068491818

`A269678(A052905(3+n))`
-/

namespace A269676.P8404996292068491818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A052905 (3 + n)).toNat

end

end A269676.P8404996292068491818

namespace A269676

/-- `A269678(A052905(3+n))` -/
def P8404996292068491818.Spec : Prop :=
  ∀ n, P8404996292068491818.a n = A269676 (n + 1)

end A269676

/-!
# A269677: Number of length-n 0..7 arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo 7+1.

The programs for A269677, the canonical program `A269677.P11280054897003141330` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269677 has offset 1).

The definition of A269677 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269677.P8991328745245703364

`ogf((8-40x-64x^2)/(1-13x+33x^2+63x^3))`
-/

namespace A269677.P8991328745245703364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -40, -64] [1, -13, 33, 63] n

end

end A269677.P8991328745245703364

namespace A269677

/-- `ogf((8-40x-64x^2)/(1-13x+33x^2+63x^3))` -/
def P8991328745245703364.Spec : Prop :=
  ∀ n, P8991328745245703364.a n = A269677 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8991328745245703364.correct : P8991328745245703364.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269677, Nat.add_sub_cancel, A269677.P8991328745245703364.a, A269677.P11280054897003141330.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269677

/-! ## A269677.P11280054897003141330

`13*a(n-1)-33*a(n-2)-63*a(n-3)` with `a(0)=8, a(1)=64, a(2)=504`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269677

/-- `13*a(n-1)-33*a(n-2)-63*a(n-3)` -/
def P11280054897003141330.Spec : Prop :=
  ∀ n, P11280054897003141330.a n = A269677 (n + 1)

theorem P11280054897003141330.correct : P11280054897003141330.Spec := by
  intro n
  simp only [A269677, Nat.add_sub_cancel]

end A269677

/-! ## A269677.P1664748984982326335

`A269678(A055999(4+n))`
-/

namespace A269677.P1664748984982326335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A055999 (4 + n)).toNat

end

end A269677.P1664748984982326335

namespace A269677

/-- `A269678(A055999(4+n))` -/
def P1664748984982326335.Spec : Prop :=
  ∀ n, P1664748984982326335.a n = A269677 (n + 1)

end A269677

/-!
# A269678: T(n,k)=Number of length-n 0..k arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo k+1.

The programs for A269678, there is no canonical definition to state claims against.
-/

/-! ## A269678.P4647647925124659834

`A269467(n+1)-A285007(A326322(n))`
-/

namespace A269678.P4647647925124659834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (n + 1) - A285007 (A326322 n).toNat

end

end A269678.P4647647925124659834

/-!
# A269679: Number of length-4 0..n arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo n+1.

The programs for A269679, the canonical program `A269679.P12521275085894758293` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269679 has offset 1).

The definition of A269679 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269679.P12728355410694858294

`ogf((10+16x-6x^2+10x^3-8x^4+2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A269679.P12728355410694858294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, 16, -6, 10, -8, 2] [1, -5, 10, -10, 5, -1] n

end

end A269679.P12728355410694858294

namespace A269679

/-- `ogf((10+16x-6x^2+10x^3-8x^4+2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12728355410694858294.Spec : Prop :=
  ∀ n, P12728355410694858294.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P12521275085894758293

`A269538(n+1)+2%(n+2)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A269679

/-- `A269538(n+1)+2%(n+2)` -/
def P12521275085894758293.Spec : Prop :=
  ∀ n, P12521275085894758293.a n = A269679 (n + 1)

theorem P12521275085894758293.correct : P12521275085894758293.Spec := by
  intro n
  simp only [A269679, Nat.add_sub_cancel]

end A269679

/-! ## A269679.P5885272304364691777

`A269641(1+n)+A122553(n)`
-/

namespace A269679.P5885272304364691777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269641 (1 + n) + A122553 n

end

end A269679.P5885272304364691777

namespace A269679

/-- `A269641(1+n)+A122553(n)` -/
def P5885272304364691777.Spec : Prop :=
  ∀ n, P5885272304364691777.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P6394621224308497173

`A268458(n+1)-abs(A110331(n))`
-/

namespace A269679.P6394621224308497173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268458 (n + 1) - |A110331 n|

end

end A269679.P6394621224308497173

namespace A269679

/-- `A268458(n+1)-abs(A110331(n))` -/
def P6394621224308497173.Spec : Prop :=
  ∀ n, P6394621224308497173.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P11068502600089342256

`A268945(n+1)+A114637(n+1)`
-/

namespace A269679.P11068502600089342256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268945 (n + 1) + A114637 (n + 1)

end

end A269679.P11068502600089342256

namespace A269679

/-- `A268945(n+1)+A114637(n+1)` -/
def P11068502600089342256.Spec : Prop :=
  ∀ n, P11068502600089342256.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P12893047028264952535

`A269641(n+1)+3-A000038(n)`
-/

namespace A269679.P12893047028264952535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269641 (n + 1) + (3 - A000038 n)

end

end A269679.P12893047028264952535

namespace A269679

/-- `A269641(n+1)+3-A000038(n)` -/
def P12893047028264952535.Spec : Prop :=
  ∀ n, P12893047028264952535.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P14792998196337959173

`A269538(n+1)+A081729(A001316(n))`
-/

namespace A269679.P14792998196337959173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269538 (n + 1) + A081729 (A001316 n).toNat

end

end A269679.P14792998196337959173

namespace A269679

/-- `A269538(n+1)+A081729(A001316(n))` -/
def P14792998196337959173.Spec : Prop :=
  ∀ n, P14792998196337959173.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P9251618932070951684

`A316828(A038573(n))+A269538(n+1)`
-/

namespace A269679.P9251618932070951684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316828 (A038573 n).toNat + A269538 (n + 1)

end

end A269679.P9251618932070951684

namespace A269679

/-- `A316828(A038573(n))+A269538(n+1)` -/
def P9251618932070951684.Spec : Prop :=
  ∀ n, P9251618932070951684.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P12186340820379520818

`A269538(n+1)+A091818(A020639(n+1))`
-/

namespace A269679.P12186340820379520818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269538 (n + 1) + A091818 (A020639 (n + 1)).toNat

end

end A269679.P12186340820379520818

namespace A269679

/-- `A269538(n+1)+A091818(A020639(n+1))` -/
def P12186340820379520818.Spec : Prop :=
  ∀ n, P12186340820379520818.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P2352339882730102698

`A269641(n+1)+A014963(A132171(n))`
-/

namespace A269679.P2352339882730102698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269641 (n + 1) + A014963 (A132171 n).toNat

end

end A269679.P2352339882730102698

namespace A269679

/-- `A269641(n+1)+A014963(A132171(n))` -/
def P2352339882730102698.Spec : Prop :=
  ∀ n, P2352339882730102698.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P8366986285361794195

`A268945(n+1)+A028242(A103517(n))`
-/

namespace A269679.P8366986285361794195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268945 (n + 1) + A028242 (A103517 n).toNat

end

end A269679.P8366986285361794195

namespace A269679

/-- `A268945(n+1)+A028242(A103517(n))` -/
def P8366986285361794195.Spec : Prop :=
  ∀ n, P8366986285361794195.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P7033315361059917232

`A268945(n+1)+A140472(A062545(n))`
-/

namespace A269679.P7033315361059917232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268945 (n + 1) + A140472 (A062545 n).toNat

end

end A269679.P7033315361059917232

namespace A269679

/-- `A268945(n+1)+A140472(A062545(n))` -/
def P7033315361059917232.Spec : Prop :=
  ∀ n, P7033315361059917232.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P11911000469666222114

`A269538(n+1)+A107279(A007843(n))`
-/

namespace A269679.P11911000469666222114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269538 (n + 1) + A107279 (A007843 n).toNat

end

end A269679.P11911000469666222114

namespace A269679

/-- `A269538(n+1)+A107279(A007843(n))` -/
def P11911000469666222114.Spec : Prop :=
  ∀ n, P11911000469666222114.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P13494392022311065982

`A269538(n+1)+and(2, A055099(A121857(n)))`
-/

namespace A269679.P13494392022311065982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269538 (n + 1) + Int.land 2 (A055099 (A121857 n).toNat)

end

end A269679.P13494392022311065982

namespace A269679

/-- `A269538(n+1)+and(2, A055099(A121857(n)))` -/
def P13494392022311065982.Spec : Prop :=
  ∀ n, P13494392022311065982.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P17598880676244403963

`A269538(n+1)+A107279(2*n)`
-/

namespace A269679.P17598880676244403963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269538 (n + 1) + A107279 (2 * n)

end

end A269679.P17598880676244403963

namespace A269679

/-- `A269538(n+1)+A107279(2*n)` -/
def P17598880676244403963.Spec : Prop :=
  ∀ n, P17598880676244403963.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P14268354410092699140

`A269538(n+1)+A048272(A000040(n+1))`
-/

namespace A269679.P14268354410092699140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269538 (n + 1) + A048272 (A000040 (n + 1)).toNat

end

end A269679.P14268354410092699140

namespace A269679

/-- `A269538(n+1)+A048272(A000040(n+1))` -/
def P14268354410092699140.Spec : Prop :=
  ∀ n, P14268354410092699140.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P14589031949027472811

`A269641(n+1)+A014963(A048883(n))`
-/

namespace A269679.P14589031949027472811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269641 (n + 1) + A014963 (A048883 n).toNat

end

end A269679.P14589031949027472811

namespace A269679

/-- `A269641(n+1)+A014963(A048883(n))` -/
def P14589031949027472811.Spec : Prop :=
  ∀ n, P14589031949027472811.a n = A269679 (n + 1)

end A269679

/-! ## A269679.P8349977820835862562

`A269641(n+1)+A020639(A178337(n+1))`
-/

namespace A269679.P8349977820835862562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269641 (n + 1) + A020639 (A178337 (n + 1)).toNat

end

end A269679.P8349977820835862562

namespace A269679

/-- `A269641(n+1)+A020639(A178337(n+1))` -/
def P8349977820835862562.Spec : Prop :=
  ∀ n, P8349977820835862562.a n = A269679 (n + 1)

end A269679

/-!
# A269680: Number of length-5 0..n arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo n+1.

The programs for A269680, the canonical program `A269680.P15881582657490961797` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269680 has offset 1).

The definition of A269680 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269680.P15881582657490961797

`ogf((14+90x-14x^2+80x^3-72x^4+26x^5-4x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269680

/-- `ogf((14+90x-14x^2+80x^3-72x^4+26x^5-4x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P15881582657490961797.Spec : Prop :=
  ∀ n, P15881582657490961797.a n = A269680 (n + 1)

theorem P15881582657490961797.correct : P15881582657490961797.Spec := by
  intro n
  simp only [A269680, Nat.add_sub_cancel]

end A269680

/-! ## A269680.P14461890635208466072

`A269678(A167499(n+3))`
-/

namespace A269680.P14461890635208466072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A167499 (n + 3)).toNat

end

end A269680.P14461890635208466072

namespace A269680

/-- `A269678(A167499(n+3))` -/
def P14461890635208466072.Spec : Prop :=
  ∀ n, P14461890635208466072.a n = A269680 (n + 1)

end A269680

/-!
# A269681: Number of length-6 0..n arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo n+1.

The programs for A269681, the canonical program `A269681.P10871737978025658651` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269681 has offset 1).

The definition of A269681 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269681.P10871737978025658651

`ogf((22+308x+204x^2+490x^3-478x^4+252x^5-92x^6+14x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269681

/-- `ogf((22+308x+204x^2+490x^3-478x^4+252x^5-92x^6+14x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P10871737978025658651.Spec : Prop :=
  ∀ n, P10871737978025658651.a n = A269681 (n + 1)

theorem P10871737978025658651.correct : P10871737978025658651.Spec := by
  intro n
  simp only [A269681, Nat.add_sub_cancel]

end A269681

/-! ## A269681.P15995896550556125199

`A269678(A167499(n+4)+1)`
-/

namespace A269681.P15995896550556125199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A167499 (n + 4) + 1).toNat

end

end A269681.P15995896550556125199

namespace A269681

/-- `A269678(A167499(n+4)+1)` -/
def P15995896550556125199.Spec : Prop :=
  ∀ n, P15995896550556125199.a n = A269681 (n + 1)

end A269681

/-!
# A269682: Number of length-7 0..n arrays with no repeated value differing from the previous repeated value by other than plus or minus one modulo n+1.

The programs for A269682, there is no canonical definition to state claims against.
-/

/-! ## A269682.P10303088106886254623

`A269678(A167487(n+5))`
-/

namespace A269682.P10303088106886254623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269678 (A167487 (n + 5)).toNat

end

end A269682.P10303088106886254623

/-!
# A269683: Number of length-n 0..n arrays with no repeated value differing from the previous repeated value by plus or minus one modulo n+1.

The programs for A269683, there is no canonical definition to state claims against.
-/

/-! ## A269683.P3766232606301159733

`A269690(∑[4*n]+1)`
-/

namespace A269683.P3766232606301159733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269683.P3766232606301159733

/-! ## A269683.P4596436809486277441

`record[A003982(n)*A269690(n+1)]`
-/

namespace A269683.P4596436809486277441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A269690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269683.P4596436809486277441

/-! ## A269683.P10729777131841188666

`record[gcd(A114327(n), A269690(n+1))]`
-/

namespace A269683.P10729777131841188666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A269690 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269683.P10729777131841188666

/-!
# A269684: Number of length-n 0..2 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 2+1.

The programs for A269684, the canonical program `A269684.P16578745510395572229` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269684 has offset 1).

The definition of A269684 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 259 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269684.P12289446132275918557

`ogf((3-3x)/(1-4x+3x^2+2x^3))`
-/

namespace A269684.P12289446132275918557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -3] [1, -4, 3, 2] n

end

end A269684.P12289446132275918557

namespace A269684

/-- `ogf((3-3x)/(1-4x+3x^2+2x^3))` -/
def P12289446132275918557.Spec : Prop :=
  ∀ n, P12289446132275918557.a n = A269684 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12289446132275918557.correct : P12289446132275918557.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269684, Nat.add_sub_cancel, A269684.P12289446132275918557.a, A269684.P16578745510395572229.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269684

/-! ## A269684.P16578745510395572229

`4*a(n-1)-3*a(n-2)-2*a(n-3)` with `a(0)=3, a(1)=9, a(2)=27`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269684

/-- `4*a(n-1)-3*a(n-2)-2*a(n-3)` -/
def P16578745510395572229.Spec : Prop :=
  ∀ n, P16578745510395572229.a n = A269684 (n + 1)

theorem P16578745510395572229.correct : P16578745510395572229.Spec := by
  intro n
  simp only [A269684, Nat.add_sub_cancel]

end A269684

/-! ## A269684.P10901052724118229742

`3*A106514(n)`
-/

namespace A269684.P10901052724118229742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A106514 n

end

end A269684.P10901052724118229742

namespace A269684

/-- `3*A106514(n)` -/
def P10901052724118229742.Spec : Prop :=
  ∀ n, P10901052724118229742.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10901052724118229742.correct : P10901052724118229742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P10901052724118229742.a, A269684.P16578745510395572229.a] [A106514, A106514.P12457227440976886463.a]

end A269684

/-! ## A269684.P9002346998056413391

`∑[3*A156664(n)]`
-/

namespace A269684.P9002346998056413391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A156664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269684.P9002346998056413391

namespace A269684

/-- `∑[3*A156664(n)]` -/
def P9002346998056413391.Spec : Prop :=
  ∀ n, P9002346998056413391.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9002346998056413391.correct : P9002346998056413391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P9002346998056413391.f1, A269684.P9002346998056413391.a, A269684.P16578745510395572229.a] [A156664, A156664.P8435972975703296166.a, A000129, A000129.P3563729298025900801.a]

end A269684

/-! ## A269684.P15448729631037615388

`Δ[3*A094706(n)]`
-/

namespace A269684.P15448729631037615388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A094706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269684.P15448729631037615388

namespace A269684

/-- `Δ[3*A094706(n)]` -/
def P15448729631037615388.Spec : Prop :=
  ∀ n, P15448729631037615388.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15448729631037615388.correct : P15448729631037615388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P15448729631037615388.f1, A269684.P15448729631037615388.a, A269684.P16578745510395572229.a] [A094706, A094706.P604253351711443591.a, A000129, A000129.P3563729298025900801.a]

end A269684

/-! ## A269684.P11984366407343595552

`3*Δ[A094723(n)-2^n]`
-/

namespace A269684.P11984366407343595552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094723 n - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (f1 (n + 1) - f1 n)

end

end A269684.P11984366407343595552

namespace A269684

/-- `3*Δ[A094723(n)-2^n]` -/
def P11984366407343595552.Spec : Prop :=
  ∀ n, P11984366407343595552.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11984366407343595552.correct : P11984366407343595552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P11984366407343595552.f1, A269684.P11984366407343595552.a, A269684.P16578745510395572229.a] [A094723, A094723.P8528676837735626446.a, A000129, A000129.P3563729298025900801.a]

end A269684

/-! ## A269684.P6134455183682066373

`3*∑[A052542(n+1)-2^n]`
-/

namespace A269684.P6134455183682066373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 (n + 1) - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269684.P6134455183682066373

namespace A269684

/-- `3*∑[A052542(n+1)-2^n]` -/
def P6134455183682066373.Spec : Prop :=
  ∀ n, P6134455183682066373.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6134455183682066373.correct : P6134455183682066373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P6134455183682066373.f1, A269684.P6134455183682066373.a, A269684.P16578745510395572229.a] [A052542, A052542.P15719751164566101536.a]

end A269684

/-! ## A269684.P16650075480793755066

`∑{#}[n+1, C(n+1, #)*A099942(#)]`
-/

namespace A269684.P16650075480793755066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A099942 k

end

end A269684.P16650075480793755066

namespace A269684

/-- `∑{#}[n+1, C(n+1, #)*A099942(#)]` -/
def P16650075480793755066.Spec : Prop :=
  ∀ n, P16650075480793755066.a n = A269684 (n + 1)

end A269684

/-! ## A269684.P6040241792027983433

`3*∑[A094723(n)-A000129(n)]`
-/

namespace A269684.P6040241792027983433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094723 n - A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269684.P6040241792027983433

namespace A269684

/-- `3*∑[A094723(n)-A000129(n)]` -/
def P6040241792027983433.Spec : Prop :=
  ∀ n, P6040241792027983433.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6040241792027983433.correct : P6040241792027983433.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P6040241792027983433.f1, A269684.P6040241792027983433.a, A269684.P16578745510395572229.a] [A000129, A000129.P3563729298025900801.a, A094723, A094723.P8528676837735626446.a]

end A269684

/-! ## A269684.P9362014028072779521

`3*Δ[A000129(n+2)-A000079(n+1)]`
-/

namespace A269684.P9362014028072779521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 2) - A000079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (f1 (n + 1) - f1 n)

end

end A269684.P9362014028072779521

namespace A269684

/-- `3*Δ[A000129(n+2)-A000079(n+1)]` -/
def P9362014028072779521.Spec : Prop :=
  ∀ n, P9362014028072779521.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9362014028072779521.correct : P9362014028072779521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P9362014028072779521.f1, A269684.P9362014028072779521.a, A269684.P16578745510395572229.a] [A000079, A000079.P10855139691139572931.a, A000129, A000129.P3563729298025900801.a]

end A269684

/-! ## A269684.P2136895651548559862

`A106514(n+1)+A094706(n)-A000129(n)`
-/

namespace A269684.P2136895651548559862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106514 (n + 1) + (A094706 n - A000129 n)

end

end A269684.P2136895651548559862

namespace A269684

/-- `A106514(n+1)+A094706(n)-A000129(n)` -/
def P2136895651548559862.Spec : Prop :=
  ∀ n, P2136895651548559862.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2136895651548559862.correct : P2136895651548559862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P2136895651548559862.a, A269684.P16578745510395572229.a] [A000129, A000129.P3563729298025900801.a, A094706, A094706.P604253351711443591.a, A106514, A106514.P12457227440976886463.a]

end A269684

/-! ## A269684.P9472225152425662541

`A000129(n+1)+A106514(n)+A094706(n+1)`
-/

namespace A269684.P9472225152425662541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) + (A106514 n + A094706 (n + 1))

end

end A269684.P9472225152425662541

namespace A269684

/-- `A000129(n+1)+A106514(n)+A094706(n+1)` -/
def P9472225152425662541.Spec : Prop :=
  ∀ n, P9472225152425662541.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9472225152425662541.correct : P9472225152425662541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P9472225152425662541.a, A269684.P16578745510395572229.a] [A000129, A000129.P3563729298025900801.a, A094706, A094706.P604253351711443591.a, A106514, A106514.P12457227440976886463.a]

end A269684

/-! ## A269684.P17707410072879257354

`A106514(n+1)+A106514(n)-A001333(n+1)`
-/

namespace A269684.P17707410072879257354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106514 (n + 1) + (A106514 n - A001333 (n + 1))

end

end A269684.P17707410072879257354

namespace A269684

/-- `A106514(n+1)+A106514(n)-A001333(n+1)` -/
def P17707410072879257354.Spec : Prop :=
  ∀ n, P17707410072879257354.a n = A269684 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17707410072879257354.correct : P17707410072879257354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269684] [A269684.P17707410072879257354.a, A269684.P16578745510395572229.a] [A001333, A001333.P7655660048620087713.a, A106514, A106514.P12457227440976886463.a]

end A269684

/-!
# A269685: Number of length-n 0..3 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 3+1.

The programs for A269685, the canonical program `A269685.P8607323479375273820` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269685 has offset 1).

The definition of A269685 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 180 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269685.P6213367678711771061

`ogf((4-8x-4x^2)/(1-6x+7x^2+6x^3))`
-/

namespace A269685.P6213367678711771061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -8, -4] [1, -6, 7, 6] n

end

end A269685.P6213367678711771061

namespace A269685

/-- `ogf((4-8x-4x^2)/(1-6x+7x^2+6x^3))` -/
def P6213367678711771061.Spec : Prop :=
  ∀ n, P6213367678711771061.a n = A269685 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6213367678711771061.correct : P6213367678711771061.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269685, Nat.add_sub_cancel, A269685.P6213367678711771061.a, A269685.P8607323479375273820.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269685

/-! ## A269685.P8607323479375273820

`6*a(n-1)-7*a(n-2)-6*a(n-3)` with `a(0)=4, a(1)=16, a(2)=64`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269685

/-- `6*a(n-1)-7*a(n-2)-6*a(n-3)` -/
def P8607323479375273820.Spec : Prop :=
  ∀ n, P8607323479375273820.a n = A269685 (n + 1)

theorem P8607323479375273820.correct : P8607323479375273820.Spec := by
  intro n
  simp only [A269685, Nat.add_sub_cancel]

end A269685

/-! ## A269685.P7047889969567286312

`Δ[A007482(1+n)-A008776(n)]`
-/

namespace A269685.P7047889969567286312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007482 (1 + n) - A008776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269685.P7047889969567286312

namespace A269685

/-- `Δ[A007482(1+n)-A008776(n)]` -/
def P7047889969567286312.Spec : Prop :=
  ∀ n, P7047889969567286312.a n = A269685 (n + 1)

end A269685

/-! ## A269685.P14877212249843713516

`2*(A055099(n+1)-A008776(n))`
-/

namespace A269685.P14877212249843713516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A055099 (n + 1) - A008776 n)

end

end A269685.P14877212249843713516

namespace A269685

/-- `2*(A055099(n+1)-A008776(n))` -/
def P14877212249843713516.Spec : Prop :=
  ∀ n, P14877212249843713516.a n = A269685 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14877212249843713516.correct : P14877212249843713516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269685] [A269685.P14877212249843713516.a, A269685.P8607323479375273820.a] [A008776, A008776.P11088121667404015999.a, A055099, A055099.P1268374747085315811.a]

end A269685

/-! ## A269685.P10476232465443299113

`2*A055099(n+1)-A003946(n+1)`
-/

namespace A269685.P10476232465443299113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055099 (n + 1) - A003946 (n + 1)

end

end A269685.P10476232465443299113

namespace A269685

/-- `2*A055099(n+1)-A003946(n+1)` -/
def P10476232465443299113.Spec : Prop :=
  ∀ n, P10476232465443299113.a n = A269685 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10476232465443299113.correct : P10476232465443299113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269685] [A269685.P10476232465443299113.a, A269685.P8607323479375273820.a] [A003946, A003946.P16906267465822723131.a, A055099, A055099.P1268374747085315811.a]

end A269685

/-! ## A269685.P15758052149482060310

`A269690(∑[n+3]+1)`
-/

namespace A269685.P15758052149482060310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269685.P15758052149482060310

namespace A269685

/-- `A269690(∑[n+3]+1)` -/
def P15758052149482060310.Spec : Prop :=
  ∀ n, P15758052149482060310.a n = A269685 (n + 1)

end A269685

/-!
# A269686: Number of length-n 0..4 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 4+1.

The programs for A269686, the canonical program `A269686.P15524047986623488467` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269686 has offset 1).

The definition of A269686 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 149 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269686.P3491593190114388195

`ogf((5-15x-10x^2)/(1-8x+13x^2+12x^3))`
-/

namespace A269686.P3491593190114388195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -15, -10] [1, -8, 13, 12] n

end

end A269686.P3491593190114388195

namespace A269686

/-- `ogf((5-15x-10x^2)/(1-8x+13x^2+12x^3))` -/
def P3491593190114388195.Spec : Prop :=
  ∀ n, P3491593190114388195.a n = A269686 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3491593190114388195.correct : P3491593190114388195.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269686, Nat.add_sub_cancel, A269686.P3491593190114388195.a, A269686.P15524047986623488467.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269686

/-! ## A269686.P15524047986623488467

`8*a(n-1)-13*a(n-2)-12*a(n-3)` with `a(0)=5, a(1)=25, a(2)=125`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269686

/-- `8*a(n-1)-13*a(n-2)-12*a(n-3)` -/
def P15524047986623488467.Spec : Prop :=
  ∀ n, P15524047986623488467.a n = A269686 (n + 1)

theorem P15524047986623488467.correct : P15524047986623488467.Spec := by
  intro n
  simp only [A269686, Nat.add_sub_cancel]

end A269686

/-! ## A269686.P3334200385362492643

`A269690(A027379(n+2))`
-/

namespace A269686.P3334200385362492643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (A027379 (n + 2)).toNat

end

end A269686.P3334200385362492643

namespace A269686

/-- `A269690(A027379(n+2))` -/
def P3334200385362492643.Spec : Prop :=
  ∀ n, P3334200385362492643.a n = A269686 (n + 1)

end A269686

/-!
# A269687: Number of length-n 0..5 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 5+1.

The programs for A269687, the canonical program `A269687.P15072260034128072859` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269687 has offset 1).

The definition of A269687 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 131 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269687.P1970646693620794390

`ogf((6-24x-18x^2)/(1-10x+21x^2+20x^3))`
-/

namespace A269687.P1970646693620794390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -24, -18] [1, -10, 21, 20] n

end

end A269687.P1970646693620794390

namespace A269687

/-- `ogf((6-24x-18x^2)/(1-10x+21x^2+20x^3))` -/
def P1970646693620794390.Spec : Prop :=
  ∀ n, P1970646693620794390.a n = A269687 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1970646693620794390.correct : P1970646693620794390.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269687, Nat.add_sub_cancel, A269687.P1970646693620794390.a, A269687.P15072260034128072859.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269687

/-! ## A269687.P15072260034128072859

`10*a(n-1)-21*a(n-2)-20*a(n-3)` with `a(0)=6, a(1)=36, a(2)=216`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269687

/-- `10*a(n-1)-21*a(n-2)-20*a(n-3)` -/
def P15072260034128072859.Spec : Prop :=
  ∀ n, P15072260034128072859.a n = A269687 (n + 1)

theorem P15072260034128072859.correct : P15072260034128072859.Spec := by
  intro n
  simp only [A269687, Nat.add_sub_cancel]

end A269687

/-! ## A269687.P17229382883172786295

`A269690(n+7+∑[n+4])`
-/

namespace A269687.P17229382883172786295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (n + 7 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269687.P17229382883172786295

namespace A269687

/-- `A269690(n+7+∑[n+4])` -/
def P17229382883172786295.Spec : Prop :=
  ∀ n, P17229382883172786295.a n = A269687 (n + 1)

end A269687

/-!
# A269688: Number of length-n 0..6 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 6+1.

The programs for A269688, the canonical program `A269688.P4660659063412084423` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269688 has offset 1).

The definition of A269688 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269688.P7200664191695876152

`ogf((7-35x-28x^2)/(1-12x+31x^2+30x^3))`
-/

namespace A269688.P7200664191695876152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -35, -28] [1, -12, 31, 30] n

end

end A269688.P7200664191695876152

namespace A269688

/-- `ogf((7-35x-28x^2)/(1-12x+31x^2+30x^3))` -/
def P7200664191695876152.Spec : Prop :=
  ∀ n, P7200664191695876152.a n = A269688 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7200664191695876152.correct : P7200664191695876152.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269688, Nat.add_sub_cancel, A269688.P7200664191695876152.a, A269688.P4660659063412084423.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269688

/-! ## A269688.P4660659063412084423

`12*a(n-1)-31*a(n-2)-30*a(n-3)` with `a(0)=7, a(1)=49, a(2)=343`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269688

/-- `12*a(n-1)-31*a(n-2)-30*a(n-3)` -/
def P4660659063412084423.Spec : Prop :=
  ∀ n, P4660659063412084423.a n = A269688 (n + 1)

theorem P4660659063412084423.correct : P4660659063412084423.Spec := by
  intro n
  simp only [A269688, Nat.add_sub_cancel]

end A269688

/-! ## A269688.P10644839786606858754

`A269690(A052905(n+3))`
-/

namespace A269688.P10644839786606858754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (A052905 (n + 3)).toNat

end

end A269688.P10644839786606858754

namespace A269688

/-- `A269690(A052905(n+3))` -/
def P10644839786606858754.Spec : Prop :=
  ∀ n, P10644839786606858754.a n = A269688 (n + 1)

end A269688

/-!
# A269689: Number of length-n 0..7 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 7+1.

The programs for A269689, the canonical program `A269689.P13303537573144435380` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269689 has offset 1).

The definition of A269689 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269689.P5212335624123420916

`ogf((8-48x-40x^2)/(1-14x+43x^2+42x^3))`
-/

namespace A269689.P5212335624123420916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -48, -40] [1, -14, 43, 42] n

end

end A269689.P5212335624123420916

namespace A269689

/-- `ogf((8-48x-40x^2)/(1-14x+43x^2+42x^3))` -/
def P5212335624123420916.Spec : Prop :=
  ∀ n, P5212335624123420916.a n = A269689 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5212335624123420916.correct : P5212335624123420916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269689, Nat.add_sub_cancel, A269689.P5212335624123420916.a, A269689.P13303537573144435380.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269689

/-! ## A269689.P13303537573144435380

`14*a(n-1)-43*a(n-2)-42*a(n-3)` with `a(0)=8, a(1)=64, a(2)=512`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269689

/-- `14*a(n-1)-43*a(n-2)-42*a(n-3)` -/
def P13303537573144435380.Spec : Prop :=
  ∀ n, P13303537573144435380.a n = A269689 (n + 1)

theorem P13303537573144435380.correct : P13303537573144435380.Spec := by
  intro n
  simp only [A269689, Nat.add_sub_cancel]

end A269689

/-! ## A269689.P11940884413361179938

`A269690(A055999(4+n))`
-/

namespace A269689.P11940884413361179938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (A055999 (4 + n)).toNat

end

end A269689.P11940884413361179938

namespace A269689

/-- `A269690(A055999(4+n))` -/
def P11940884413361179938.Spec : Prop :=
  ∀ n, P11940884413361179938.a n = A269689 (n + 1)

end A269689

/-!
# A269690: T(n,k)=Number of length-n 0..k arrays with no repeated value differing from the previous repeated value by plus or minus one modulo k+1.

The programs for A269690, there is no canonical definition to state claims against.
-/

/-! ## A269690.P10351920664627387777

`A269494(n+1)-A198316(A143632(n))`
-/

namespace A269690.P10351920664627387777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (n + 1) - A198316 (A143632 n).toNat

end

end A269690.P10351920664627387777

/-! ## A269690.P3067657772725168827

`A269494(n+1)-A010893(A024462(n))`
-/

namespace A269690.P3067657772725168827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (n + 1) - A010893 ((A024462 n).toNat + 13)

end

end A269690.P3067657772725168827

/-! ## A269690.P5326786442593184412

`A269776(n+1)-A067898(A217304(n))`
-/

namespace A269690.P5326786442593184412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269776 (n + 1) - A067898 (A217304 n).toNat

end

end A269690.P5326786442593184412

/-! ## A269690.P10607811528402121265

`A269494(n+1)-A186745(A105868(n))`
-/

namespace A269690.P10607811528402121265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (n + 1) - A186745 (A105868 n).toNat

end

end A269690.P10607811528402121265

/-! ## A269690.P3737341257426239840

`A269494(n+1)-A002266(A185213(n))`
-/

namespace A269690.P3737341257426239840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269494 (n + 1) - A002266 (A185213 n).toNat

end

end A269690.P3737341257426239840

/-!
# A269691: Number of length-5 0..n arrays with no repeated value differing from the previous repeated value by plus or minus one modulo n+1.

The programs for A269691, the canonical program `A269691.P16403173758383838752` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269691 has offset 1).

The definition of A269691 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269691.P16403173758383838752

`ogf((24+57x+98x^2-134x^3+114x^4-47x^5+8x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269691

/-- `ogf((24+57x+98x^2-134x^3+114x^4-47x^5+8x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P16403173758383838752.Spec : Prop :=
  ∀ n, P16403173758383838752.a n = A269691 (n + 1)

theorem P16403173758383838752.correct : P16403173758383838752.Spec := by
  intro n
  simp only [A269691, Nat.add_sub_cancel]

end A269691

/-! ## A269691.P1599356932600087987

`A269690(A167499(n+3))`
-/

namespace A269691.P1599356932600087987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (A167499 (n + 3)).toNat

end

end A269691.P1599356932600087987

namespace A269691

/-- `A269690(A167499(n+3))` -/
def P1599356932600087987.Spec : Prop :=
  ∀ n, P1599356932600087987.a n = A269691 (n + 1)

end A269691

/-!
# A269692: Number of length-6 0..n arrays with no repeated value differing from the previous repeated value by plus or minus one modulo n+1.

The programs for A269692, the canonical program `A269692.P13228665240424273090` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269692 has offset 1).

The definition of A269692 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269692.P13228665240424273090

`ogf((40+245x+709x^2-718x^3+750x^4-427x^5+141x^6-20x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269692

/-- `ogf((40+245x+709x^2-718x^3+750x^4-427x^5+141x^6-20x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P13228665240424273090.Spec : Prop :=
  ∀ n, P13228665240424273090.a n = A269692 (n + 1)

theorem P13228665240424273090.correct : P13228665240424273090.Spec := by
  intro n
  simp only [A269692, Nat.add_sub_cancel]

end A269692

/-! ## A269692.P8809983016804585722

`A269690(A166136(n+4))`
-/

namespace A269692.P8809983016804585722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (A166136 (n + 4)).toNat

end

end A269692.P8809983016804585722

namespace A269692

/-- `A269690(A166136(n+4))` -/
def P8809983016804585722.Spec : Prop :=
  ∀ n, P8809983016804585722.a n = A269692 (n + 1)

end A269692

/-!
# A269693: Number of length-7 0..n arrays with no repeated value differing from the previous repeated value by plus or minus one modulo n+1.

The programs for A269693, there is no canonical definition to state claims against.
-/

/-! ## A269693.P16499918077734846728

`A269690(A056119(n)+28)`
-/

namespace A269693.P16499918077734846728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269690 (A056119 n + 28).toNat

end

end A269693.P16499918077734846728

/-!
# A269694: Product of first n nonzero Jacobsthal numbers (A001045).

The programs for A269694, there is no canonical definition to state claims against.
-/

/-! ## A269694.P4099776178531866315

`abs(A015013(n+1))`
-/

namespace A269694.P4099776178531866315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A015013 (n + 1)|

end

end A269694.P4099776178531866315

/-! ## A269694.P543166802626178387

`∏[abs(∑[(-2)^n])]`
-/

namespace A269694.P543166802626178387
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A269694.P543166802626178387

/-! ## A269694.P9246590519997498116

`lcm((-1)^n, ∏[∑[(-2)^n]])`
-/

namespace A269694.P9246590519997498116
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((-1) ^ n) (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A269694.P9246590519997498116

/-! ## A269694.P2364291193138472794

`∏[2^n-a(n-1)]` with `a(0)=1`
-/

namespace A269694.P2364291193138472794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (2 ^ n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A269694.P2364291193138472794

/-! ## A269694.P151766139408447015

`abs(∏[1-2*a(n-1)])` with `a(0)=1`
-/

namespace A269694.P151766139408447015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A269694.P151766139408447015

/-!
# A269695: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 6", based on the 5-celled von Neumann neighborhood.

The programs for A269695, the canonical program `A269695.P2294604688630354156` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269695 has offset 0).

The definition of A269695 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5807 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269695.P2294604688630354156

`4*a(and(n, n-2))` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269695

/-- `4*a(and(n, n-2))` -/
def P2294604688630354156.Spec : Prop :=
  ∀ n, (P2294604688630354156.a n : ℤ) = A269695 n

theorem P2294604688630354156.correct : P2294604688630354156.Spec := by
  intro n
  simp only [A269695]

end A269695

/-! ## A269695.P8674730665679718898

`A269698(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A269695.P8674730665679718898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A269698 (n - 1) + a (n - 1)

end

end A269695.P8674730665679718898

namespace A269695

/-- `A269698(n-1)+a(n-1)` -/
def P8674730665679718898.Spec : Prop :=
  ∀ n, P8674730665679718898.a n = A269695 n

end A269695

/-! ## A269695.P17785565200779934926

`A000695(A071044(n))`
-/

namespace A269695.P17785565200779934926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (A071044 n).toNat

end

end A269695.P17785565200779934926

namespace A269695

/-- `A000695(A071044(n))` -/
def P17785565200779934926.Spec : Prop :=
  ∀ n, P17785565200779934926.a n = A269695 n

end A269695

/-! ## A269695.P2645275034057927056

`or(A001316(n)², A060632(n)²)`
-/

namespace A269695.P2645275034057927056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001316 n ^ 2) (A060632 n ^ 2)

end

end A269695.P2645275034057927056

namespace A269695

/-- `or(A001316(n)², A060632(n)²)` -/
def P2645275034057927056.Spec : Prop :=
  ∀ n, P2645275034057927056.a n = A269695 n

end A269695

/-! ## A269695.P7504230890076076303

`∑[A269698(n)]+1-A269698(n)`
-/

namespace A269695.P7504230890076076303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A269698 n)

end

end A269695.P7504230890076076303

namespace A269695

/-- `∑[A269698(n)]+1-A269698(n)` -/
def P7504230890076076303.Spec : Prop :=
  ∀ n, P7504230890076076303.a n = A269695 n

end A269695

/-! ## A269695.P8626235731114923032

`or(A102376(floor(n/2)), A102376(n))`
-/

namespace A269695.P8626235731114923032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A102376 ⌊(n : ℚ) / 2⌋.toNat) (A102376 n)

end

end A269695.P8626235731114923032

namespace A269695

/-- `or(A102376(floor(n/2)), A102376(n))` -/
def P8626235731114923032.Spec : Prop :=
  ∀ n, P8626235731114923032.a n = A269695 n

end A269695

/-! ## A269695.P1431666854939664494

`∑{d}[n+1, A019590(#)*A102376((n+1)/#-1)]`
-/

namespace A269695.P1431666854939664494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A019590 d * A102376 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A269695.P1431666854939664494

namespace A269695

/-- `∑{d}[n+1, A019590(#)*A102376((n+1)/#-1)]` -/
def P1431666854939664494.Spec : Prop :=
  ∀ n, P1431666854939664494.a n = A269695 n

end A269695

/-! ## A269695.P11741497912790941558

`A269697(n+1)-(A269698(n)+A269697(n))`
-/

namespace A269695.P11741497912790941558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269697 (n + 1) - (A269698 n + A269697 n)

end

end A269695.P11741497912790941558

namespace A269695

/-- `A269697(n+1)-(A269698(n)+A269697(n))` -/
def P11741497912790941558.Spec : Prop :=
  ∀ n, P11741497912790941558.a n = A269695 n

end A269695

/-! ## A269695.P1576894296254199181

`A270286(2*n)`
-/

namespace A269695.P1576894296254199181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270286 (2 * n)

end

end A269695.P1576894296254199181

namespace A269695

/-- `A270286(2*n)` -/
def P1576894296254199181.Spec : Prop :=
  ∀ n, P1576894296254199181.a n = A269695 n

end A269695

/-! ## A269695.P8884581401322789555

`A270288(2*n+1)-(A270289(2*n)+A270288(2*n))`
-/

namespace A269695.P8884581401322789555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270288 (2 * n + 1) - (A270289 (2 * n) + A270288 (2 * n))

end

end A269695.P8884581401322789555

namespace A269695

/-- `A270288(2*n+1)-(A270289(2*n)+A270288(2*n))` -/
def P8884581401322789555.Spec : Prop :=
  ∀ n, P8884581401322789555.a n = A269695 n

end A269695

/-! ## A269695.P1494628786355886243

`A235201(A160797(n+1))`
-/

namespace A269695.P1494628786355886243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235201 (A160797 (n + 1)).toNat

end

end A269695.P1494628786355886243

namespace A269695

/-- `A235201(A160797(n+1))` -/
def P1494628786355886243.Spec : Prop :=
  ∀ n, P1494628786355886243.a n = A269695 n

end A269695

/-! ## A269695.P3149804335610464414

`A087808(A071044(n)²)`
-/

namespace A269695.P3149804335610464414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087808 (A071044 n ^ 2).toNat

end

end A269695.P3149804335610464414

namespace A269695

/-- `A087808(A071044(n)²)` -/
def P3149804335610464414.Spec : Prop :=
  ∀ n, P3149804335610464414.a n = A269695 n

end A269695

/-! ## A269695.P11941518791611149809

`A140472(A071044(n)²)`
-/

namespace A269695.P11941518791611149809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140472 (A071044 n ^ 2).toNat

end

end A269695.P11941518791611149809

namespace A269695

/-- `A140472(A071044(n)²)` -/
def P11941518791611149809.Spec : Prop :=
  ∀ n, P11941518791611149809.a n = A269695 n

end A269695

/-! ## A269695.P16142414033510889415

`A264977(A071044(n)²)`
-/

namespace A269695.P16142414033510889415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264977 (A071044 n ^ 2).toNat

end

end A269695.P16142414033510889415

namespace A269695

/-- `A264977(A071044(n)²)` -/
def P16142414033510889415.Spec : Prop :=
  ∀ n, P16142414033510889415.a n = A269695 n

end A269695

/-! ## A269695.P1641445495873172062

`A305211(A071044(n)²)`
-/

namespace A269695.P1641445495873172062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305211 (A071044 n ^ 2).toNat

end

end A269695.P1641445495873172062

namespace A269695

/-- `A305211(A071044(n)²)` -/
def P1641445495873172062.Spec : Prop :=
  ∀ n, P1641445495873172062.a n = A269695 n

end A269695

/-! ## A269695.P15695058078463421931

`A072650(A164032(n+1))`
-/

namespace A269695.P15695058078463421931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072650 (A164032 (n + 1)).toNat

end

end A269695.P15695058078463421931

namespace A269695

/-- `A072650(A164032(n+1))` -/
def P15695058078463421931.Spec : Prop :=
  ∀ n, P15695058078463421931.a n = A269695 n

end A269695

/-!
# A269697: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 6", based on the 5-celled von Neumann neighborhood.

The programs for A269697, the canonical program `A269697.P10663960452558888368` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269697 has offset 0).

The definition of A269697 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5492 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269697.P10663960452558888368

`∑[4*a(and(n, n-2))]` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269697

/-- `∑[4*a(and(n, n-2))]` -/
def P10663960452558888368.Spec : Prop :=
  ∀ n, (P10663960452558888368.a n : ℤ) = A269697 n

theorem P10663960452558888368.correct : P10663960452558888368.Spec := by
  intro n
  simp only [A269697]

end A269697

/-! ## A269697.P2555491077483914966

`∑[A269695(n)]`
-/

namespace A269697.P2555491077483914966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269697.P2555491077483914966

namespace A269697

/-- `∑[A269695(n)]` -/
def P2555491077483914966.Spec : Prop :=
  ∀ n, P2555491077483914966.a n = A269697 n

/-- Found by the tactic `unfold_references`. -/
theorem P2555491077483914966.correct : P2555491077483914966.Spec := by
  intro n
  simp only [A269697, Nat.add_sub_cancel, A269697.P2555491077483914966.f1, A269697.P2555491077483914966.a, A269697.P10663960452558888368.f1, A269697.P10663960452558888368.a, A269695, A269695.P2294604688630354156.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269697

/-! ## A269697.P2397868405669354565

`∑[A269698(n-1)+a(n-1)]` with `a(0)=1`
-/

namespace A269697.P2397868405669354565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A269698 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269697.P2397868405669354565

namespace A269697

/-- `∑[A269698(n-1)+a(n-1)]` -/
def P2397868405669354565.Spec : Prop :=
  ∀ n, P2397868405669354565.a n = A269697 n

end A269697

/-! ## A269697.P6505897633987874547

`A269695(n%(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A269697.P6505897633987874547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A269695 (n % (n + 1)) + a (n - 1)

end

end A269697.P6505897633987874547

namespace A269697

/-- `A269695(n%(n+1))+a(n-1)` -/
def P6505897633987874547.Spec : Prop :=
  ∀ n, P6505897633987874547.a n = A269697 n

end A269697

/-! ## A269697.P17660727035005125183

`∑[A000695(A071044(n))]`
-/

namespace A269697.P17660727035005125183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (A071044 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269697.P17660727035005125183

namespace A269697

/-- `∑[A000695(A071044(n))]` -/
def P17660727035005125183.Spec : Prop :=
  ∀ n, P17660727035005125183.a n = A269697 n

end A269697

/-! ## A269697.P2735598376557098469

`A116520(floor((n+1)/2))+A116520(n+1)`
-/

namespace A269697.P2735598376557098469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116520 ⌊(n + 1 : ℚ) / 2⌋.toNat + A116520 (n + 1)

end

end A269697.P2735598376557098469

namespace A269697

/-- `A116520(floor((n+1)/2))+A116520(n+1)` -/
def P2735598376557098469.Spec : Prop :=
  ∀ n, P2735598376557098469.a n = A269697 n

end A269697

/-! ## A269697.P17322333180949150317

`∑[A270286(2*n)]`
-/

namespace A269697.P17322333180949150317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270286 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269697.P17322333180949150317

namespace A269697

/-- `∑[A270286(2*n)]` -/
def P17322333180949150317.Spec : Prop :=
  ∀ n, P17322333180949150317.a n = A269697 n

end A269697

/-! ## A269697.P5769181864163424043

`A270286(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A269697.P5769181864163424043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A270286 (n + n) + a (n - 1)

end

end A269697.P5769181864163424043

namespace A269697

/-- `A270286(n+n)+a(n-1)` -/
def P5769181864163424043.Spec : Prop :=
  ∀ n, P5769181864163424043.a n = A269697 n

end A269697

/-! ## A269697.P4398237160351525345

`∑[A235201(A160797(n+1))]`
-/

namespace A269697.P4398237160351525345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235201 (A160797 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269697.P4398237160351525345

namespace A269697

/-- `∑[A235201(A160797(n+1))]` -/
def P4398237160351525345.Spec : Prop :=
  ∀ n, P4398237160351525345.a n = A269697 n

end A269697

/-! ## A269697.P2134477795999325663

`∑[A087808(A164032(n+1))]`
-/

namespace A269697.P2134477795999325663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087808 (A164032 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269697.P2134477795999325663

namespace A269697

/-- `∑[A087808(A164032(n+1))]` -/
def P2134477795999325663.Spec : Prop :=
  ∀ n, P2134477795999325663.a n = A269697 n

end A269697

/-!
# A269698: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 6", based on the 5-celled von Neumann neighborhood.

The programs for A269698, the canonical program `A269698.P408751848395190849` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269698 has offset 0).

The definition of A269698 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5906 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269698.P408751848395190849

`Δ[4*a(and(n-2, n))]` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269698

/-- `Δ[4*a(and(n-2, n))]` -/
def P408751848395190849.Spec : Prop :=
  ∀ n, P408751848395190849.a n = A269698 n

theorem P408751848395190849.correct : P408751848395190849.Spec := by
  intro n
  simp only [A269698]

end A269698

/-! ## A269698.P3644846584230089297

`Δ[A000695(A071044(n))]`
-/

namespace A269698.P3644846584230089297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (A071044 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269698.P3644846584230089297

namespace A269698

/-- `Δ[A000695(A071044(n))]` -/
def P3644846584230089297.Spec : Prop :=
  ∀ n, P3644846584230089297.a n = A269698 n

end A269698

/-! ## A269698.P3656105706639780969

`Δ[A269695(n)]`
-/

namespace A269698.P3656105706639780969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269698.P3656105706639780969

namespace A269698

/-- `Δ[A269695(n)]` -/
def P3656105706639780969.Spec : Prop :=
  ∀ n, P3656105706639780969.a n = A269698 n

end A269698

/-! ## A269698.P7339832069705284392

`A269695(n+1)-A269695(n)`
-/

namespace A269698.P7339832069705284392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269695 (n + 1) - A269695 n

end

end A269698.P7339832069705284392

namespace A269698

/-- `A269695(n+1)-A269695(n)` -/
def P7339832069705284392.Spec : Prop :=
  ∀ n, P7339832069705284392.a n = A269698 n

end A269698

/-! ## A269698.P3061304943073945320

`Δ[A270286(2*n)]`
-/

namespace A269698.P3061304943073945320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270286 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269698.P3061304943073945320

namespace A269698

/-- `Δ[A270286(2*n)]` -/
def P3061304943073945320.Spec : Prop :=
  ∀ n, P3061304943073945320.a n = A269698 n

end A269698

/-! ## A269698.P6308709561558229566

`A270286(2*(n+1))-A270286(2*n)`
-/

namespace A269698.P6308709561558229566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270286 (2 * (n + 1)) - A270286 (2 * n)

end

end A269698.P6308709561558229566

namespace A269698

/-- `A270286(2*(n+1))-A270286(2*n)` -/
def P6308709561558229566.Spec : Prop :=
  ∀ n, P6308709561558229566.a n = A269698 n

end A269698

/-! ## A269698.P10317243399889664213

`A270289(2*n+1)+A270289(2*n)`
-/

namespace A269698.P10317243399889664213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270289 (2 * n + 1) + A270289 (2 * n)

end

end A269698.P10317243399889664213

namespace A269698

/-- `A270289(2*n+1)+A270289(2*n)` -/
def P10317243399889664213.Spec : Prop :=
  ∀ n, P10317243399889664213.a n = A269698 n

end A269698

/-! ## A269698.P1065782550871724314

`Δ[A087808(A071044(n)²)]`
-/

namespace A269698.P1065782550871724314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087808 (A071044 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269698.P1065782550871724314

namespace A269698

/-- `Δ[A087808(A071044(n)²)]` -/
def P1065782550871724314.Spec : Prop :=
  ∀ n, P1065782550871724314.a n = A269698 n

end A269698

/-! ## A269698.P18364605108584159820

`Δ[A140472(A071044(n)²)]`
-/

namespace A269698.P18364605108584159820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140472 (A071044 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269698.P18364605108584159820

namespace A269698

/-- `Δ[A140472(A071044(n)²)]` -/
def P18364605108584159820.Spec : Prop :=
  ∀ n, P18364605108584159820.a n = A269698 n

end A269698

/-! ## A269698.P2802149465052316346

`Δ[A264977(A071044(n)²)]`
-/

namespace A269698.P2802149465052316346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264977 (A071044 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269698.P2802149465052316346

namespace A269698

/-- `Δ[A264977(A071044(n)²)]` -/
def P2802149465052316346.Spec : Prop :=
  ∀ n, P2802149465052316346.a n = A269698 n

end A269698

/-! ## A269698.P15216806547702535441

`Δ[A305211(A071044(n)²)]`
-/

namespace A269698.P15216806547702535441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305211 (A071044 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A269698.P15216806547702535441

namespace A269698

/-- `Δ[A305211(A071044(n)²)]` -/
def P15216806547702535441.Spec : Prop :=
  ∀ n, P15216806547702535441.a n = A269698 n

end A269698

