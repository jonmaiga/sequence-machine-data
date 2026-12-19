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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A054100: T(n,n), array T as in A054098.

The programs for A054100, there is no canonical definition to state claims against.
-/

/-! ## A054100.P2352430443627261437

`A054098(∑[1+n])`
-/

namespace A054100.P2352430443627261437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054100.P2352430443627261437

/-! ## A054100.P6606452681583644159

`A062157(n)+A054101(A028310(n))`
-/

namespace A054100.P6606452681583644159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n + A054101 (A028310 n).toNat

end

end A054100.P6606452681583644159

/-!
# A054101: T(n,n-1), array T as in A054098.

The programs for A054101, there is no canonical definition to state claims against.
-/

/-! ## A054101.P6739191377837294607

`A054098(∑[2+n])`
-/

namespace A054101.P6739191377837294607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054101.P6739191377837294607

/-! ## A054101.P1282112786425476609

`A054099(n)-a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A054101.P1282112786425476609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A054099 n - a (n - 1)

end

end A054101.P1282112786425476609

/-! ## A054101.P8583958606232120012

`A054100(1+n)-(-1)^n`
-/

namespace A054101.P8583958606232120012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054100 (1 + n) - (-1) ^ n

end

end A054101.P8583958606232120012

/-! ## A054101.P17265523517143313923

`A033999(n+1)+A054100(n+1)`
-/

namespace A054101.P17265523517143313923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (n + 1) + A054100 (n + 1)

end

end A054101.P17265523517143313923

/-! ## A054101.P6171598756854442786

`A054098(A084265(n+1))+and(1, n)`
-/

namespace A054101.P6171598756854442786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (A084265 (n + 1)).toNat + (Nat.land 1 n : ℤ)

end

end A054101.P6171598756854442786

/-!
# A054102: T(n,n-2), array T as in A054098.

The programs for A054102, there is no canonical definition to state claims against.
-/

/-! ## A054102.P4021182155530597111

`A054098(1+∑[n+3])`
-/

namespace A054102.P4021182155530597111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054102.P4021182155530597111

/-! ## A054102.P15608382360095825472

`record[A054098(n+1)/A054098(n+4)]`
-/

namespace A054102.P15608382360095825472
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054098 (n + 1) : ℚ) / (A054098 (n + 4) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054102.P15608382360095825472

/-!
# A054103: T(n,n-3), array T as in A054098.

The programs for A054103, there is no canonical definition to state claims against.
-/

/-! ## A054103.P4036610665402378046

`A054098(∑[4+n]+3)`
-/

namespace A054103.P4036610665402378046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A054103.P4036610665402378046

/-!
# A054104: T(n,2), array T as in A054098.

The programs for A054104, there is no canonical definition to state claims against.
-/

/-! ## A054104.P1461067925921003193

`Δ[(n-1)*a(n-1)+n]` with `a(0)=0, a(1)=2, a(2)=5`
-/

namespace A054104.P1461067925921003193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5] fun n f1 =>
  ((n : ℤ) - 1) * f1 (n - 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054104.P1461067925921003193

/-! ## A054104.P2330391840028433948

`Δ[A054099(n)]`
-/

namespace A054104.P2330391840028433948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054104.P2330391840028433948

/-! ## A054104.P11217548107797267654

`record[A054098(∑[n]+3)]`
-/

namespace A054104.P11217548107797267654
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (∑ j ∈ Finset.range (n + 1), f2 j + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054104.P11217548107797267654

/-! ## A054104.P5394325818262494287

`Δ[record[A054098(n+4)]]`
-/

namespace A054104.P5394325818262494287
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054104.P5394325818262494287

/-! ## A054104.P10537073617231183914

`A054098(4+∑[n+2])`
-/

namespace A054104.P10537073617231183914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (4 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054104.P10537073617231183914

/-! ## A054104.P11105411048722307004

`A054099(n+1)-A054099(n)`
-/

namespace A054104.P11105411048722307004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054099 (n + 1) - A054099 n

end

end A054104.P11105411048722307004

/-! ## A054104.P7702030284118421225

`A054099(n+2)%A054105(n+3)`
-/

namespace A054104.P7702030284118421225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054099 (n + 2)) (A054105 (n + 3))

end

end A054104.P7702030284118421225

/-!
# A054105: T(n,3), array T as in A054098.

The programs for A054105, there is no canonical definition to state claims against.
-/

/-! ## A054105.P315672388359212653

`A054098(A055999(n)+10)`
-/

namespace A054105.P315672388359212653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054098 (A055999 n + 10).toNat

end

end A054105.P315672388359212653

/-! ## A054105.P15509510508565350713

`A054104(n+3)+A054099(n)`
-/

namespace A054105.P15509510508565350713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054104 (n + 3) + A054099 n

end

end A054105.P15509510508565350713

/-! ## A054105.P13749819115818524186

`A054099(n)+Δ[A054099(n+1)]`
-/

namespace A054105.P13749819115818524186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054099 n + (f1 (n + 1) - f1 n)

end

end A054105.P13749819115818524186

/-!
# A054106: Alternating sums of vertically aligned numbers in Pascal's triangle: T(n,k) = C(n,k) - C(n-2,k-1) + C(n-4,k-2) - ... +- C(n-2[n/2],m).

The programs for A054106, the canonical program `A054106.P15387755963128726121` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054106 has offset 0).

The definition of A054106 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054106.P15387755963128726121

`C(row(n), col(n))-T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054106

/-- `C(row(n), col(n))-T(n-2,k-1)` -/
def P15387755963128726121.Spec : Prop :=
  ∀ n, P15387755963128726121.a n = A054106 n

theorem P15387755963128726121.correct : P15387755963128726121.Spec := by
  intro n
  simp only [A054106]

end A054106

/-! ## A054106.P14951335744682173606

`T(n-1,k)+T(n-1,k-1)-T(n-2,k-1)+T(row(n)-3, col(n)-1)+T(row(n)-3, col(n)-2)` with `a(0)=1`
-/

namespace A054106.P14951335744682173606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 3) ((SequenceMachineLib.triCol n : ℤ) - 1) + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 3) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A054106.P14951335744682173606

namespace A054106

/-- `T(n-1,k)+T(n-1,k-1)-T(n-2,k-1)+T(row(n)-3, col(n)-1)+T(row(n)-3, col(n)-2)` -/
def P14951335744682173606.Spec : Prop :=
  ∀ n, P14951335744682173606.a n = A054106 n

end A054106

/-! ## A054106.P16586655506006815617

`A007318(n)-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P16586655506006815617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 n - SequenceMachineLib.triUp2Left a n

end

end A054106.P16586655506006815617

namespace A054106

/-- `A007318(n)-T(n-2,k-1)` -/
def P16586655506006815617.Spec : Prop :=
  ∀ n, P16586655506006815617.a n = A054106 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16586655506006815617.correct : P16586655506006815617.Spec := by
  sequence_tactic Tactics.offset_window_closers [A054106] [A054106.P16586655506006815617.a, A054106.P15387755963128726121.a] []

end A054106

/-! ## A054106.P4003286998841972321

`abs(A108086(n))-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P4003286998841972321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A108086 n| - SequenceMachineLib.triUp2Left a n

end

end A054106.P4003286998841972321

namespace A054106

/-- `abs(A108086(n))-T(n-2,k-1)` -/
def P4003286998841972321.Spec : Prop :=
  ∀ n, P4003286998841972321.a n = A054106 n

end A054106

/-! ## A054106.P17019435040303567221

`abs(A117440(n))-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P17019435040303567221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A117440 n| - SequenceMachineLib.triUp2Left a n

end

end A054106.P17019435040303567221

namespace A054106

/-- `abs(A117440(n))-T(n-2,k-1)` -/
def P17019435040303567221.Spec : Prop :=
  ∀ n, P17019435040303567221.a n = A054106 n

end A054106

/-! ## A054106.P16581482625257490064

`abs(A130595(n))-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P16581482625257490064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A130595 n| - SequenceMachineLib.triUp2Left a n

end

end A054106.P16581482625257490064

namespace A054106

/-- `abs(A130595(n))-T(n-2,k-1)` -/
def P16581482625257490064.Spec : Prop :=
  ∀ n, P16581482625257490064.a n = A054106 n

end A054106

/-! ## A054106.P9433825894139027393

`sqrt(A008459(n))-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P9433825894139027393
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  Real.sqrt (A008459 n : ℝ) - SequenceMachineLib.triUp2Left a n

end

end A054106.P9433825894139027393

namespace A054106

/-- `sqrt(A008459(n))-T(n-2,k-1)` -/
def P9433825894139027393.Spec : Prop :=
  ∀ n, P9433825894139027393.a n = (A054106 n : ℝ)

end A054106

/-! ## A054106.P4146316582087883807

`Δ[A102363(n)]-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P4146316582087883807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n - SequenceMachineLib.triUp2Left a n

end

end A054106.P4146316582087883807

namespace A054106

/-- `Δ[A102363(n)]-T(n-2,k-1)` -/
def P4146316582087883807.Spec : Prop :=
  ∀ n, P4146316582087883807.a n = A054106 n

end A054106

/-! ## A054106.P6287962195462300214

`A014473(n)+1-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P6287962195462300214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A014473 n + 1 - SequenceMachineLib.triUp2Left a n

end

end A054106.P6287962195462300214

namespace A054106

/-- `A014473(n)+1-T(n-2,k-1)` -/
def P6287962195462300214.Spec : Prop :=
  ∀ n, P6287962195462300214.a n = A054106 n

end A054106

/-! ## A054106.P5268504873508181219

`abs(A154926(n+1))-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P5268504873508181219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A154926 (n + 1)| - SequenceMachineLib.triUp2Left a n

end

end A054106.P5268504873508181219

namespace A054106

/-- `abs(A154926(n+1))-T(n-2,k-1)` -/
def P5268504873508181219.Spec : Prop :=
  ∀ n, P5268504873508181219.a n = A054106 n

end A054106

/-! ## A054106.P7871923965194040013

`abs(2-A173740(n))-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P7871923965194040013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |2 - A173740 n| - SequenceMachineLib.triUp2Left a n

end

end A054106.P7871923965194040013

namespace A054106

/-- `abs(2-A173740(n))-T(n-2,k-1)` -/
def P7871923965194040013.Spec : Prop :=
  ∀ n, P7871923965194040013.a n = A054106 n

end A054106

/-! ## A054106.P360124608123772835

`ceil(A124927(n)/2)-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P360124608123772835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A124927 n : ℚ) / 2⌉ - SequenceMachineLib.triUp2Left a n

end

end A054106.P360124608123772835

namespace A054106

/-- `ceil(A124927(n)/2)-T(n-2,k-1)` -/
def P360124608123772835.Spec : Prop :=
  ∀ n, P360124608123772835.a n = A054106 n

end A054106

/-! ## A054106.P1367492540401082125

`ceil(A129994(n)/2)-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P1367492540401082125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A129994 n : ℚ) / 2⌉ - SequenceMachineLib.triUp2Left a n

end

end A054106.P1367492540401082125

namespace A054106

/-- `ceil(A129994(n)/2)-T(n-2,k-1)` -/
def P1367492540401082125.Spec : Prop :=
  ∀ n, P1367492540401082125.a n = A054106 n

end A054106

/-! ## A054106.P5389179252292500065

`row(n)!/(col(n)!*(row(n)-col(n))!)-T(n-2,k-1)` with `a(0)=1`
-/

namespace A054106.P5389179252292500065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.factorial (SequenceMachineLib.triRow n) : ℚ) / (Nat.factorial (SequenceMachineLib.triCol n) * Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ) - SequenceMachineLib.triUp2Left a n

end

end A054106.P5389179252292500065

namespace A054106

/-- `row(n)!/(col(n)!*(row(n)-col(n))!)-T(n-2,k-1)` -/
def P5389179252292500065.Spec : Prop :=
  ∀ n, P5389179252292500065.a n = (A054106 n : ℚ)

end A054106

/-!
# A054107: T(n,n-3), array T as in A054106.

The programs for A054107, the canonical program `A054107.P14115023329378431463` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054107 has offset 3).

The definition of A054107 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054107.P14115023329378431463

`ogf((1-x+2x^2-3x^3+4x^4-3x^5+x^6)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054107

/-- `ogf((1-x+2x^2-3x^3+4x^4-3x^5+x^6)/(1-4x+6x^2-4x^3+x^4))` -/
def P14115023329378431463.Spec : Prop :=
  ∀ n, P14115023329378431463.a n = A054107 (n + 3)

theorem P14115023329378431463.correct : P14115023329378431463.Spec := by
  intro n
  simp only [A054107, Nat.add_sub_cancel]

end A054107

/-! ## A054107.P8727902113154063730

`∑[∑[n]+a((3%n)%2)]` with `a(0)=1`
-/

namespace A054107.P8727902113154063730
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j + f1 (3 % n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054107.P8727902113154063730

namespace A054107

/-- `∑[∑[n]+a((3%n)%2)]` -/
def P8727902113154063730.Spec : Prop :=
  ∀ n, (P8727902113154063730.a n : ℤ) = A054107 (n + 3)

end A054107

/-! ## A054107.P16348730154962681565

`∑[floor(∑[n]+n²/a(n-1))]` with `a(0)=1`
-/

namespace A054107.P16348730154962681565
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) + (n ^ 2 : ℚ) / (f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054107.P16348730154962681565

namespace A054107

/-- `∑[floor(∑[n]+n²/a(n-1))]` -/
def P16348730154962681565.Spec : Prop :=
  ∀ n, P16348730154962681565.a n = A054107 (n + 3)

end A054107

/-! ## A054107.P13603213692677643891

`∑[floor(∑[n]+n*n/a(n-1))]` with `a(0)=1`
-/

namespace A054107.P13603213692677643891
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) + (n : ℚ) * ((n : ℚ) / (f1 (n - 1) : ℚ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054107.P13603213692677643891

namespace A054107

/-- `∑[floor(∑[n]+n*n/a(n-1))]` -/
def P13603213692677643891.Spec : Prop :=
  ∀ n, P13603213692677643891.a n = A054107 (n + 3)

end A054107

/-! ## A054107.P3860820650189417654

`∑[A000124(n)]+floor(n²/(n+2))`
-/

namespace A054107.P3860820650189417654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ⌊(n ^ 2 : ℚ) / (n + 2 : ℚ)⌋

end

end A054107.P3860820650189417654

namespace A054107

/-- `∑[A000124(n)]+floor(n²/(n+2))` -/
def P3860820650189417654.Spec : Prop :=
  ∀ n, P3860820650189417654.a n = A054107 (n + 3)

end A054107

/-! ## A054107.P3997195269372479905

`A058992(n+1)+A000292(n)+1`
-/

namespace A054107.P3997195269372479905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058992 (n + 1) + (A000292 n + 1)

end

end A054107.P3997195269372479905

namespace A054107

/-- `A058992(n+1)+A000292(n)+1` -/
def P3997195269372479905.Spec : Prop :=
  ∀ n, P3997195269372479905.a n = A054107 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3997195269372479905.correct : P3997195269372479905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054107] [A054107.P3997195269372479905.a, A054107.P14115023329378431463.a] [A000292, A000292.P18322089543142633594.a, A058992, A058992.P12524568556869409243.a]

end A054107

/-! ## A054107.P16716565812261442742

`∑[A040001(A187211(n))+∑[n]]`
-/

namespace A054107.P16716565812261442742
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A187211 n).toNat + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054107.P16716565812261442742

namespace A054107

/-- `∑[A040001(A187211(n))+∑[n]]` -/
def P16716565812261442742.Spec : Prop :=
  ∀ n, P16716565812261442742.a n = A054107 (n + 3)

end A054107

/-! ## A054107.P6711837183233119069

`A054106(A167614(n+2))`
-/

namespace A054107.P6711837183233119069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054106 (A167614 (n + 2)).toNat

end

end A054107.P6711837183233119069

namespace A054107

/-- `A054106(A167614(n+2))` -/
def P6711837183233119069.Spec : Prop :=
  ∀ n, P6711837183233119069.a n = A054107 (n + 3)

end A054107

/-! ## A054107.P6581818657942349834

`A054106(∑[n+3]+n+3)`
-/

namespace A054107.P6581818657942349834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054106 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A054107.P6581818657942349834

namespace A054107

/-- `A054106(∑[n+3]+n+3)` -/
def P6581818657942349834.Spec : Prop :=
  ∀ n, P6581818657942349834.a n = A054107 (n + 3)

end A054107

/-! ## A054107.P16071973988885458687

`∑[A000124(n)+A006530(A005250(n+2))%2]`
-/

namespace A054107.P16071973988885458687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n + Int.tmod (A006530 (A005250 (n + 2)).toNat) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054107.P16071973988885458687

namespace A054107

/-- `∑[A000124(n)+A006530(A005250(n+2))%2]` -/
def P16071973988885458687.Spec : Prop :=
  ∀ n, P16071973988885458687.a n = A054107 (n + 3)

end A054107

/-!
# A054108: a(n) = (-1)^(n+1)*Sum_{k=0..n+1}(-1)^k*binomial(2*k,k).

The programs for A054108, the canonical program `A054108.P12292871805328763714` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054108 has offset 0).

The definition of A054108 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054108.P11483524714342892159

`∏[4-2/(n+1)]/2+∏[4-2/(n+1)]/2-a(n-1)` with `a(0)=1`
-/

namespace A054108.P11483524714342892159
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (∏ j ∈ Finset.range (n + 1), f1 j) / 2 + ((∏ j ∈ Finset.range (n + 1), f2 j) / 2 - a (n - 1))

end

end A054108.P11483524714342892159

namespace A054108

/-- `∏[4-2/(n+1)]/2+∏[4-2/(n+1)]/2-a(n-1)` -/
def P11483524714342892159.Spec : Prop :=
  ∀ n, P11483524714342892159.a n = (A054108 n : ℚ)

end A054108

/-! ## A054108.P11238729212728013508

`Δ[A106188(n)]`
-/

namespace A054108.P11238729212728013508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106188 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054108.P11238729212728013508

namespace A054108

/-- `Δ[A106188(n)]` -/
def P11238729212728013508.Spec : Prop :=
  ∀ n, P11238729212728013508.a n = A054108 n

end A054108

/-! ## A054108.P12292871805328763714

`A000984(n+1)-a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054108

/-- `A000984(n+1)-a(n-1)` -/
def P12292871805328763714.Spec : Prop :=
  ∀ n, P12292871805328763714.a n = A054108 n

theorem P12292871805328763714.correct : P12292871805328763714.Spec := by
  intro n
  simp only [A054108]

end A054108

/-! ## A054108.P10012206526780039272

`2*A001700(n)-a(n-1)` with `a(0)=1`
-/

namespace A054108.P10012206526780039272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A001700 n - a (n - 1)

end

end A054108.P10012206526780039272

namespace A054108

/-- `2*A001700(n)-a(n-1)` -/
def P10012206526780039272.Spec : Prop :=
  ∀ n, P10012206526780039272.a n = A054108 n

end A054108

/-! ## A054108.P2328175551648430666

`A030662(n+1)+1-a(n-1)` with `a(0)=1`
-/

namespace A054108.P2328175551648430666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A030662 (n + 1) + 1 - a (n - 1)

end

end A054108.P2328175551648430666

namespace A054108

/-- `A030662(n+1)+1-a(n-1)` -/
def P2328175551648430666.Spec : Prop :=
  ∀ n, P2328175551648430666.a n = A054108 n

/-- Found by the tactic `unfold_references`. -/
theorem P2328175551648430666.correct : P2328175551648430666.Spec := by
  intro n
  simp only [A054108, Nat.add_sub_cancel, A054108.P2328175551648430666.a, A054108.P12292871805328763714.a, A000984, A000984.P7946844122574426130.a, A030662, A030662.P11997165729521447290.a, A115112, A115112.P11405233874723568779.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054108

/-! ## A054108.P4507287351964138575

`A001405(2*(n+1))-a(n-1)` with `a(0)=1`
-/

namespace A054108.P4507287351964138575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001405 (2 * (n + 1)) - a (n - 1)

end

end A054108.P4507287351964138575

namespace A054108

/-- `A001405(2*(n+1))-a(n-1)` -/
def P4507287351964138575.Spec : Prop :=
  ∀ n, P4507287351964138575.a n = A054108 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4507287351964138575.correct : P4507287351964138575.Spec := by
  sequence_tactic Tactics.window7_closers_references [A054108] [A054108.P4507287351964138575.a, A054108.P12292871805328763714.a] [A000984, A000984.P7946844122574426130.a, A001405, A001405.P5205018418992951678.a]

end A054108

/-! ## A054108.P15322749682973491144

`(n+2)*A000108(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A054108.P15322749682973491144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 2 : ℤ) * A000108 (n + 1) - a (n - 1)

end

end A054108.P15322749682973491144

namespace A054108

/-- `(n+2)*A000108(n+1)-a(n-1)` -/
def P15322749682973491144.Spec : Prop :=
  ∀ n, P15322749682973491144.a n = A054108 n

end A054108

/-! ## A054108.P3602138347702333941

`A106188(n+1)-A106188(n)`
-/

namespace A054108.P3602138347702333941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106188 (n + 1) - A106188 n

end

end A054108.P3602138347702333941

namespace A054108

/-- `A106188(n+1)-A106188(n)` -/
def P3602138347702333941.Spec : Prop :=
  ∀ n, P3602138347702333941.a n = A054108 n

end A054108

/-! ## A054108.P5144156335632113371

`A054109(n+1)-A331473(n)`
-/

namespace A054108.P5144156335632113371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054109 (n + 1) - A331473 n

end

end A054108.P5144156335632113371

namespace A054108

/-- `A054109(n+1)-A331473(n)` -/
def P5144156335632113371.Spec : Prop :=
  ∀ n, P5144156335632113371.a n = A054108 n

end A054108

/-! ## A054108.P12368648216698079133

`Δ[A000035(n)+2*A106269(n)]`
-/

namespace A054108.P12368648216698079133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + 2 * A106269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054108.P12368648216698079133

namespace A054108

/-- `Δ[A000035(n)+2*A106269(n)]` -/
def P12368648216698079133.Spec : Prop :=
  ∀ n, P12368648216698079133.a n = A054108 n

end A054108

/-! ## A054108.P17848063792413900386

`Δ[2*A106269(n)-A059841(n)]`
-/

namespace A054108.P17848063792413900386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A106269 n - A059841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054108.P17848063792413900386

namespace A054108

/-- `Δ[2*A106269(n)-A059841(n)]` -/
def P17848063792413900386.Spec : Prop :=
  ∀ n, P17848063792413900386.a n = A054108 n

end A054108

/-! ## A054108.P5986482603412936117

`abs(A104551(2*(n+1))+Δ[A104551(2*(n+1))])`
-/

namespace A054108.P5986482603412936117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104551 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104551 (2 * (n + 1)) + (f1 (n + 1) - f1 n)|

end

end A054108.P5986482603412936117

namespace A054108

/-- `abs(A104551(2*(n+1))+Δ[A104551(2*(n+1))])` -/
def P5986482603412936117.Spec : Prop :=
  ∀ n, P5986482603412936117.a n = A054108 n

end A054108

/-! ## A054108.P8032366078028741790

`2*C(2*n+1, n)-a(n-1)` with `a(0)=1`
-/

namespace A054108.P8032366078028741790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * Nat.choose (2 * n + 1) n : ℤ) - a (n - 1)

end

end A054108.P8032366078028741790

namespace A054108

/-- `2*C(2*n+1, n)-a(n-1)` -/
def P8032366078028741790.Spec : Prop :=
  ∀ n, P8032366078028741790.a n = A054108 n

end A054108

/-! ## A054108.P425234415781372528

`Δ[a(n-2)+C(2*n, n)]` with `a(0)=0, a(1)=1`
-/

namespace A054108.P425234415781372528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) + Nat.choose (2 * n) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A054108.P425234415781372528

namespace A054108

/-- `Δ[a(n-2)+C(2*n, n)]` -/
def P425234415781372528.Spec : Prop :=
  ∀ n, P425234415781372528.a n = A054108 n

end A054108

/-! ## A054108.P2646663426095843098

`C(2*(n+1), n+1)-a(n-1)` with `a(0)=1`
-/

namespace A054108.P2646663426095843098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose (2 * (n + 1)) (n + 1) : ℤ) - a (n - 1)

end

end A054108.P2646663426095843098

namespace A054108

/-- `C(2*(n+1), n+1)-a(n-1)` -/
def P2646663426095843098.Spec : Prop :=
  ∀ n, P2646663426095843098.a n = A054108 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2646663426095843098.correct : P2646663426095843098.Spec := by
  sequence_tactic Tactics.offset_window_closers [A054108] [A054108.P2646663426095843098.a, A054108.P12292871805328763714.a] []

end A054108

/-! ## A054108.P14453394667172269961

`floor(C(n+2+n, n+1)-a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A054108.P14453394667172269961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose (n + 2 + n) (n + 1) : ℤ) - a (n - 1)

end

end A054108.P14453394667172269961

namespace A054108

/-- `floor(C(n+2+n, n+1)-a(n-1))` -/
def P14453394667172269961.Spec : Prop :=
  ∀ n, P14453394667172269961.a n = A054108 n

/-- Found by the tactic `unfold_references`. -/
theorem P14453394667172269961.correct : P14453394667172269961.Spec := by
  intro n
  simp only [A054108, Nat.add_sub_cancel, A054108.P14453394667172269961.a, A054108.P12292871805328763714.a, A000984, A000984.P7946844122574426130.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054108

/-! ## A054108.P4351602158439862380

`∑{#}[n+1, (-1)^(n+1+#)*C(2*#, #)]`
-/

namespace A054108.P4351602158439862380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ (n + 1 + k) * (Nat.choose (2 * k) k : ℤ)

end

end A054108.P4351602158439862380

namespace A054108

/-- `∑{#}[n+1, (-1)^(n+1+#)*C(2*#, #)]` -/
def P4351602158439862380.Spec : Prop :=
  ∀ n, P4351602158439862380.a n = A054108 n

end A054108

/-! ## A054108.P13930763925137860330

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A085362(#)]`
-/

namespace A054108.P13930763925137860330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A085362 k : ℚ)

end

end A054108.P13930763925137860330

namespace A054108

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A085362(#)]` -/
def P13930763925137860330.Spec : Prop :=
  ∀ n, P13930763925137860330.a n = (A054108 n : ℚ)

end A054108

/-!
# A054109: a(n) = T(2*n+1, n), array T as in A054106.

The programs for A054109, the canonical program `A054109.P16989974968516577376` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054109 has offset 0).

The definition of A054109 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054109.P2249804454802342403

`∏[4-2/(n+1)]/2-a(n-1)` with `a(0)=1`
-/

namespace A054109.P2249804454802342403
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (∏ j ∈ Finset.range (n + 1), f1 j) / 2 - a (n - 1)

end

end A054109.P2249804454802342403

namespace A054109

/-- `∏[4-2/(n+1)]/2-a(n-1)` -/
def P2249804454802342403.Spec : Prop :=
  ∀ n, P2249804454802342403.a n = (A054109 n : ℚ)

end A054109

/-! ## A054109.P2106081599996822150

`abs(∑[A110556(1+n)])`
-/

namespace A054109.P2106081599996822150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110556 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A054109.P2106081599996822150

namespace A054109

/-- `abs(∑[A110556(1+n)])` -/
def P2106081599996822150.Spec : Prop :=
  ∀ n, P2106081599996822150.a n = A054109 n

end A054109

/-! ## A054109.P16989974968516577376

`A010763(n)-a(n-1)+1` with `a(0)=1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054109

/-- `A010763(n)-a(n-1)+1` -/
def P16989974968516577376.Spec : Prop :=
  ∀ n, P16989974968516577376.a n = A054109 n

theorem P16989974968516577376.correct : P16989974968516577376.Spec := by
  intro n
  simp only [A054109]

end A054109

/-! ## A054109.P2265478541170093562

`Δ[A106269(n)+A000035(n)]`
-/

namespace A054109.P2265478541170093562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106269 n + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054109.P2265478541170093562

namespace A054109

/-- `Δ[A106269(n)+A000035(n)]` -/
def P2265478541170093562.Spec : Prop :=
  ∀ n, P2265478541170093562.a n = A054109 n

end A054109

/-! ## A054109.P17727667543204109211

`Δ[A106269(n)-A059841(n)]`
-/

namespace A054109.P17727667543204109211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106269 n - A059841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054109.P17727667543204109211

namespace A054109

/-- `Δ[A106269(n)-A059841(n)]` -/
def P17727667543204109211.Spec : Prop :=
  ∀ n, P17727667543204109211.a n = A054109 n

end A054109

/-! ## A054109.P9593876164763101569

`abs(∑[A000108(n)*A157142(n)])`
-/

namespace A054109.P9593876164763101569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A157142 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A054109.P9593876164763101569

namespace A054109

/-- `abs(∑[A000108(n)*A157142(n)])` -/
def P9593876164763101569.Spec : Prop :=
  ∀ n, P9593876164763101569.a n = A054109 n

end A054109

/-! ## A054109.P7358262866494473181

`abs(∑[A004273(n+1)*A105523(2*n+1)])`
-/

namespace A054109.P7358262866494473181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (n + 1) * A105523 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A054109.P7358262866494473181

namespace A054109

/-- `abs(∑[A004273(n+1)*A105523(2*n+1)])` -/
def P7358262866494473181.Spec : Prop :=
  ∀ n, P7358262866494473181.a n = A054109 n

end A054109

/-! ## A054109.P14021705152221868575

`abs(∑[A113187(∑[n])])`
-/

namespace A054109.P14021705152221868575
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113187 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A054109.P14021705152221868575

namespace A054109

/-- `abs(∑[A113187(∑[n])])` -/
def P14021705152221868575.Spec : Prop :=
  ∀ n, P14021705152221868575.a n = A054109 n

end A054109

/-! ## A054109.P8591097204617644675

`C(Δ[n²], n)-a(n-1)` with `a(0)=1`
-/

namespace A054109.P8591097204617644675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat n : ℤ) - a (n - 1)

end

end A054109.P8591097204617644675

namespace A054109

/-- `C(Δ[n²], n)-a(n-1)` -/
def P8591097204617644675.Spec : Prop :=
  ∀ n, P8591097204617644675.a n = A054109 n

end A054109

/-! ## A054109.P10131514694997655267

`floor(C(2*n+1, n)-a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A054109.P10131514694997655267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose (2 * n + 1) n : ℤ) - a (n - 1)

end

end A054109.P10131514694997655267

namespace A054109

/-- `floor(C(2*n+1, n)-a(n-1))` -/
def P10131514694997655267.Spec : Prop :=
  ∀ n, P10131514694997655267.a n = A054109 n

end A054109

/-!
# A054110: Triangular array T(n,k): in Pascal's triangle, draw vertical lines through binomial(n-1,k-1) (if present) and binomial(n-1,k) (if present); then T(n,k) is the sum of binomial(i,j) that lie on or between the lines and not below binomial(n,k).

The programs for A054110, there is no canonical definition to state claims against.
-/

/-! ## A054110.P8915411453832237838

`A004275(A132046(n))-A003434(A008300(n))`
-/

namespace A054110.P8915411453832237838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A132046 n).toNat - A003434 (A008300 n).toNat

end

end A054110.P8915411453832237838

/-! ## A054110.P190929811763984653

`A292658(A028262(n)%A179388(n+1))`
-/

namespace A054110.P190929811763984653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292658 (Int.tmod (A028262 n) (A179388 (n + 1))).toNat

end

end A054110.P190929811763984653

/-! ## A054110.P7302757479785104981

`A336112(A157170(n))`
-/

namespace A054110.P7302757479785104981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336112 (A157170 n).toNat

end

end A054110.P7302757479785104981

/-! ## A054110.P7539176451878467478

`A327705(A143210(n+1))`
-/

namespace A054110.P7539176451878467478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327705 (A143210 (n + 1)).toNat

end

end A054110.P7539176451878467478

/-! ## A054110.P7351790012938754573

`A056792(A217233(A007318(n)))`
-/

namespace A054110.P7351790012938754573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056792 (A217233 (A007318 n).toNat).toNat

end

end A054110.P7351790012938754573

/-!
# A054111: Row sums of array T as in A054110.

The programs for A054111, the canonical program `A054111.P10127168970287477462` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054111 has offset 0).

The definition of A054111 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054111.P10127168970287477462

`ogf((1+2x^2+4x^3)/(1-2x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054111

/-- `ogf((1+2x^2+4x^3)/(1-2x-x^2+2x^3))` -/
def P10127168970287477462.Spec : Prop :=
  ∀ n, P10127168970287477462.a n = A054111 n

theorem P10127168970287477462.correct : P10127168970287477462.Spec := by
  intro n
  simp only [A054111]

end A054111

/-! ## A054111.P16365092483667680560

`2^(n+1)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A054111.P16365092483667680560
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  2 ^ (n + 1) + a (n - 2)

end

end A054111.P16365092483667680560

namespace A054111

/-- `2^(n+1)+a(n-2)` -/
def P16365092483667680560.Spec : Prop :=
  ∀ n, (P16365092483667680560.a n : ℤ) = A054111 n

/-- Found by the tactic `generating_function`. -/
theorem P16365092483667680560.correct : P16365092483667680560.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054111, Nat.add_sub_cancel, A054111.P16365092483667680560.a, A054111.P10127168970287477462.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054111

/-! ## A054111.P9092910901801979527

`2*a(n-1)+n%2+3` with `a(0)=1, a(1)=2`
-/

namespace A054111.P9092910901801979527
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 1) + (n % 2 + 3)

end

end A054111.P9092910901801979527

namespace A054111

/-- `2*a(n-1)+n%2+3` -/
def P9092910901801979527.Spec : Prop :=
  ∀ n, (P9092910901801979527.a n : ℤ) = A054111 n

/-- Found by the tactic `generating_function`. -/
theorem P9092910901801979527.correct : P9092910901801979527.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054111, Nat.add_sub_cancel, A054111.P9092910901801979527.a, A054111.P10127168970287477462.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054111

/-! ## A054111.P7345885873076033758

`2*a(n-1)-gcd(2, n)+5` with `a(0)=1, a(1)=2`
-/

namespace A054111.P7345885873076033758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 1) - (Nat.gcd 2 n : ℤ) + 5

end

end A054111.P7345885873076033758

namespace A054111

/-- `2*a(n-1)-gcd(2, n)+5` -/
def P7345885873076033758.Spec : Prop :=
  ∀ n, P7345885873076033758.a n = A054111 n

end A054111

/-! ## A054111.P17909092935467912122

`and(1, n)+2*a(n-1)+3` with `a(0)=1, a(1)=2`
-/

namespace A054111.P17909092935467912122
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.land 1 n + (2 * a (n - 1) + 3)

end

end A054111.P17909092935467912122

namespace A054111

/-- `and(1, n)+2*a(n-1)+3` -/
def P17909092935467912122.Spec : Prop :=
  ∀ n, (P17909092935467912122.a n : ℤ) = A054111 n

end A054111

/-! ## A054111.P10843295687890230666

`∑[2*a(n-1)-(-1)^n]` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A054111.P10843295687890230666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5] fun n f1 =>
  2 * f1 (n - 1) - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054111.P10843295687890230666

namespace A054111

/-- `∑[2*a(n-1)-(-1)^n]` -/
def P10843295687890230666.Spec : Prop :=
  ∀ n, P10843295687890230666.a n = A054111 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10843295687890230666.correct : P10843295687890230666.Spec := by
  sequence_tactic Tactics.keepers_merged [A054111] [A054111.P10843295687890230666.f1, A054111.P10843295687890230666.a, A054111.P10127168970287477462.a] []

end A054111

/-! ## A054111.P12215220415296636844

`4-(a(n-2)%2-2*a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A054111.P12215220415296636844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 - (Int.tmod (a (n - 2)) 2 - 2 * a (n - 1))

end

end A054111.P12215220415296636844

namespace A054111

/-- `4-(a(n-2)%2-2*a(n-1))` -/
def P12215220415296636844.Spec : Prop :=
  ∀ n, P12215220415296636844.a n = A054111 n

end A054111

/-! ## A054111.P8685118230389145682

`a(n-1)+1+a(n-1)+a(n-1)%4` with `a(0)=1, a(1)=2`
-/

namespace A054111.P8685118230389145682
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + 1 + (a (n - 1) + a (n - 1) % 4)

end

end A054111.P8685118230389145682

namespace A054111

/-- `a(n-1)+1+a(n-1)+a(n-1)%4` -/
def P8685118230389145682.Spec : Prop :=
  ∀ n, (P8685118230389145682.a n : ℤ) = A054111 n

/-- Found by the tactic `generating_function`. -/
theorem P8685118230389145682.correct : P8685118230389145682.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054111, Nat.add_sub_cancel, A054111.P8685118230389145682.a, A054111.P10127168970287477462.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054111

/-! ## A054111.P4918732022182599241

`abs(3-A000975(n+2))`
-/

namespace A054111.P4918732022182599241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - A000975 (n + 2)|

end

end A054111.P4918732022182599241

namespace A054111

/-- `abs(3-A000975(n+2))` -/
def P4918732022182599241.Spec : Prop :=
  ∀ n, P4918732022182599241.a n = A054111 n

end A054111

/-! ## A054111.P9816212355305554359

`abs(2-∑[A001045(n+2)])`
-/

namespace A054111.P9816212355305554359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A054111.P9816212355305554359

namespace A054111

/-- `abs(2-∑[A001045(n+2)])` -/
def P9816212355305554359.Spec : Prop :=
  ∀ n, P9816212355305554359.a n = A054111 n

end A054111

/-! ## A054111.P14802461367343216084

`A026644(n)+a(n-1)+1` with `a(0)=1, a(1)=2`
-/

namespace A054111.P14802461367343216084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A026644 n + (a (n - 1) + 1)

end

end A054111.P14802461367343216084

namespace A054111

/-- `A026644(n)+a(n-1)+1` -/
def P14802461367343216084.Spec : Prop :=
  ∀ n, P14802461367343216084.a n = A054111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14802461367343216084.correct : P14802461367343216084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054111] [A054111.P14802461367343216084.a, A054111.P10127168970287477462.a] [A026644, A026644.P16501472109801589792.a]

end A054111

/-! ## A054111.P8355023874162799113

`A283506(n)+A014113(n)`
-/

namespace A054111.P8355023874162799113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283506 n + A014113 n

end

end A054111.P8355023874162799113

namespace A054111

/-- `A283506(n)+A014113(n)` -/
def P8355023874162799113.Spec : Prop :=
  ∀ n, P8355023874162799113.a n = A054111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8355023874162799113.correct : P8355023874162799113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054111] [A054111.P8355023874162799113.a, A054111.P10127168970287477462.a] [A014113, A014113.P15218329138423502317.a, A283506, A283506.P16057061174148550.a]

end A054111

/-! ## A054111.P13230778408074159204

`A084639(n+1)-A134451(2*n)`
-/

namespace A054111.P13230778408074159204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084639 (n + 1) - A134451 (2 * n)

end

end A054111.P13230778408074159204

namespace A054111

/-- `A084639(n+1)-A134451(2*n)` -/
def P13230778408074159204.Spec : Prop :=
  ∀ n, P13230778408074159204.a n = A054111 n

end A054111

/-! ## A054111.P13102073469231474389

`A000975(n+2)-A127752(2*n)`
-/

namespace A054111.P13102073469231474389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 (n + 2) - A127752 (2 * n)

end

end A054111.P13102073469231474389

namespace A054111

/-- `A000975(n+2)-A127752(2*n)` -/
def P13102073469231474389.Spec : Prop :=
  ∀ n, P13102073469231474389.a n = A054111 n

end A054111

/-! ## A054111.P14201196476811058770

`A095121(n)+A095121(n)-A000975(n+1)`
-/

namespace A054111.P14201196476811058770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (A095121 n - A000975 (n + 1))

end

end A054111.P14201196476811058770

namespace A054111

/-- `A095121(n)+A095121(n)-A000975(n+1)` -/
def P14201196476811058770.Spec : Prop :=
  ∀ n, P14201196476811058770.a n = A054111 n

end A054111

/-! ## A054111.P1719603671317995996

`A026644(n+1)-(A173114(n)+A000975(n))`
-/

namespace A054111.P1719603671317995996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026644 (n + 1) - (A173114 n + A000975 n)

end

end A054111.P1719603671317995996

namespace A054111

/-- `A026644(n+1)-(A173114(n)+A000975(n))` -/
def P1719603671317995996.Spec : Prop :=
  ∀ n, P1719603671317995996.a n = A054111 n

end A054111

/-!
# A054112: T(n,n-3), array T as in A054110.

The programs for A054112, there is no canonical definition to state claims against.
-/

/-! ## A054112.P6521058312078645012

`A054110(A167614(n+2))`
-/

namespace A054112.P6521058312078645012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054110 (A167614 (n + 2)).toNat

end

end A054112.P6521058312078645012

/-! ## A054112.P9931793268048451238

`A054110(∑[n+4]+2)`
-/

namespace A054112.P9931793268048451238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054110 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A054112.P9931793268048451238

/-!
# A054113: T(2*n,n), array T as in A054110.

The programs for A054113, the canonical program `A054113.P15219506767305577209` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054113 has offset 0).

The definition of A054113 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054113.P6911524568734439579

`2*∑[∑{#}[n, C(n, #)²]]-1`
-/

namespace A054113.P6911524568734439579
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), Nat.choose n k ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - 1

end

end A054113.P6911524568734439579

namespace A054113

/-- `2*∑[∑{#}[n, C(n, #)²]]-1` -/
def P6911524568734439579.Spec : Prop :=
  ∀ n, P6911524568734439579.a n = A054113 n

end A054113

/-! ## A054113.P13398994231120325398

`∑[(4-2/n)*a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A054113.P13398994231120325398
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  (4 - 2 / (n : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054113.P13398994231120325398

namespace A054113

/-- `∑[(4-2/n)*a(n-1)]` -/
def P13398994231120325398.Spec : Prop :=
  ∀ n, P13398994231120325398.a n = (A054113 n : ℚ)

end A054113

/-! ## A054113.P6454115921578667166

`∑{#}[n, 2*C(n, #)²]+a(n-1)` with `a(0)=1`
-/

namespace A054113.P6454115921578667166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 * Nat.choose n k ^ 2 + a (n - 1)

end

end A054113.P6454115921578667166

namespace A054113

/-- `∑{#}[n, 2*C(n, #)²]+a(n-1)` -/
def P6454115921578667166.Spec : Prop :=
  ∀ n, (P6454115921578667166.a n : ℤ) = A054113 n

end A054113

/-! ## A054113.P3283660377954196908

`∑[2*(2-n^(-1))*a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A054113.P3283660377954196908
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  2 * ((2 - (n : ℚ) ^ (-1 : ℤ)) * f1 (n - 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054113.P3283660377954196908

namespace A054113

/-- `∑[2*(2-n^(-1))*a(n-1)]` -/
def P3283660377954196908.Spec : Prop :=
  ∀ n, P3283660377954196908.a n = (A054113 n : ℚ)

end A054113

/-! ## A054113.P17176242515200565400

`∑[record[a(n-1)/(floor(n/2)/n-1)]]` with `a(0)=1, a(1)=4`
-/

namespace A054113.P17176242515200565400
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  f2 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054113.P17176242515200565400

namespace A054113

/-- `∑[record[a(n-1)/(floor(n/2)/n-1)]]` -/
def P17176242515200565400.Spec : Prop :=
  ∀ n, P17176242515200565400.a n = (A054113 n : ℚ)

end A054113

/-! ## A054113.P8561239566290566798

`∑[1+lcm(4, ∑{#}[n-1, C(n, #)²])/2]+n`
-/

namespace A054113.P8561239566290566798
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (Nat.lcm 4 (∑ k ∈ Finset.range (f2 n + 1).toNat, Nat.choose n k ^ 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℚ)

end

end A054113.P8561239566290566798

namespace A054113

/-- `∑[1+lcm(4, ∑{#}[n-1, C(n, #)²])/2]+n` -/
def P8561239566290566798.Spec : Prop :=
  ∀ n, P8561239566290566798.a n = (A054113 n : ℚ)

end A054113

/-! ## A054113.P15219506767305577209

`∑[A100320(n)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054113

/-- `∑[A100320(n)]` -/
def P15219506767305577209.Spec : Prop :=
  ∀ n, P15219506767305577209.a n = A054113 n

theorem P15219506767305577209.correct : P15219506767305577209.Spec := by
  intro n
  simp only [A054113]

end A054113

/-! ## A054113.P7368246848325119014

`∑[A028329(n)]-1`
-/

namespace A054113.P7368246848325119014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028329 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054113.P7368246848325119014

namespace A054113

/-- `∑[A028329(n)]-1` -/
def P7368246848325119014.Spec : Prop :=
  ∀ n, P7368246848325119014.a n = A054113 n

end A054113

/-! ## A054113.P3567865736907028065

`∑[A134760(n)]+n`
-/

namespace A054113.P3567865736907028065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134760 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A054113.P3567865736907028065

namespace A054113

/-- `∑[A134760(n)]+n` -/
def P3567865736907028065.Spec : Prop :=
  ∀ n, P3567865736907028065.a n = A054113 n

end A054113

/-! ## A054113.P15245882414312108417

`2*A006134(n)-1`
-/

namespace A054113.P15245882414312108417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006134 n - 1

end

end A054113.P15245882414312108417

namespace A054113

/-- `2*A006134(n)-1` -/
def P15245882414312108417.Spec : Prop :=
  ∀ n, P15245882414312108417.a n = A054113 n

end A054113

/-! ## A054113.P7407205582646373594

`4*A024718(n)-3`
-/

namespace A054113.P7407205582646373594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A024718 n - 3

end

end A054113.P7407205582646373594

namespace A054113

/-- `4*A024718(n)-3` -/
def P7407205582646373594.Spec : Prop :=
  ∀ n, P7407205582646373594.a n = A054113 n

end A054113

/-! ## A054113.P6462463571013351356

`∑[2*A000984(n)]-1`
-/

namespace A054113.P6462463571013351356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000984 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054113.P6462463571013351356

namespace A054113

/-- `∑[2*A000984(n)]-1` -/
def P6462463571013351356.Spec : Prop :=
  ∀ n, P6462463571013351356.a n = A054113 n

end A054113

/-! ## A054113.P8249465743244494862

`∑[(n+1)*A068875(n)]`
-/

namespace A054113.P8249465743244494862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A068875 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054113.P8249465743244494862

namespace A054113

/-- `∑[(n+1)*A068875(n)]` -/
def P8249465743244494862.Spec : Prop :=
  ∀ n, P8249465743244494862.a n = A054113 n

end A054113

/-! ## A054113.P16265335073667359783

`∑[A047073(2*n+1)]-1`
-/

namespace A054113.P16265335073667359783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047073 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054113.P16265335073667359783

namespace A054113

/-- `∑[A047073(2*n+1)]-1` -/
def P16265335073667359783.Spec : Prop :=
  ∀ n, P16265335073667359783.a n = A054113 n

end A054113

/-! ## A054113.P4745410098724200718

`∑[A063886(2*n+1)]-1`
-/

namespace A054113.P4745410098724200718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054113.P4745410098724200718

namespace A054113

/-- `∑[A063886(2*n+1)]-1` -/
def P4745410098724200718.Spec : Prop :=
  ∀ n, P4745410098724200718.a n = A054113 n

end A054113

/-! ## A054113.P4415832050829433185

`2*A100066(2*(n+1))-1`
-/

namespace A054113.P4415832050829433185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100066 (2 * (n + 1)) - 1

end

end A054113.P4415832050829433185

namespace A054113

/-- `2*A100066(2*(n+1))-1` -/
def P4415832050829433185.Spec : Prop :=
  ∀ n, P4415832050829433185.a n = A054113 n

end A054113

/-! ## A054113.P12095596628295484491

`2*A124642(2*n+1)-1`
-/

namespace A054113.P12095596628295484491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A124642 (2 * n + 1) - 1

end

end A054113.P12095596628295484491

namespace A054113

/-- `2*A124642(2*n+1)-1` -/
def P12095596628295484491.Spec : Prop :=
  ∀ n, P12095596628295484491.a n = A054113 n

end A054113

/-! ## A054113.P35633115083832892

`2*A174783(2*n+1)-1`
-/

namespace A054113.P35633115083832892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A174783 (2 * n + 1) - 1

end

end A054113.P35633115083832892

namespace A054113

/-- `2*A174783(2*n+1)-1` -/
def P35633115083832892.Spec : Prop :=
  ∀ n, P35633115083832892.a n = A054113 n

end A054113

/-! ## A054113.P9006832839086164697

`2*A078478(2*(n+2))-1`
-/

namespace A054113.P9006832839086164697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078478 (2 * (n + 2)) - 1

end

end A054113.P9006832839086164697

namespace A054113

/-- `2*A078478(2*(n+2))-1` -/
def P9006832839086164697.Spec : Prop :=
  ∀ n, P9006832839086164697.a n = A054113 n

end A054113

/-! ## A054113.P11709397808009223078

`∑[2*(n+1)*A000108(n)]-1`
-/

namespace A054113.P11709397808009223078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * A000108 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054113.P11709397808009223078

namespace A054113

/-- `∑[2*(n+1)*A000108(n)]-1` -/
def P11709397808009223078.Spec : Prop :=
  ∀ n, P11709397808009223078.a n = A054113 n

end A054113

/-!
# A054114: T(2n+1,n), array T as in A054110.

The programs for A054114, the canonical program `A054114.P183124676914580756` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054114 has offset 0).

The definition of A054114 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054114.P5541310036934519507

`A006134(n+1)-ceil(acot(n))`
-/

namespace A054114.P5541310036934519507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006134 (n + 1) - ⌈SequenceMachineLib.acot (n : ℝ)⌉

end

end A054114.P5541310036934519507

namespace A054114

/-- `A006134(n+1)-ceil(acot(n))` -/
def P5541310036934519507.Spec : Prop :=
  ∀ n, P5541310036934519507.a n = A054114 n

end A054114

/-! ## A054114.P4506358198532958123

`∑[A000984(n+1)]-floor(acot(n))`
-/

namespace A054114.P4506358198532958123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A054114.P4506358198532958123

namespace A054114

/-- `∑[A000984(n+1)]-floor(acot(n))` -/
def P4506358198532958123.Spec : Prop :=
  ∀ n, P4506358198532958123.a n = A054114 n

end A054114

/-! ## A054114.P1837300217749733973

`A066796(n+1)+ceil(sin(n)²)-1`
-/

namespace A054114.P1837300217749733973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066796 (n + 1) + (⌈Real.sin (n : ℝ) ^ 2⌉ - 1)

end

end A054114.P1837300217749733973

namespace A054114

/-- `A066796(n+1)+ceil(sin(n)²)-1` -/
def P1837300217749733973.Spec : Prop :=
  ∀ n, P1837300217749733973.a n = A054114 n

end A054114

/-! ## A054114.P15726009180713665252

`∑[∏[4-2/(n+1)]/2]*A040000(n)`
-/

namespace A054114.P15726009180713665252
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f2 j) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A040000 n : ℚ)

end

end A054114.P15726009180713665252

namespace A054114

/-- `∑[∏[4-2/(n+1)]/2]*A040000(n)` -/
def P15726009180713665252.Spec : Prop :=
  ∀ n, P15726009180713665252.a n = (A054114 n : ℚ)

end A054114

/-! ## A054114.P9245216586909085230

`∑[∏[4-2/(n+1)]/2]*A036453(n+1)`
-/

namespace A054114.P9245216586909085230
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f2 j) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A036453 (n + 1) : ℚ)

end

end A054114.P9245216586909085230

namespace A054114

/-- `∑[∏[4-2/(n+1)]/2]*A036453(n+1)` -/
def P9245216586909085230.Spec : Prop :=
  ∀ n, P9245216586909085230.a n = (A054114 n : ℚ)

end A054114

/-! ## A054114.P7377234131685700816

`A066796(n+1)-A000007(n)`
-/

namespace A054114.P7377234131685700816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066796 (n + 1) - A000007 n

end

end A054114.P7377234131685700816

namespace A054114

/-- `A066796(n+1)-A000007(n)` -/
def P7377234131685700816.Spec : Prop :=
  ∀ n, P7377234131685700816.a n = A054114 n

end A054114

/-! ## A054114.P7223656153123027561

`A040000(n)*A079309(n+1)`
-/

namespace A054114.P7223656153123027561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A079309 (n + 1)

end

end A054114.P7223656153123027561

namespace A054114

/-- `A040000(n)*A079309(n+1)` -/
def P7223656153123027561.Spec : Prop :=
  ∀ n, P7223656153123027561.a n = A054114 n

end A054114

/-! ## A054114.P9483046686475596548

`A066796(n+1)/A054977(n)`
-/

namespace A054114.P9483046686475596548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066796 (n + 1) : ℚ) / (A054977 n : ℚ)

end

end A054114.P9483046686475596548

namespace A054114

/-- `A066796(n+1)/A054977(n)` -/
def P9483046686475596548.Spec : Prop :=
  ∀ n, P9483046686475596548.a n = (A054114 n : ℚ)

end A054114

/-! ## A054114.P17187053091183417764

`A057427(n)+A006134(n+1)-2`
-/

namespace A054114.P17187053091183417764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + (A006134 (n + 1) - 2)

end

end A054114.P17187053091183417764

namespace A054114

/-- `A057427(n)+A006134(n+1)-2` -/
def P17187053091183417764.Spec : Prop :=
  ∀ n, P17187053091183417764.a n = A054114 n

end A054114

/-! ## A054114.P12715266244494293178

`A036453(n+1)*A079309(n+1)`
-/

namespace A054114.P12715266244494293178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A079309 (n + 1)

end

end A054114.P12715266244494293178

namespace A054114

/-- `A036453(n+1)*A079309(n+1)` -/
def P12715266244494293178.Spec : Prop :=
  ∀ n, P12715266244494293178.a n = A054114 n

end A054114

/-! ## A054114.P183124676914580756

`A000032(C(2, n+2))*∑[A001700(n)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054114

/-- `A000032(C(2, n+2))*∑[A001700(n)]` -/
def P183124676914580756.Spec : Prop :=
  ∀ n, P183124676914580756.a n = A054114 n

theorem P183124676914580756.correct : P183124676914580756.Spec := by
  intro n
  simp only [A054114]

end A054114

/-! ## A054114.P4623722112596475769

`A006134(n+1)-(A010051(2*(n+1))+1)`
-/

namespace A054114.P4623722112596475769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006134 (n + 1) - (A010051 (2 * (n + 1)) + 1)

end

end A054114.P4623722112596475769

namespace A054114

/-- `A006134(n+1)-(A010051(2*(n+1))+1)` -/
def P4623722112596475769.Spec : Prop :=
  ∀ n, P4623722112596475769.a n = A054114 n

end A054114

/-! ## A054114.P14340469542321490780

`A006134(A057427(n)+n)-A057427(n)`
-/

namespace A054114.P14340469542321490780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006134 (A057427 n + (n : ℤ)).toNat - A057427 n

end

end A054114.P14340469542321490780

namespace A054114

/-- `A006134(A057427(n)+n)-A057427(n)` -/
def P14340469542321490780.Spec : Prop :=
  ∀ n, P14340469542321490780.a n = A054114 n

end A054114

/-! ## A054114.P16458523570481048350

`A020639(A000010(n+2))*∑[A001700(n)]`
-/

namespace A054114.P16458523570481048350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000010 (n + 2)).toNat * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054114.P16458523570481048350

namespace A054114

/-- `A020639(A000010(n+2))*∑[A001700(n)]` -/
def P16458523570481048350.Spec : Prop :=
  ∀ n, P16458523570481048350.a n = A054114 n

end A054114

/-! ## A054114.P4407006019014119319

`A029653(∑[n])*A079309(n+1)`
-/

namespace A054114.P4407006019014119319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029653 (∑ j ∈ Finset.range (n + 1), f1 j) * A079309 (n + 1)

end

end A054114.P4407006019014119319

namespace A054114

/-- `A029653(∑[n])*A079309(n+1)` -/
def P4407006019014119319.Spec : Prop :=
  ∀ n, P4407006019014119319.a n = A054114 n

end A054114

/-!
# A054115: Triangular array generated by its row sums: T(n,0)=1 for n >= 1, T(n,1)=r(n-1), T(n,k)=T(n,k-1)+r(n-k) for k=2,3,...,n, n >= 2, r(h)=sum of the numbers in row h of T.

The programs for A054115, the canonical program `A054115.P12923722601801715663` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054115 has offset 0).

The definition of A054115 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2486 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054115.P12923722601801715663

`A143122(A038722(n+1)%A080036(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A054115

/-- `A143122(A038722(n+1)%A080036(n))` -/
def P12923722601801715663.Spec : Prop :=
  ∀ n, P12923722601801715663.a n = A054115 n

theorem P12923722601801715663.correct : P12923722601801715663.Spec := by
  intro n
  simp only [A054115]

end A054115

/-! ## A054115.P16702066241791500343

`gcd(A143122(A038722(n+1)), A197870(n))`
-/

namespace A054115.P16702066241791500343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A143122 (A038722 (n + 1)).toNat) (A197870 n)

end

end A054115.P16702066241791500343

namespace A054115

/-- `gcd(A143122(A038722(n+1)), A197870(n))` -/
def P16702066241791500343.Spec : Prop :=
  ∀ n, (P16702066241791500343.a n : ℤ) = A054115 n

end A054115

/-! ## A054115.P4364729526390852149

`A100822(C(2, n)+n)`
-/

namespace A054115.P4364729526390852149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100822 (Nat.choose 2 n + n)

end

end A054115.P4364729526390852149

namespace A054115

/-- `A100822(C(2, n)+n)` -/
def P4364729526390852149.Spec : Prop :=
  ∀ n, P4364729526390852149.a n = A054115 n

end A054115

/-!
# A054116: a(n) = T(n,n-1), array T as in A054115.

The programs for A054116, the canonical program `A054116.P1186045777908171936` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054116 has offset 1).

The definition of A054116 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054116.P1186045777908171936

`a(n-1)+(n+1)!` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054116

/-- `a(n-1)+(n+1)!` -/
def P1186045777908171936.Spec : Prop :=
  ∀ n, (P1186045777908171936.a n : ℤ) = A054116 (n + 1)

theorem P1186045777908171936.correct : P1186045777908171936.Spec := by
  intro n
  simp only [A054116, Nat.add_sub_cancel]

end A054116

/-! ## A054116.P2115301561739958674

`record[abs(2-∑[n!])]`
-/

namespace A054116.P2115301561739958674
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054116.P2115301561739958674

namespace A054116

/-- `record[abs(2-∑[n!])]` -/
def P2115301561739958674.Spec : Prop :=
  ∀ n, P2115301561739958674.a n = A054116 (n + 1)

end A054116

/-! ## A054116.P12187593908440582817

`∑[floor(atan(n)+n)!]`
-/

namespace A054116.P12187593908440582817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ⌊Real.arctan (n : ℝ) + (n : ℝ)⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054116.P12187593908440582817

namespace A054116

/-- `∑[floor(atan(n)+n)!]` -/
def P12187593908440582817.Spec : Prop :=
  ∀ n, (P12187593908440582817.a n : ℤ) = A054116 (n + 1)

end A054116

/-! ## A054116.P13079079042499234625

`∑[(1-char[1]+n)!]`
-/

namespace A054116.P13079079042499234625
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054116.P13079079042499234625

namespace A054116

/-- `∑[(1-char[1]+n)!]` -/
def P13079079042499234625.Spec : Prop :=
  ∀ n, (P13079079042499234625.a n : ℤ) = A054116 (n + 1)

end A054116

/-! ## A054116.P8632314789771662882

`∑[∏[n+1]-char[1]]`
-/

namespace A054116.P8632314789771662882
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054116.P8632314789771662882

namespace A054116

/-- `∑[∏[n+1]-char[1]]` -/
def P8632314789771662882.Spec : Prop :=
  ∀ n, P8632314789771662882.a n = A054116 (n + 1)

end A054116

/-! ## A054116.P4312470393242279799

`record[a(n-1)+n!]` with `a(0)=1, a(1)=0`
-/

namespace A054116.P4312470393242279799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + Nat.factorial n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054116.P4312470393242279799

namespace A054116

/-- `record[a(n-1)+n!]` -/
def P4312470393242279799.Spec : Prop :=
  ∀ n, (P4312470393242279799.a n : ℤ) = A054116 (n + 1)

end A054116

/-! ## A054116.P3978350944866005374

`∏[n+1]+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A054116.P3978350944866005374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A054116.P3978350944866005374

namespace A054116

/-- `∏[n+1]+a(n-1)` -/
def P3978350944866005374.Spec : Prop :=
  ∀ n, (P3978350944866005374.a n : ℤ) = A054116 (n + 1)

end A054116

/-! ## A054116.P2040659314204616408

`∑[(n+1)*a(n-1)]` with `a(0)=1, a(1)=1, a(2)=6`
-/

namespace A054116.P2040659314204616408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 6] fun n f1 =>
  (n + 1) * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054116.P2040659314204616408

namespace A054116

/-- `∑[(n+1)*a(n-1)]` -/
def P2040659314204616408.Spec : Prop :=
  ∀ n, (P2040659314204616408.a n : ℤ) = A054116 (n + 1)

end A054116

/-! ## A054116.P13279436400401427978

`∑[(n+1)!]-n²%(n+1)`
-/

namespace A054116.P13279436400401427978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n ^ 2 % (n + 1) : ℕ) : ℤ)

end

end A054116.P13279436400401427978

namespace A054116

/-- `∑[(n+1)!]-n²%(n+1)` -/
def P13279436400401427978.Spec : Prop :=
  ∀ n, P13279436400401427978.a n = A054116 (n + 1)

end A054116

/-! ## A054116.P3127529332393997350

`floor(∑[(n+1)!]-n/(n+1))`
-/

namespace A054116.P3127529332393997350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - (n : ℚ) / (n + 1 : ℚ)⌋

end

end A054116.P3127529332393997350

namespace A054116

/-- `floor(∑[(n+1)!]-n/(n+1))` -/
def P3127529332393997350.Spec : Prop :=
  ∀ n, P3127529332393997350.a n = A054116 (n + 1)

end A054116

/-!
# A054117: T(n,n-2), array T as in A054115.

The programs for A054117, there is no canonical definition to state claims against.
-/

/-! ## A054117.P14435755966551106578

`∑[(n+2)!-char[1]]-1`
-/

namespace A054117.P14435755966551106578
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 2) : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054117.P14435755966551106578

/-! ## A054117.P10570746807225224621

`∑[(n+2)!-and(1, n!)]`
-/

namespace A054117.P10570746807225224621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 2) : ℤ) - (Nat.land 1 (Nat.factorial n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054117.P10570746807225224621

/-! ## A054117.P6886360854810689388

`∑[∏[n+2]-n!%2]`
-/

namespace A054117.P6886360854810689388
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((Nat.factorial n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054117.P6886360854810689388

/-! ## A054117.P9727295564410946445

`∑[(n+2)!-C(n, n²)]`
-/

namespace A054117.P9727295564410946445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 2) : ℤ) - (Nat.choose n (n ^ 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054117.P9727295564410946445

/-! ## A054117.P3773787320156939963

`record[n!+a(n-1)]` with `a(0)=1, a(1)=-2`
-/

namespace A054117.P3773787320156939963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n f1 =>
  (Nat.factorial n : ℤ) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054117.P3773787320156939963

/-! ## A054117.P2839234933298220606

`a(n-1)+(n+2)!` with `a(0)=1, a(1)=6`
-/

namespace A054117.P2839234933298220606
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 1) + Nat.factorial (n + 2)

end

end A054117.P2839234933298220606

/-! ## A054117.P15172488784254420959

`∏[n+2]+a(n-1)` with `a(0)=1, a(1)=6`
-/

namespace A054117.P15172488784254420959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A054117.P15172488784254420959

/-! ## A054117.P1849552113114222487

`record[∑[a(n-1)*n]]` with `a(0)=1, a(1)=-3, a(2)=2`
-/

namespace A054117.P1849552113114222487
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -3, 2] fun n f2 =>
  f2 (n - 1) * (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054117.P1849552113114222487

/-! ## A054117.P15077559334218714354

`-∑[C(2, 2*n)-(n+2)!]`
-/

namespace A054117.P15077559334218714354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (2 * n) : ℤ) - (Nat.factorial (n + 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054117.P15077559334218714354

/-! ## A054117.P17380678836359280318

`∑[(n+2)!-round(1/(n+1))]`
-/

namespace A054117.P17380678836359280318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 2) : ℤ) - SequenceMachineLib.roundAway (1 / (n + 1 : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054117.P17380678836359280318

/-!
# A054118: Subdiagonal T(n,n-3), array T as in A054115.

The programs for A054118, there is no canonical definition to state claims against.
-/

/-! ## A054118.P2750183726519182561

`(n+4)*a(n-1)-(n+3)*a(n-2)` with `a(0)=1, a(1)=24, a(2)=144`
-/

namespace A054118.P2750183726519182561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24, 144] fun n a =>
  (n + 4 : ℤ) * a (n - 1) - (n + 3 : ℤ) * a (n - 2)

end

end A054118.P2750183726519182561

/-! ## A054118.P11375407894279637964

`a(n-1)+(n+3)!` with `a(0)=1, a(1)=24`
-/

namespace A054118.P11375407894279637964
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 24] fun n a =>
  a (n - 1) + Nat.factorial (n + 3)

end

end A054118.P11375407894279637964

/-! ## A054118.P7435324216419862277

`A054115(∑[n+3]+n+3)`
-/

namespace A054118.P7435324216419862277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054115 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A054118.P7435324216419862277

/-! ## A054118.P9681719022998667386

`record[A000142(n)+a(n-1)]` with `a(0)=1, a(1)=-8`
-/

namespace A054118.P9681719022998667386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -8] fun n f1 =>
  A000142 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054118.P9681719022998667386

/-! ## A054118.P12924842288122654946

`record[n!+a(A023443(n))]` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A054118.P12924842288122654946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 0] fun n f1 =>
  Nat.factorial n + f1 (A023443 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054118.P12924842288122654946

/-! ## A054118.P17319474245935877163

`A000142(n+3)+(1-char[1])*a(n-1)` with `a(0)=1`
-/

namespace A054118.P17319474245935877163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000142 (n + 3) + (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * a (n - 1)

end

end A054118.P17319474245935877163

/-! ## A054118.P1192985318711622383

`A057428(n)+∑[A342856(n+1)]`
-/

namespace A054118.P1192985318711622383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054118.P1192985318711622383

/-! ## A054118.P4702137119727701313

`A143122((∑[n+3]+7)%A090995(n+1))`
-/

namespace A054118.P4702137119727701313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143122 (Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j + 7 : ℕ) : ℤ) (A090995 (n + 1))).toNat

end

end A054118.P4702137119727701313

/-! ## A054118.P3313210453438455223

`A211370(A027379(A173474(n+1)))`
-/

namespace A054118.P3313210453438455223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211370 (A027379 (A173474 (n + 1)).toNat).toNat

end

end A054118.P3313210453438455223

/-! ## A054118.P14789440480335437200

`record[A214152(n+3)+T(n-1,k-1)]` with `a(0)=1, a(1)=0, a(2)=-1, a(3)=0`
-/

namespace A054118.P14789440480335437200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, -1, 0] fun n f1 =>
  A214152 (n + 3) + SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054118.P14789440480335437200

/-!
# A054119: a(n) = n! + (n-1)! + (n-2)!.

The programs for A054119, there is no canonical definition to state claims against.
-/

/-! ## A054119.P14846426753649113083

`n!+n*abs(2-n)!`
-/

namespace A054119.P14846426753649113083
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n + n * Nat.factorial |2 - (n : ℤ)|.toNat

end

end A054119.P14846426753649113083

/-! ## A054119.P6702694320998417377

`∑[A260338(A060577(n))]`
-/

namespace A054119.P6702694320998417377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260338 (A060577 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054119.P6702694320998417377

/-! ## A054119.P9848721291223790038

`A143122(∑[A326178(n)])`
-/

namespace A054119.P9848721291223790038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143122 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A054119.P9848721291223790038

/-! ## A054119.P455152783015970569

`∑[A000142(n)]-A003422(A289207(n))`
-/

namespace A054119.P455152783015970569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A003422 (A289207 n).toNat

end

end A054119.P455152783015970569

/-! ## A054119.P278707066831983894

`Δ[A014144(n)]-A003422(A289207(n))`
-/

namespace A054119.P278707066831983894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014144 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A003422 (A289207 n).toNat

end

end A054119.P278707066831983894

/-! ## A054119.P9303889475091479646

`A003422(n+1)-A003422(A289207(n))`
-/

namespace A054119.P9303889475091479646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 (n + 1) - A003422 (A289207 n).toNat

end

end A054119.P9303889475091479646

/-! ## A054119.P9897892876193752917

`A000142(n)-(A003422(A289207(n))-A003422(n))`
-/

namespace A054119.P9897892876193752917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - (A003422 (A289207 n).toNat - A003422 n)

end

end A054119.P9897892876193752917

/-!
# A054120: Triangular array T(n,k): start with T(n,0)=T(n,n)=1 for n >= 0; recursively, draw vertical lines through T(n-1,k-1) if present and T(n-1,k) if present; then T(n,k) is the sum of T(i,j) that lie on or between the lines and not below T(n,k).

The programs for A054120, the canonical program `A054120.P1921494184323580172` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054120 has offset 0).

The definition of A054120 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054120.P1921494184323580172

`2*T(n-2,k-1)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=3`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054120

/-- `2*T(n-2,k-1)+T(n-1,k)+T(n-1,k-1)` -/
def P1921494184323580172.Spec : Prop :=
  ∀ n, (P1921494184323580172.a n : ℤ) = A054120 n

theorem P1921494184323580172.correct : P1921494184323580172.Spec := by
  intro n
  simp only [A054120]

end A054120

/-! ## A054120.P6283676517000336298

`A338934(n)+A108611(A114176(n))`
-/

namespace A054120.P6283676517000336298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338934 n + A108611 (A114176 n).toNat

end

end A054120.P6283676517000336298

namespace A054120

/-- `A338934(n)+A108611(A114176(n))` -/
def P6283676517000336298.Spec : Prop :=
  ∀ n, P6283676517000336298.a n = A054120 n

end A054120

/-! ## A054120.P1084945863734813172

`A108611(A180959(n))+A106597(n)`
-/

namespace A054120.P1084945863734813172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108611 (A180959 n).toNat + A106597 n

end

end A054120.P1084945863734813172

namespace A054120

/-- `A108611(A180959(n))+A106597(n)` -/
def P1084945863734813172.Spec : Prop :=
  ∀ n, P1084945863734813172.a n = A054120 n

end A054120

/-! ## A054120.P1340704167771097119

`A070081(A176429(n))`
-/

namespace A054120.P1340704167771097119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070081 (A176429 n).toNat

end

end A054120.P1340704167771097119

namespace A054120

/-- `A070081(A176429(n))` -/
def P1340704167771097119.Spec : Prop :=
  ∀ n, P1340704167771097119.a n = A054120 n

end A054120

/-!
# A054121: T(n,n-3), array T as in A054120.

The programs for A054121, the canonical program `A054121.P12391114790702522884` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054121 has offset 3).

The definition of A054121 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054121.P12391114790702522884

`ogf((1+5x+9x^2+8x^3+4x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054121

/-- `ogf((1+5x+9x^2+8x^3+4x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P12391114790702522884.Spec : Prop :=
  ∀ n, P12391114790702522884.a n = A054121 (n + 3)

theorem P12391114790702522884.correct : P12391114790702522884.Spec := by
  intro n
  simp only [A054121, Nat.add_sub_cancel]

end A054121

/-! ## A054121.P7953647841904027379

`max(9*(n+3)^3-90*(n+3)²+321*(n+3)-402, 2)/2`
-/

namespace A054121.P7953647841904027379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (max ((9 * (n + 3) ^ 3 : ℤ) - (90 * (n + 3) ^ 2 : ℤ) + (321 * (n + 3) : ℤ) - 402) (2 : ℤ) : ℚ) / 2

end

end A054121.P7953647841904027379

namespace A054121

/-- `max(9*(n+3)^3-90*(n+3)²+321*(n+3)-402, 2)/2` -/
def P7953647841904027379.Spec : Prop :=
  ∀ n, P7953647841904027379.a n = (A054121 (n + 3) : ℚ)

end A054121

/-! ## A054121.P9324498542610417734

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=9, a(2)=39, a(3)=114, a(4)=261`
-/

namespace A054121.P9324498542610417734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 39, 114, 261] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A054121.P9324498542610417734

namespace A054121

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9324498542610417734.Spec : Prop :=
  ∀ n, P9324498542610417734.a n = A054121 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P9324498542610417734.correct : P9324498542610417734.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054121, Nat.add_sub_cancel, A054121.P9324498542610417734.a, A054121.P12391114790702522884.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054121

/-! ## A054121.P10570061745768379789

`∑[∑[ogf((1+5x+9x^2+8x^3+4x^4)/(1-2x+x^2))]]`
-/

namespace A054121.P10570061745768379789
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 9, 8, 4] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054121.P10570061745768379789

namespace A054121

/-- `∑[∑[ogf((1+5x+9x^2+8x^3+4x^4)/(1-2x+x^2))]]` -/
def P10570061745768379789.Spec : Prop :=
  ∀ n, P10570061745768379789.a n = A054121 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P10570061745768379789.correct : P10570061745768379789.Spec := by
  sequence_tactic Tactics.keepers_merged [A054121] [A054121.P10570061745768379789.f2, A054121.P10570061745768379789.f1, A054121.P10570061745768379789.a, A054121.P12391114790702522884.a] []

end A054121

/-! ## A054121.P15490617491472344944

`A172229(n+1)+A140091(n)+A028310(n)`
-/

namespace A054121.P15490617491472344944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172229 (n + 1) + (A140091 n + A028310 n)

end

end A054121.P15490617491472344944

namespace A054121

/-- `A172229(n+1)+A140091(n)+A028310(n)` -/
def P15490617491472344944.Spec : Prop :=
  ∀ n, P15490617491472344944.a n = A054121 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15490617491472344944.correct : P15490617491472344944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054121] [A054121.P15490617491472344944.a, A054121.P12391114790702522884.a] [A028310, A028310.P18130301328277559831.a, A140091, A140091.P14997291960642192641.a, A172229, A172229.P7514041131900649653.a]

end A054121

/-! ## A054121.P6132913285151444907

`A201347(A008486(n))+A060747(n)`
-/

namespace A054121.P6132913285151444907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201347 (A008486 n).toNat + A060747 n

end

end A054121.P6132913285151444907

namespace A054121

/-- `A201347(A008486(n))+A060747(n)` -/
def P6132913285151444907.Spec : Prop :=
  ∀ n, P6132913285151444907.a n = A054121 (n + 3)

end A054121

/-! ## A054121.P16283842397846092853

`A054120(A167614(n+2))`
-/

namespace A054121.P16283842397846092853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054120 (A167614 (n + 2)).toNat

end

end A054121.P16283842397846092853

namespace A054121

/-- `A054120(A167614(n+2))` -/
def P16283842397846092853.Spec : Prop :=
  ∀ n, P16283842397846092853.a n = A054121 (n + 3)

end A054121

/-! ## A054121.P4666935777332779288

`A054120(∑[n+3]+n+3)`
-/

namespace A054121.P4666935777332779288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054120 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A054121.P4666935777332779288

namespace A054121

/-- `A054120(∑[n+3]+n+3)` -/
def P4666935777332779288.Spec : Prop :=
  ∀ n, P4666935777332779288.a n = A054121 (n + 3)

end A054121

/-!
# A054122: T(2n,n), array T as in A054120.

The programs for A054122, the canonical program `A054122.P7130601607095019707` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054122 has offset 0).

The definition of A054122 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 117 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054122.P2308361256122950550

`(1+n)/2*A025231(n+1)`
-/

namespace A054122.P2308361256122950550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / 2 * (A025231 (n + 1) : ℚ)

end

end A054122.P2308361256122950550

namespace A054122

/-- `(1+n)/2*A025231(n+1)` -/
def P2308361256122950550.Spec : Prop :=
  ∀ n, P2308361256122950550.a n = (A054122 n : ℚ)

end A054122

/-! ## A054122.P7130601607095019707

`ceil((n+1)/2*A047891(n+1))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A054122

/-- `ceil((n+1)/2*A047891(n+1))` -/
def P7130601607095019707.Spec : Prop :=
  ∀ n, P7130601607095019707.a n = A054122 n

theorem P7130601607095019707.correct : P7130601607095019707.Spec := by
  intro n
  simp only [A054122]

end A054122

/-! ## A054122.P7683888118588458397

`A069835(n)-A299989(n²)`
-/

namespace A054122.P7683888118588458397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069835 n - A299989 (n ^ 2)

end

end A054122.P7683888118588458397

namespace A054122

/-- `A069835(n)-A299989(n²)` -/
def P7683888118588458397.Spec : Prop :=
  ∀ n, P7683888118588458397.a n = A054122 n

end A054122

/-! ## A054122.P1294815067227072623

`Δ[A299989(n²)]`
-/

namespace A054122.P1294815067227072623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299989 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054122.P1294815067227072623

namespace A054122

/-- `Δ[A299989(n²)]` -/
def P1294815067227072623.Spec : Prop :=
  ∀ n, P1294815067227072623.a n = A054122 n

end A054122

/-! ## A054122.P14362448248493754172

`A054120(∑[4*n])`
-/

namespace A054122.P14362448248493754172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054120 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054122.P14362448248493754172

namespace A054122

/-- `A054120(∑[4*n])` -/
def P14362448248493754172.Spec : Prop :=
  ∀ n, P14362448248493754172.a n = A054122 n

end A054122

/-! ## A054122.P686810156838290547

`record[A054120(∑[A014682(n)+1])]`
-/

namespace A054122.P686810156838290547
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054120 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054122.P686810156838290547

namespace A054122

/-- `record[A054120(∑[A014682(n)+1])]` -/
def P686810156838290547.Spec : Prop :=
  ∀ n, P686810156838290547.a n = A054122 n

end A054122

/-!
# A054123: Right Fibonacci row-sum array T(n,k), n >= 0, 0<=k<=n.

The programs for A054123, the canonical program `A054123.P7607186991573715611` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054123 has offset 0).

The definition of A054123 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054123.P7607186991573715611

`A052509(n-row(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A054123

/-- `A052509(n-row(n))` -/
def P7607186991573715611.Spec : Prop :=
  ∀ n, P7607186991573715611.a n = A054123 n

theorem P7607186991573715611.correct : P7607186991573715611.Spec := by
  intro n
  simp only [A054123]

end A054123

/-! ## A054123.P7416584761333564469

`A054125(n)-A054124(n)`
-/

namespace A054123.P7416584761333564469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054125 n - A054124 n

end

end A054123.P7416584761333564469

namespace A054123

/-- `A054125(n)-A054124(n)` -/
def P7416584761333564469.Spec : Prop :=
  ∀ n, P7416584761333564469.a n = A054123 n

/-- Found by the tactic `unfold_references`. -/
theorem P7416584761333564469.correct : P7416584761333564469.Spec := by
  intro n
  simp only [A054123, Nat.add_sub_cancel, A054123.P7416584761333564469.a, A054123.P7607186991573715611.a, A052509, A052509.P13934039839570527043.a, A054124, A054124.P15274337926297579620.a, A054125, A054125.P1991655135877599388.a, A052553, A052553.P6824603088273532891.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054123

/-! ## A054123.P15554580323255840757

`A004070(A056943(n+1))`
-/

namespace A054123.P15554580323255840757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004070 (A056943 (n + 1)).toNat

end

end A054123.P15554580323255840757

namespace A054123

/-- `A004070(A056943(n+1))` -/
def P15554580323255840757.Spec : Prop :=
  ∀ n, P15554580323255840757.a n = A054123 n

end A054123

/-! ## A054123.P17828781216759995776

`A054124(row(n)-2*col(n)+n)`
-/

namespace A054123.P17828781216759995776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A054123.P17828781216759995776

namespace A054123

/-- `A054124(row(n)-2*col(n)+n)` -/
def P17828781216759995776.Spec : Prop :=
  ∀ n, P17828781216759995776.a n = A054123 n

end A054123

/-! ## A054123.P3437280707010637943

`A163352(A106396(n+1))`
-/

namespace A054123.P3437280707010637943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163352 (A106396 (n + 1)).toNat

end

end A054123.P3437280707010637943

namespace A054123

/-- `A163352(A106396(n+1))` -/
def P3437280707010637943.Spec : Prop :=
  ∀ n, P3437280707010637943.a n = A054123 n

end A054123

/-!
# A054124: Left Fibonacci row-sum array, n >= 0, 0<=k<=n.

The programs for A054124, the canonical program `A054124.P15274337926297579620` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054124 has offset 0).

The definition of A054124 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054124.P15274337926297579620

`T(n-2,k)+C(col(n), row(n)-col(n))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054124

/-- `T(n-2,k)+C(col(n), row(n)-col(n))` -/
def P15274337926297579620.Spec : Prop :=
  ∀ n, (P15274337926297579620.a n : ℤ) = A054124 n

theorem P15274337926297579620.correct : P15274337926297579620.Spec := by
  intro n
  simp only [A054124]

end A054124

/-! ## A054124.P504593197882384267

`T(n-1,k-1)+T(n-1,k)-T(row(n)-3, col(n)-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A054124.P504593197882384267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 3) ((SequenceMachineLib.triCol n : ℤ) - 1)

end

end A054124.P504593197882384267

namespace A054124

/-- `T(n-1,k-1)+T(n-1,k)-T(row(n)-3, col(n)-1)` -/
def P504593197882384267.Spec : Prop :=
  ∀ n, P504593197882384267.a n = A054124 n

end A054124

/-! ## A054124.P9032974060715287238

`A026729(n)+T(n-2,k)` with `a(0)=1, a(1)=1`
-/

namespace A054124.P9032974060715287238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A026729 n + SequenceMachineLib.triUp2 a n

end

end A054124.P9032974060715287238

namespace A054124

/-- `A026729(n)+T(n-2,k)` -/
def P9032974060715287238.Spec : Prop :=
  ∀ n, P9032974060715287238.a n = A054124 n

end A054124

/-! ## A054124.P8368190451781289151

`round(sqrt(A058393(n)²+1))`
-/

namespace A054124.P8368190451781289151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A058393 n ^ 2 + 1 : ℝ))

end

end A054124.P8368190451781289151

namespace A054124

/-- `round(sqrt(A058393(n)²+1))` -/
def P8368190451781289151.Spec : Prop :=
  ∀ n, P8368190451781289151.a n = A054124 n

end A054124

/-! ## A054124.P366682450303160911

`A284938(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A054124.P366682450303160911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A284938 (n + 1) + SequenceMachineLib.triUp a n

end

end A054124.P366682450303160911

namespace A054124

/-- `A284938(n+1)+T(n-1,k)` -/
def P366682450303160911.Spec : Prop :=
  ∀ n, P366682450303160911.a n = A054124 n

end A054124

/-! ## A054124.P1306202527327040060

`A052509(n-col(n)-col(n))`
-/

namespace A054124.P1306202527327040060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052509 ((n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A054124.P1306202527327040060

namespace A054124

/-- `A052509(n-col(n)-col(n))` -/
def P1306202527327040060.Spec : Prop :=
  ∀ n, P1306202527327040060.a n = A054124 n

end A054124

/-! ## A054124.P10103003792293787278

`A058393(A073423(n)+n)`
-/

namespace A054124.P10103003792293787278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058393 (A073423 n + (n : ℤ)).toNat

end

end A054124.P10103003792293787278

namespace A054124

/-- `A058393(A073423(n)+n)` -/
def P10103003792293787278.Spec : Prop :=
  ∀ n, P10103003792293787278.a n = A054124 n

end A054124

/-! ## A054124.P14567190654176028146

`A054125(n)-A054123(n)`
-/

namespace A054124.P14567190654176028146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054125 n - A054123 n

end

end A054124.P14567190654176028146

namespace A054124

/-- `A054125(n)-A054123(n)` -/
def P14567190654176028146.Spec : Prop :=
  ∀ n, P14567190654176028146.a n = A054124 n

/-- Found by the tactic `unfold_references`. -/
theorem P14567190654176028146.correct : P14567190654176028146.Spec := by
  intro n
  simp only [A054124, Nat.add_sub_cancel, A054124.P14567190654176028146.a, A054124.P15274337926297579620.a, A054123, A054123.P7607186991573715611.a, A054125, A054125.P1991655135877599388.a, A052509, A052509.P13934039839570527043.a, A052553, A052553.P6824603088273532891.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054124

/-! ## A054124.P6554606708232616681

`gcd(A058393(n), A073423(n))`
-/

namespace A054124.P6554606708232616681
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A058393 n) (A073423 n)

end

end A054124.P6554606708232616681

namespace A054124

/-- `gcd(A058393(n), A073423(n))` -/
def P6554606708232616681.Spec : Prop :=
  ∀ n, (P6554606708232616681.a n : ℤ) = A054124 n

end A054124

/-! ## A054124.P1582157966062374069

`A054123(row(n)-2*col(n)+n)`
-/

namespace A054124.P1582157966062374069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A054124.P1582157966062374069

namespace A054124

/-- `A054123(row(n)-2*col(n)+n)` -/
def P1582157966062374069.Spec : Prop :=
  ∀ n, P1582157966062374069.a n = A054124 n

end A054124

/-! ## A054124.P9103908202793394193

`A028310(A058393(n))`
-/

namespace A054124.P9103908202793394193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A058393 n).toNat

end

end A054124.P9103908202793394193

namespace A054124

/-- `A028310(A058393(n))` -/
def P9103908202793394193.Spec : Prop :=
  ∀ n, P9103908202793394193.a n = A054124 n

end A054124

/-!
# A054125: Sum of the arrays in A054123 and A054124.

The programs for A054125, the canonical program `A054125.P1991655135877599388` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054125 has offset 0).

The definition of A054125 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054125.P1991655135877599388

`A054124(n)+A054123(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A054125

/-- `A054124(n)+A054123(n)` -/
def P1991655135877599388.Spec : Prop :=
  ∀ n, P1991655135877599388.a n = A054125 n

theorem P1991655135877599388.correct : P1991655135877599388.Spec := by
  intro n
  simp only [A054125]

end A054125

/-! ## A054125.P1703855033903915132

`A054124(n)+A052509(A083920(n))`
-/

namespace A054125.P1703855033903915132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 n + A052509 (A083920 n).toNat

end

end A054125.P1703855033903915132

namespace A054125

/-- `A054124(n)+A052509(A083920(n))` -/
def P1703855033903915132.Spec : Prop :=
  ∀ n, P1703855033903915132.a n = A054125 n

end A054125

/-! ## A054125.P2044603452742241714

`A054124(n)+A052509(A271439(n))`
-/

namespace A054125.P2044603452742241714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 n + A052509 (A271439 n).toNat

end

end A054125.P2044603452742241714

namespace A054125

/-- `A054124(n)+A052509(A271439(n))` -/
def P2044603452742241714.Spec : Prop :=
  ∀ n, P2044603452742241714.a n = A054125 n

end A054125

/-! ## A054125.P9725899735396032310

`A054123(n)+A054123(A061579(n))`
-/

namespace A054125.P9725899735396032310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 n + A054123 (A061579 n).toNat

end

end A054125.P9725899735396032310

namespace A054125

/-- `A054123(n)+A054123(A061579(n))` -/
def P9725899735396032310.Spec : Prop :=
  ∀ n, P9725899735396032310.a n = A054125 n

end A054125

/-! ## A054125.P18213456705331979337

`A054124(n)+A054124(A061579(n))`
-/

namespace A054125.P18213456705331979337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 n + A054124 (A061579 n).toNat

end

end A054125.P18213456705331979337

namespace A054125

/-- `A054124(n)+A054124(A061579(n))` -/
def P18213456705331979337.Spec : Prop :=
  ∀ n, P18213456705331979337.a n = A054125 n

end A054125

/-! ## A054125.P16545549279640695781

`A054124(n)+A054124(A114327(n)+n)`
-/

namespace A054125.P16545549279640695781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 n + A054124 (A114327 n + (n : ℤ)).toNat

end

end A054125.P16545549279640695781

namespace A054125

/-- `A054124(n)+A054124(A114327(n)+n)` -/
def P16545549279640695781.Spec : Prop :=
  ∀ n, P16545549279640695781.a n = A054125 n

end A054125

/-! ## A054125.P17244030712821953981

`A054123(A038722(n+2))+A054123(n)`
-/

namespace A054125.P17244030712821953981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 (A038722 (n + 2)).toNat + A054123 n

end

end A054125.P17244030712821953981

namespace A054125

/-- `A054123(A038722(n+2))+A054123(n)` -/
def P17244030712821953981.Spec : Prop :=
  ∀ n, P17244030712821953981.a n = A054125 n

end A054125

/-! ## A054125.P15090967988579521659

`A054124(A038722(n+2))+A054124(n)`
-/

namespace A054125.P15090967988579521659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 (A038722 (n + 2)).toNat + A054124 n

end

end A054125.P15090967988579521659

namespace A054125

/-- `A054124(A038722(n+2))+A054124(n)` -/
def P15090967988579521659.Spec : Prop :=
  ∀ n, P15090967988579521659.a n = A054125 n

end A054125

/-! ## A054125.P4262535367720253902

`A054124(n)+A054124(A278818(n)-1)`
-/

namespace A054125.P4262535367720253902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 n + A054124 (A278818 n - 1).toNat

end

end A054125.P4262535367720253902

namespace A054125

/-- `A054124(n)+A054124(A278818(n)-1)` -/
def P4262535367720253902.Spec : Prop :=
  ∀ n, P4262535367720253902.a n = A054125 n

end A054125

/-! ## A054125.P4639896722842127460

`A054124(A278818(n+1))+A054124(n)`
-/

namespace A054125.P4639896722842127460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 (A278818 (n + 1)).toNat + A054124 n

end

end A054125.P4639896722842127460

namespace A054125

/-- `A054124(A278818(n+1))+A054124(n)` -/
def P4639896722842127460.Spec : Prop :=
  ∀ n, P4639896722842127460.a n = A054125 n

end A054125

/-! ## A054125.P15959426357342155578

`A054123(n)+A028310(A058393(n))`
-/

namespace A054125.P15959426357342155578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 n + A028310 (A058393 n).toNat

end

end A054125.P15959426357342155578

namespace A054125

/-- `A054123(n)+A028310(A058393(n))` -/
def P15959426357342155578.Spec : Prop :=
  ∀ n, P15959426357342155578.a n = A054125 n

end A054125

/-!
# A054126: Odd-index Fibonacci row-sum array: T(n,k)=U(2n+1,n+1+k), 0<=k<=n, n >= 0, U the array in A054125.

The programs for A054126, the canonical program `A054126.P2823996619552205196` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054126 has offset 0).

The definition of A054126 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054126.P2823996619552205196

`A131250(n)+Δ[A089633(n)]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A054126

/-- `A131250(n)+Δ[A089633(n)]` -/
def P2823996619552205196.Spec : Prop :=
  ∀ n, P2823996619552205196.a n = A054126 n

theorem P2823996619552205196.correct : P2823996619552205196.Spec := by
  intro n
  simp only [A054126]

end A054126

/-! ## A054126.P10571475272543371989

`A155038(n+1)+A131250(n)`
-/

namespace A054126.P10571475272543371989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155038 (n + 1) + A131250 n

end

end A054126.P10571475272543371989

namespace A054126

/-- `A155038(n+1)+A131250(n)` -/
def P10571475272543371989.Spec : Prop :=
  ∀ n, P10571475272543371989.a n = A054126 n

end A054126

/-! ## A054126.P16723592192553093678

`A131250(n)+A011782(A025581(n))`
-/

namespace A054126.P16723592192553093678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131250 n + A011782 (A025581 n).toNat

end

end A054126.P16723592192553093678

namespace A054126

/-- `A131250(n)+A011782(A025581(n))` -/
def P16723592192553093678.Spec : Prop :=
  ∀ n, P16723592192553093678.a n = A054126 n

end A054126

/-! ## A054126.P4513400015072570956

`A097750(A061579(n))+Δ[A089633(n)]`
-/

namespace A054126.P4513400015072570956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097750 (A061579 n).toNat + (f1 (n + 1) - f1 n)

end

end A054126.P4513400015072570956

namespace A054126

/-- `A097750(A061579(n))+Δ[A089633(n)]` -/
def P4513400015072570956.Spec : Prop :=
  ∀ n, P4513400015072570956.a n = A054126 n

end A054126

/-! ## A054126.P8583498676584851211

`A155038(n+1)+A097750(A061579(n))`
-/

namespace A054126.P8583498676584851211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155038 (n + 1) + A097750 (A061579 n).toNat

end

end A054126.P8583498676584851211

namespace A054126

/-- `A155038(n+1)+A097750(A061579(n))` -/
def P8583498676584851211.Spec : Prop :=
  ∀ n, P8583498676584851211.a n = A054126 n

end A054126

/-! ## A054126.P15773073927457963648

`A097750(A061579(n))+A011782(A025581(n))`
-/

namespace A054126.P15773073927457963648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097750 (A061579 n).toNat + A011782 (A025581 n).toNat

end

end A054126.P15773073927457963648

namespace A054126

/-- `A097750(A061579(n))+A011782(A025581(n))` -/
def P15773073927457963648.Spec : Prop :=
  ∀ n, P15773073927457963648.a n = A054126 n

end A054126

/-! ## A054126.P7546207943045814589

`A131250(n)+A000010(A130321(n))`
-/

namespace A054126.P7546207943045814589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131250 n + A000010 (A130321 n).toNat

end

end A054126.P7546207943045814589

namespace A054126

/-- `A131250(n)+A000010(A130321(n))` -/
def P7546207943045814589.Spec : Prop :=
  ∀ n, P7546207943045814589.a n = A054126 n

end A054126

/-! ## A054126.P11027902433714597430

`A097750(A061579(n))+A000010(A130321(n))`
-/

namespace A054126.P11027902433714597430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097750 (A061579 n).toNat + A000010 (A130321 n).toNat

end

end A054126.P11027902433714597430

namespace A054126

/-- `A097750(A061579(n))+A000010(A130321(n))` -/
def P11027902433714597430.Spec : Prop :=
  ∀ n, P11027902433714597430.a n = A054126 n

end A054126

/-!
# A054127: a(1) = 2; a(n) = 9*2^(n-2) - n - 2, n>1.

The programs for A054127, the canonical program `A054127.P12973714474267265314` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054127 has offset 1).

The definition of A054127 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054127.P12973714474267265314

`ogf((2-3x+3x^2-x^3)/(1-4x+5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054127

/-- `ogf((2-3x+3x^2-x^3)/(1-4x+5x^2-2x^3))` -/
def P12973714474267265314.Spec : Prop :=
  ∀ n, P12973714474267265314.a n = A054127 (n + 1)

theorem P12973714474267265314.correct : P12973714474267265314.Spec := by
  intro n
  simp only [A054127, Nat.add_sub_cancel]

end A054127

/-! ## A054127.P14914991675935009022

`A054126(C(n+2, 2)+1)`
-/

namespace A054127.P14914991675935009022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054126 (Nat.choose (n + 2) 2 + 1)

end

end A054127.P14914991675935009022

namespace A054127

/-- `A054126(C(n+2, 2)+1)` -/
def P14914991675935009022.Spec : Prop :=
  ∀ n, P14914991675935009022.a n = A054127 (n + 1)

end A054127

/-! ## A054127.P11854825567097050503

`∑[ogf((2-3x+3x^2-x^3)/(1-3x+2x^2))]`
-/

namespace A054127.P11854825567097050503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, 3, -1] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054127.P11854825567097050503

namespace A054127

/-- `∑[ogf((2-3x+3x^2-x^3)/(1-3x+2x^2))]` -/
def P11854825567097050503.Spec : Prop :=
  ∀ n, P11854825567097050503.a n = A054127 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11854825567097050503.correct : P11854825567097050503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054127, Nat.add_sub_cancel, A054127.P11854825567097050503.f1, A054127.P11854825567097050503.a, A054127.P12973714474267265314.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -3, 3, -1] [1, -4, 5, -2] [1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -3, 3, -1] [1, -3, 2] [1] [1, -3, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A054127

/-! ## A054127.P16900241434953875861

`∑[2*a(n-1)+1]` with `a(0)=2, a(1)=3, a(2)=8`
-/

namespace A054127.P16900241434953875861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 8] fun n f1 =>
  2 * f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054127.P16900241434953875861

namespace A054127

/-- `∑[2*a(n-1)+1]` -/
def P16900241434953875861.Spec : Prop :=
  ∀ n, (P16900241434953875861.a n : ℤ) = A054127 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16900241434953875861.correct : P16900241434953875861.Spec := by
  sequence_tactic Tactics.keepers_merged [A054127] [A054127.P16900241434953875861.f1, A054127.P16900241434953875861.a, A054127.P12973714474267265314.a] []

end A054127

/-! ## A054127.P3783272442141484465

`∑[∑[2*a(n-1)]]` with `a(0)=2, a(1)=1, a(2)=5, a(3)=9`
-/

namespace A054127.P3783272442141484465
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 5, 9] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054127.P3783272442141484465

namespace A054127

/-- `∑[∑[2*a(n-1)]]` -/
def P3783272442141484465.Spec : Prop :=
  ∀ n, (P3783272442141484465.a n : ℤ) = A054127 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3783272442141484465.correct : P3783272442141484465.Spec := by
  sequence_tactic Tactics.offset_window_closers [A054127] [A054127.P3783272442141484465.f2, A054127.P3783272442141484465.f1, A054127.P3783272442141484465.a, A054127.P12973714474267265314.a] []

end A054127

/-! ## A054127.P16783483767856225789

`2*a(n-1)+1+n` with `a(0)=2, a(1)=5`
-/

namespace A054127.P16783483767856225789
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5] fun n a =>
  2 * a (n - 1) + 1 + n

end

end A054127.P16783483767856225789

namespace A054127

/-- `2*a(n-1)+1+n` -/
def P16783483767856225789.Spec : Prop :=
  ∀ n, (P16783483767856225789.a n : ℤ) = A054127 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16783483767856225789.correct : P16783483767856225789.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054127, Nat.add_sub_cancel, A054127.P16783483767856225789.a, A054127.P12973714474267265314.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054127

/-! ## A054127.P17783516652219630028

`ceil(9*2^(n-1)-(n+3))`
-/

namespace A054127.P17783516652219630028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈9 * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (n + 3 : ℚ)⌉

end

end A054127.P17783516652219630028

namespace A054127

/-- `ceil(9*2^(n-1)-(n+3))` -/
def P17783516652219630028.Spec : Prop :=
  ∀ n, P17783516652219630028.a n = A054127 (n + 1)

end A054127

/-! ## A054127.P13382666401029917305

`2*a(n-1)-xor(n, -1)` with `a(0)=2, a(1)=5`
-/

namespace A054127.P13382666401029917305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  2 * a (n - 1) - Int.xor (n : ℤ) (-1)

end

end A054127.P13382666401029917305

namespace A054127

/-- `2*a(n-1)-xor(n, -1)` -/
def P13382666401029917305.Spec : Prop :=
  ∀ n, P13382666401029917305.a n = A054127 (n + 1)

end A054127

/-! ## A054127.P105440044613329967

`∑[a(n-1)+a(n-1)+1]` with `a(0)=2, a(1)=3, a(2)=8`
-/

namespace A054127.P105440044613329967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 8] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054127.P105440044613329967

namespace A054127

/-- `∑[a(n-1)+a(n-1)+1]` -/
def P105440044613329967.Spec : Prop :=
  ∀ n, (P105440044613329967.a n : ℤ) = A054127 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P105440044613329967.correct : P105440044613329967.Spec := by
  sequence_tactic Tactics.keepers_merged [A054127] [A054127.P105440044613329967.f1, A054127.P105440044613329967.a, A054127.P12973714474267265314.a] []

end A054127

/-! ## A054127.P1158080994490115925

`a(n-1)+1+a(n-1)+n` with `a(0)=2, a(1)=5`
-/

namespace A054127.P1158080994490115925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 1) + 1 + (a (n - 1) + n)

end

end A054127.P1158080994490115925

namespace A054127

/-- `a(n-1)+1+a(n-1)+n` -/
def P1158080994490115925.Spec : Prop :=
  ∀ n, (P1158080994490115925.a n : ℤ) = A054127 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1158080994490115925.correct : P1158080994490115925.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054127, Nat.add_sub_cancel, A054127.P1158080994490115925.a, A054127.P12973714474267265314.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054127

/-! ## A054127.P17149567358820928389

`1-floor(1/n-2*a(n-1)-n)` with `a(0)=2`
-/

namespace A054127.P17149567358820928389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  1 - ⌊1 / (n : ℚ) - (2 * a (n - 1) : ℚ) - (n : ℚ)⌋

end

end A054127.P17149567358820928389

namespace A054127

/-- `1-floor(1/n-2*a(n-1)-n)` -/
def P17149567358820928389.Spec : Prop :=
  ∀ n, P17149567358820928389.a n = A054127 (n + 1)

end A054127

/-! ## A054127.P6128691868231733600

`1-floor(1/n-a(n-1)-a(n-1)-n)` with `a(0)=2`
-/

namespace A054127.P6128691868231733600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  1 - ⌊1 / (n : ℚ) - (a (n - 1) : ℚ) - (a (n - 1) : ℚ) - (n : ℚ)⌋

end

end A054127.P6128691868231733600

namespace A054127

/-- `1-floor(1/n-a(n-1)-a(n-1)-n)` -/
def P6128691868231733600.Spec : Prop :=
  ∀ n, P6128691868231733600.a n = A054127 (n + 1)

end A054127

/-! ## A054127.P17553473784454297029

`∑[A052996(n)]+1`
-/

namespace A054127.P17553473784454297029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052996 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A054127.P17553473784454297029

namespace A054127

/-- `∑[A052996(n)]+1` -/
def P17553473784454297029.Spec : Prop :=
  ∀ n, P17553473784454297029.a n = A054127 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17553473784454297029.correct : P17553473784454297029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054127] [A054127.P17553473784454297029.f1, A054127.P17553473784454297029.a, A054127.P12973714474267265314.a] [A052996, A052996.P4414164472271338417.a]

end A054127

/-! ## A054127.P16396527829708284271

`A053209(n)+1-n`
-/

namespace A054127.P16396527829708284271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053209 n + (1 - (n : ℤ))

end

end A054127.P16396527829708284271

namespace A054127

/-- `A053209(n)+1-n` -/
def P16396527829708284271.Spec : Prop :=
  ∀ n, P16396527829708284271.a n = A054127 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16396527829708284271.correct : P16396527829708284271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054127, Nat.add_sub_cancel, A054127.P16396527829708284271.a, A054127.P12973714474267265314.a, A053209, A053209.P17662316802954712760.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -3, 3, -1] [1, -4, 5, -2] [1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A054127

/-! ## A054127.P13871295001924979436

`A116454(n+1)+2+n`
-/

namespace A054127.P13871295001924979436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116454 (n + 1) + 2 + (n : ℤ)

end

end A054127.P13871295001924979436

namespace A054127

/-- `A116454(n+1)+2+n` -/
def P13871295001924979436.Spec : Prop :=
  ∀ n, P13871295001924979436.a n = A054127 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13871295001924979436.correct : P13871295001924979436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054127] [A054127.P13871295001924979436.a, A054127.P12973714474267265314.a] [A116454, A116454.P14948790028201453817.a]

end A054127

/-! ## A054127.P9771947658259338391

`A116453(n+1)-(n+3)`
-/

namespace A054127.P9771947658259338391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116453 (n + 1) - (n + 3 : ℤ)

end

end A054127.P9771947658259338391

namespace A054127

/-- `A116453(n+1)-(n+3)` -/
def P9771947658259338391.Spec : Prop :=
  ∀ n, P9771947658259338391.a n = A054127 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9771947658259338391.correct : P9771947658259338391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054127] [A054127.P9771947658259338391.a, A054127.P12973714474267265314.a] [A116453, A116453.P3053292650856063320.a]

end A054127

/-! ## A054127.P1486371651923161857

`A402062(2*n)-(n-1)`
-/

namespace A054127.P1486371651923161857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402062 (2 * n) - ((n : ℤ) - 1)

end

end A054127.P1486371651923161857

namespace A054127

/-- `A402062(2*n)-(n-1)` -/
def P1486371651923161857.Spec : Prop :=
  ∀ n, P1486371651923161857.a n = A054127 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1486371651923161857.correct : P1486371651923161857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054127] [A054127.P1486371651923161857.a, A054127.P12973714474267265314.a] [A402062, A402062.P8818315172926567454.a]

end A054127

/-! ## A054127.P16350429078852343281

`A247283(Δ[n²])-(n+3)`
-/

namespace A054127.P16350429078852343281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247283 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n + 3 : ℤ)

end

end A054127.P16350429078852343281

namespace A054127

/-- `A247283(Δ[n²])-(n+3)` -/
def P16350429078852343281.Spec : Prop :=
  ∀ n, P16350429078852343281.a n = A054127 (n + 1)

end A054127

/-! ## A054127.P14924234359379022144

`A335927(n+1)+∑[n+1]`
-/

namespace A054127.P14924234359379022144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335927 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A054127.P14924234359379022144

namespace A054127

/-- `A335927(n+1)+∑[n+1]` -/
def P14924234359379022144.Spec : Prop :=
  ∀ n, P14924234359379022144.a n = A054127 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14924234359379022144.correct : P14924234359379022144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054127] [A054127.P14924234359379022144.f1, A054127.P14924234359379022144.a, A054127.P12973714474267265314.a] [A335927, A335927.P8211081361943586252.a]

end A054127

/-! ## A054127.P4198556948014853775

`A077802(n)+A003945(n)`
-/

namespace A054127.P4198556948014853775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077802 n + A003945 n

end

end A054127.P4198556948014853775

namespace A054127

/-- `A077802(n)+A003945(n)` -/
def P4198556948014853775.Spec : Prop :=
  ∀ n, P4198556948014853775.a n = A054127 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4198556948014853775.correct : P4198556948014853775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054127, Nat.add_sub_cancel, A054127.P4198556948014853775.a, A054127.P12973714474267265314.a, A003945, A003945.P12788170286662564492.a, A077802, A077802.P10514780311267771554.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -3, 3, -1] [1, -4, 5, -2] [1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -2] [1, -2, 1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A054127

/-!
# A054128: T(n,2), array T as in A054126.

The programs for A054128, the canonical program `A054128.P16084728482185443017` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054128 has offset 2).

The definition of A054128 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054128.P16055549469496367426

`C(n+3, 3)+2*a(n-1)` with `a(0)=2, a(1)=7`
-/

namespace A054128.P16055549469496367426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 7] fun n a =>
  Nat.choose (n + 3) 3 + 2 * a (n - 1)

end

end A054128.P16055549469496367426

namespace A054128

/-- `C(n+3, 3)+2*a(n-1)` -/
def P16055549469496367426.Spec : Prop :=
  ∀ n, (P16055549469496367426.a n : ℤ) = A054128 (n + 2)

end A054128

/-! ## A054128.P16084728482185443017

`∑[∑[n+1]]+2*a(n-1)` with `a(0)=2, a(1)=7`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054128

/-- `∑[∑[n+1]]+2*a(n-1)` -/
def P16084728482185443017.Spec : Prop :=
  ∀ n, (P16084728482185443017.a n : ℤ) = A054128 (n + 2)

theorem P16084728482185443017.correct : P16084728482185443017.Spec := by
  intro n
  simp only [A054128, Nat.add_sub_cancel]

end A054128

/-! ## A054128.P1533190263823784552

`2*a(n-1)-∑[∑[xor(n, -1)]]` with `a(0)=2, a(1)=7`
-/

namespace A054128.P1533190263823784552
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7] fun n a =>
  2 * a (n - 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054128.P1533190263823784552

namespace A054128

/-- `2*a(n-1)-∑[∑[xor(n, -1)]]` -/
def P1533190263823784552.Spec : Prop :=
  ∀ n, P1533190263823784552.a n = A054128 (n + 2)

end A054128

/-! ## A054128.P1119902114724785452

`a(n-1)+∑[∑[n+1]]+a(n-1)` with `a(0)=2, a(1)=7`
-/

namespace A054128.P1119902114724785452
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 7] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A054128.P1119902114724785452

namespace A054128

/-- `a(n-1)+∑[∑[n+1]]+a(n-1)` -/
def P1119902114724785452.Spec : Prop :=
  ∀ n, (P1119902114724785452.a n : ℤ) = A054128 (n + 2)

end A054128

/-! ## A054128.P7262696822788379839

`A011782(n)+A002663(n+4)`
-/

namespace A054128.P7262696822788379839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A002663 (n + 4)

end

end A054128.P7262696822788379839

namespace A054128

/-- `A011782(n)+A002663(n+4)` -/
def P7262696822788379839.Spec : Prop :=
  ∀ n, P7262696822788379839.a n = A054128 (n + 2)

end A054128

/-! ## A054128.P9516850718836388341

`∑[A054136(n+2)]-A131577(n)`
-/

namespace A054128.P9516850718836388341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054136 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A131577 n

end

end A054128.P9516850718836388341

namespace A054128

/-- `∑[A054136(n+2)]-A131577(n)` -/
def P9516850718836388341.Spec : Prop :=
  ∀ n, P9516850718836388341.a n = A054128 (n + 2)

end A054128

/-! ## A054128.P5295616605965299654

`A054126(A000124(n+2)+1)`
-/

namespace A054128.P5295616605965299654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054126 (A000124 (n + 2) + 1).toNat

end

end A054128.P5295616605965299654

namespace A054128

/-- `A054126(A000124(n+2)+1)` -/
def P5295616605965299654.Spec : Prop :=
  ∀ n, P5295616605965299654.a n = A054128 (n + 2)

end A054128

/-! ## A054128.P14118233867837336713

`A054125(A268581(n+1))`
-/

namespace A054128.P14118233867837336713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054125 (A268581 (n + 1)).toNat

end

end A054128.P14118233867837336713

namespace A054128

/-- `A054125(A268581(n+1))` -/
def P14118233867837336713.Spec : Prop :=
  ∀ n, P14118233867837336713.a n = A054128 (n + 2)

end A054128

/-!
# A054129: T(n,3), array T as in A054126.

The programs for A054129, the canonical program `A054129.P938801220062392278` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054129 has offset 3).

The definition of A054129 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054129.P938801220062392278

`A035038(6+n)+A011782(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054129

/-- `A035038(6+n)+A011782(n)` -/
def P938801220062392278.Spec : Prop :=
  ∀ n, P938801220062392278.a n = A054129 (n + 3)

theorem P938801220062392278.correct : P938801220062392278.Spec := by
  intro n
  simp only [A054129, Nat.add_sub_cancel]

end A054129

/-! ## A054129.P16238843372349255425

`∑[A054137(3+n)]-A131577(n)`
-/

namespace A054129.P16238843372349255425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054137 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A131577 n

end

end A054129.P16238843372349255425

namespace A054129

/-- `∑[A054137(3+n)]-A131577(n)` -/
def P16238843372349255425.Spec : Prop :=
  ∀ n, P16238843372349255425.a n = A054129 (n + 3)

end A054129

/-! ## A054129.P1949615090334830354

`∑[A054137(n+3)-A166444(n)]`
-/

namespace A054129.P1949615090334830354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054137 (n + 3) - A166444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054129.P1949615090334830354

namespace A054129

/-- `∑[A054137(n+3)-A166444(n)]` -/
def P1949615090334830354.Spec : Prop :=
  ∀ n, P1949615090334830354.a n = A054129 (n + 3)

end A054129

/-! ## A054129.P3465322994108224441

`A011782(n)+∑[A002664(n+5)]`
-/

namespace A054129.P3465322994108224441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002664 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054129.P3465322994108224441

namespace A054129

/-- `A011782(n)+∑[A002664(n+5)]` -/
def P3465322994108224441.Spec : Prop :=
  ∀ n, P3465322994108224441.a n = A054129 (n + 3)

end A054129

/-! ## A054129.P3126059866629012063

`A011782(n)+Δ[A035039(n+6)]`
-/

namespace A054129.P3126059866629012063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035039 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + (f1 (n + 1) - f1 n)

end

end A054129.P3126059866629012063

namespace A054129

/-- `A011782(n)+Δ[A035039(n+6)]` -/
def P3126059866629012063.Spec : Prop :=
  ∀ n, P3126059866629012063.a n = A054129 (n + 3)

end A054129

/-! ## A054129.P15098383129408891670

`A054126(A167614(n+2))`
-/

namespace A054129.P15098383129408891670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054126 (A167614 (n + 2)).toNat

end

end A054129.P15098383129408891670

namespace A054129

/-- `A054126(A167614(n+2))` -/
def P15098383129408891670.Spec : Prop :=
  ∀ n, P15098383129408891670.a n = A054129 (n + 3)

end A054129

/-!
# A054130: T(n,4), array T as in A054126.

The programs for A054130, the canonical program `A054130.P4788594469869584791` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054130 has offset 4).

The definition of A054130 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054130.P4788594469869584791

`ogf((2-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9)/(1-10x+44x^2-112x^3+182x^4-196x^5+140x^6-64x^7+17x^8-2x^9))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054130

/-- `ogf((2-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9)/(1-10x+44x^2-112x^3+182x^4-196x^5+140x^6-64x^7+17x^8-2x^9))` -/
def P4788594469869584791.Spec : Prop :=
  ∀ n, P4788594469869584791.a n = A054130 (n + 4)

theorem P4788594469869584791.correct : P4788594469869584791.Spec := by
  intro n
  simp only [A054130, Nat.add_sub_cancel]

end A054130

/-! ## A054130.P4016014022187870712

`∑[A054138(n+4)]-A131577(n)`
-/

namespace A054130.P4016014022187870712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054138 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A131577 n

end

end A054130.P4016014022187870712

namespace A054130

/-- `∑[A054138(n+4)]-A131577(n)` -/
def P4016014022187870712.Spec : Prop :=
  ∀ n, P4016014022187870712.a n = A054130 (n + 4)

end A054130

/-! ## A054130.P586026209142630957

`∑[A054138(n+4)-A166444(n)]`
-/

namespace A054130.P586026209142630957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054138 (n + 4) - A166444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054130.P586026209142630957

namespace A054130

/-- `∑[A054138(n+4)-A166444(n)]` -/
def P586026209142630957.Spec : Prop :=
  ∀ n, P586026209142630957.a n = A054130 (n + 4)

end A054130

/-! ## A054130.P12533457202866750369

`A011782(n)+∑[A035039(n+7)]`
-/

namespace A054130.P12533457202866750369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035039 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054130.P12533457202866750369

namespace A054130

/-- `A011782(n)+∑[A035039(n+7)]` -/
def P12533457202866750369.Spec : Prop :=
  ∀ n, P12533457202866750369.a n = A054130 (n + 4)

end A054130

/-! ## A054130.P7475552222143123048

`∑[A054138(n+4)]-Δ[A011782(n)]`
-/

namespace A054130.P7475552222143123048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054138 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (f2 (n + 1) - f2 n)

end

end A054130.P7475552222143123048

namespace A054130

/-- `∑[A054138(n+4)]-Δ[A011782(n)]` -/
def P7475552222143123048.Spec : Prop :=
  ∀ n, P7475552222143123048.a n = A054130 (n + 4)

end A054130

/-! ## A054130.P3579237233437993005

`∑[A054138(n+4)]-A034008(n+1)`
-/

namespace A054130.P3579237233437993005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054138 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A034008 (n + 1)

end

end A054130.P3579237233437993005

namespace A054130

/-- `∑[A054138(n+4)]-A034008(n+1)` -/
def P3579237233437993005.Spec : Prop :=
  ∀ n, P3579237233437993005.a n = A054130 (n + 4)

end A054130

/-! ## A054130.P1379920333757327434

`A055248(A167614(n+7)+5)+A011782(n)`
-/

namespace A054130.P1379920333757327434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 (A167614 (n + 7) + 5).toNat + A011782 n

end

end A054130.P1379920333757327434

namespace A054130

/-- `A055248(A167614(n+7)+5)+A011782(n)` -/
def P1379920333757327434.Spec : Prop :=
  ∀ n, P1379920333757327434.a n = A054130 (n + 4)

end A054130

/-!
# A054131: T(2n,n), array T as in A054126.

The programs for A054131, the canonical program `A054131.P5901265367012074990` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054131 has offset 0).

The definition of A054131 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A052509, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A054131.P5901265367012074990

`A052509(C(4*n+1, 2)+3*n+1)+A052509(C(4*n+1, 2)+n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A054131

/-- `A052509(C(4*n+1, 2)+3*n+1)+A052509(C(4*n+1, 2)+n)` -/
def P5901265367012074990.Spec : Prop :=
  ∀ n, P5901265367012074990.a n = A054131 n

theorem P5901265367012074990.correct : P5901265367012074990.Spec := by
  intro n
  simp only [A054131]

end A054131

/-! ## A054131.P1238423768442657596

`A066380(n)+ceil(2^(n-1))`
-/

namespace A054131.P1238423768442657596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066380 n + ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A054131.P1238423768442657596

namespace A054131

/-- `A066380(n)+ceil(2^(n-1))` -/
def P1238423768442657596.Spec : Prop :=
  ∀ n, P1238423768442657596.a n = A054131 n

end A054131

/-! ## A054131.P5259875422461421826

`A054126(∑[4*n])`
-/

namespace A054131.P5259875422461421826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054126 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054131.P5259875422461421826

namespace A054131

/-- `A054126(∑[4*n])` -/
def P5259875422461421826.Spec : Prop :=
  ∀ n, P5259875422461421826.a n = A054131 n

end A054131

/-! ## A054131.P254967986421002827

`A011782(n)+A008949(A062725(n))`
-/

namespace A054131.P254967986421002827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A008949 (A062725 n).toNat

end

end A054131.P254967986421002827

namespace A054131

/-- `A011782(n)+A008949(A062725(n))` -/
def P254967986421002827.Spec : Prop :=
  ∀ n, P254967986421002827.a n = A054131 n

end A054131

/-! ## A054131.P738861970625091162

`A054125(A194268(n))`
-/

namespace A054131.P738861970625091162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054125 (A194268 n).toNat

end

end A054131.P738861970625091162

namespace A054131

/-- `A054125(A194268(n))` -/
def P738861970625091162.Spec : Prop :=
  ∀ n, P738861970625091162.a n = A054131 n

end A054131

/-!
# A054132: T(2n+1,n), array T as in A054126.

The programs for A054132, the canonical program `A054132.P12572225210249363547` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054132 has offset 0).

The definition of A054132 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054132.P12572225210249363547

`2^n+∑{#}[n+1, C(3*n+1, #)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054132

/-- `2^n+∑{#}[n+1, C(3*n+1, #)]` -/
def P12572225210249363547.Spec : Prop :=
  ∀ n, (P12572225210249363547.a n : ℤ) = A054132 n

theorem P12572225210249363547.correct : P12572225210249363547.Spec := by
  intro n
  simp only [A054132]

end A054132

/-! ## A054132.P17102867781845295124

`A386006(n+1)+A000079(n)`
-/

namespace A054132.P17102867781845295124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386006 (n + 1) + A000079 n

end

end A054132.P17102867781845295124

namespace A054132

/-- `A386006(n+1)+A000079(n)` -/
def P17102867781845295124.Spec : Prop :=
  ∀ n, P17102867781845295124.a n = A054132 n

end A054132

/-! ## A054132.P4518464713943907966

`A054139(n+1)-A160906(n)`
-/

namespace A054132.P4518464713943907966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054139 (n + 1) - A160906 n

end

end A054132.P4518464713943907966

namespace A054132

/-- `A054139(n+1)-A160906(n)` -/
def P4518464713943907966.Spec : Prop :=
  ∀ n, P4518464713943907966.a n = A054132 n

end A054132

/-! ## A054132.P9316813640437296343

`A054126(n+Δ[n²]*(n+1))`
-/

namespace A054132.P9316813640437296343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054126 ((n : ℤ) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * (n + 1 : ℤ)).toNat

end

end A054132.P9316813640437296343

namespace A054132

/-- `A054126(n+Δ[n²]*(n+1))` -/
def P9316813640437296343.Spec : Prop :=
  ∀ n, P9316813640437296343.a n = A054132 n

end A054132

/-! ## A054132.P11111897368218971800

`A054125(A139274(n+1))`
-/

namespace A054132.P11111897368218971800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054125 (A139274 (n + 1)).toNat

end

end A054132.P11111897368218971800

namespace A054132

/-- `A054125(A139274(n+1))` -/
def P11111897368218971800.Spec : Prop :=
  ∀ n, P11111897368218971800.a n = A054132 n

end A054132

/-!
# A054133: T(2n-1,n) where T is the array in A054126.

The programs for A054133, the canonical program `A054133.P7796296030952801055` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054133 has offset 1).

The definition of A054133 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 122 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054133.P7796296030952801055

`A387007(n)+A011782(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054133

/-- `A387007(n)+A011782(n)` -/
def P7796296030952801055.Spec : Prop :=
  ∀ n, P7796296030952801055.a n = A054133 (n + 1)

theorem P7796296030952801055.correct : P7796296030952801055.Spec := by
  intro n
  simp only [A054133, Nat.add_sub_cancel]

end A054133

/-! ## A054133.P6958156511441449407

`A054126(2*(1+n)²)`
-/

namespace A054133.P6958156511441449407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054126 (2 * (1 + n) ^ 2)

end

end A054133.P6958156511441449407

namespace A054133

/-- `A054126(2*(1+n)²)` -/
def P6958156511441449407.Spec : Prop :=
  ∀ n, P6958156511441449407.a n = A054133 (n + 1)

end A054133

/-! ## A054133.P4466163019711434022

`A054125((n+1)*(8*n+9))`
-/

namespace A054133.P4466163019711434022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054125 ((n + 1) * (8 * n + 9))

end

end A054133.P4466163019711434022

namespace A054133

/-- `A054125((n+1)*(8*n+9))` -/
def P4466163019711434022.Spec : Prop :=
  ∀ n, P4466163019711434022.a n = A054133 (n + 1)

end A054133

/-! ## A054133.P8984566149506220077

`A387007(n)+A032742(A000079(n))`
-/

namespace A054133.P8984566149506220077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387007 n + A032742 (A000079 n).toNat

end

end A054133.P8984566149506220077

namespace A054133

/-- `A387007(n)+A032742(A000079(n))` -/
def P8984566149506220077.Spec : Prop :=
  ∀ n, P8984566149506220077.a n = A054133 (n + 1)

end A054133

/-!
# A054135: a(n) = T(n,1), array T as in A054134.

The programs for A054135, the canonical program `A054135.P16289248508672803890` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054135 has offset 1).

The definition of A054135 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054135.P9389140335770448326

`ogf((2-2x+x^2)/(1-3x+2x^2))`
-/

namespace A054135.P9389140335770448326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2, 1] [1, -3, 2] n

end

end A054135.P9389140335770448326

namespace A054135

/-- `ogf((2-2x+x^2)/(1-3x+2x^2))` -/
def P9389140335770448326.Spec : Prop :=
  ∀ n, P9389140335770448326.a n = A054135 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9389140335770448326.correct : P9389140335770448326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054135, Nat.add_sub_cancel, A054135.P9389140335770448326.a, A054135.P16289248508672803890.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054135

/-! ## A054135.P16289248508672803890

`3*a(n-1)-2*a(n-2)` with `a(0)=2, a(1)=4, a(2)=9`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054135

/-- `3*a(n-1)-2*a(n-2)` -/
def P16289248508672803890.Spec : Prop :=
  ∀ n, P16289248508672803890.a n = A054135 (n + 1)

theorem P16289248508672803890.correct : P16289248508672803890.Spec := by
  intro n
  simp only [A054135, Nat.add_sub_cancel]

end A054135

/-! ## A054135.P4272655389797775475

`ceil(∑[2^(n-2)*5])`
-/

namespace A054135.P4272655389797775475
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A054135.P4272655389797775475

namespace A054135

/-- `ceil(∑[2^(n-2)*5])` -/
def P4272655389797775475.Spec : Prop :=
  ∀ n, P4272655389797775475.a n = A054135 (n + 1)

end A054135

/-! ## A054135.P15556059252959830487

`record[4*T(n-1,k)+3]` with `a(0)=2, a(1)=4, a(2)=9`
-/

namespace A054135.P15556059252959830487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 9] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054135.P15556059252959830487

namespace A054135

/-- `record[4*T(n-1,k)+3]` -/
def P15556059252959830487.Spec : Prop :=
  ∀ n, (P15556059252959830487.a n : ℤ) = A054135 (n + 1)

end A054135

/-! ## A054135.P4220249552535785505

`1+2*a(n-1)` with `a(0)=2, a(1)=4`
-/

namespace A054135.P4220249552535785505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  1 + 2 * a (n - 1)

end

end A054135.P4220249552535785505

namespace A054135

/-- `1+2*a(n-1)` -/
def P4220249552535785505.Spec : Prop :=
  ∀ n, (P4220249552535785505.a n : ℤ) = A054135 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4220249552535785505.correct : P4220249552535785505.Spec := by
  sequence_tactic Tactics.keepers_merged [A054135] [A054135.P4220249552535785505.a, A054135.P16289248508672803890.a] []

end A054135

/-! ## A054135.P15556498911548174249

`or(1, 2*a(n-1))` with `a(0)=2, a(1)=4`
-/

namespace A054135.P15556498911548174249
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  Nat.lor 1 (2 * a (n - 1))

end

end A054135.P15556498911548174249

namespace A054135

/-- `or(1, 2*a(n-1))` -/
def P15556498911548174249.Spec : Prop :=
  ∀ n, (P15556498911548174249.a n : ℤ) = A054135 (n + 1)

end A054135

/-! ## A054135.P17293460988920756069

`xor(1, 2*a(n-1))` with `a(0)=2, a(1)=4`
-/

namespace A054135.P17293460988920756069
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  Nat.xor 1 (2 * a (n - 1))

end

end A054135.P17293460988920756069

namespace A054135

/-- `xor(1, 2*a(n-1))` -/
def P17293460988920756069.Spec : Prop :=
  ∀ n, (P17293460988920756069.a n : ℤ) = A054135 (n + 1)

end A054135

/-! ## A054135.P3509342678342915289

`∑[2*a(n-1)]` with `a(0)=2, a(1)=2, a(2)=5`
-/

namespace A054135.P3509342678342915289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 5] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054135.P3509342678342915289

namespace A054135

/-- `∑[2*a(n-1)]` -/
def P3509342678342915289.Spec : Prop :=
  ∀ n, (P3509342678342915289.a n : ℤ) = A054135 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3509342678342915289.correct : P3509342678342915289.Spec := by
  sequence_tactic Tactics.keepers_merged [A054135] [A054135.P3509342678342915289.f1, A054135.P3509342678342915289.a, A054135.P16289248508672803890.a] []

end A054135

/-! ## A054135.P15473902879327714029

`or(3, lcm(2, a(n-1)))` with `a(0)=2, a(1)=4, a(2)=9`
-/

namespace A054135.P15473902879327714029
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 9] fun n a =>
  Nat.lor 3 (Nat.lcm 2 (a (n - 1)))

end

end A054135.P15473902879327714029

namespace A054135

/-- `or(3, lcm(2, a(n-1)))` -/
def P15473902879327714029.Spec : Prop :=
  ∀ n, (P15473902879327714029.a n : ℤ) = A054135 (n + 1)

end A054135

/-! ## A054135.P15437405468396092926

`3-2*(1-a(n-1))` with `a(0)=2, a(1)=4`
-/

namespace A054135.P15437405468396092926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  3 - 2 * (1 - a (n - 1))

end

end A054135.P15437405468396092926

namespace A054135

/-- `3-2*(1-a(n-1))` -/
def P15437405468396092926.Spec : Prop :=
  ∀ n, P15437405468396092926.a n = A054135 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15437405468396092926.correct : P15437405468396092926.Spec := by
  sequence_tactic Tactics.keepers_merged [A054135] [A054135.P15437405468396092926.a, A054135.P16289248508672803890.a] []

end A054135

/-! ## A054135.P13562535805721417784

`a(n-1)+1+a(n-1)` with `a(0)=2, a(1)=4`
-/

namespace A054135.P13562535805721417784
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (n - 1) + (1 + a (n - 1))

end

end A054135.P13562535805721417784

namespace A054135

/-- `a(n-1)+1+a(n-1)` -/
def P13562535805721417784.Spec : Prop :=
  ∀ n, (P13562535805721417784.a n : ℤ) = A054135 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13562535805721417784.correct : P13562535805721417784.Spec := by
  sequence_tactic Tactics.keepers_merged [A054135] [A054135.P13562535805721417784.a, A054135.P16289248508672803890.a] []

end A054135

/-! ## A054135.P8844416200878931271

`1-a(n-1)/(1/2-1)` with `a(0)=2, a(1)=4`
-/

namespace A054135.P8844416200878931271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 4] fun n a =>
  1 - a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A054135.P8844416200878931271

namespace A054135

/-- `1-a(n-1)/(1/2-1)` -/
def P8844416200878931271.Spec : Prop :=
  ∀ n, P8844416200878931271.a n = (A054135 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8844416200878931271.correct : P8844416200878931271.Spec := by
  sequence_tactic Tactics.offset_window_closers [A054135] [A054135.P8844416200878931271.a, A054135.P16289248508672803890.a] []

end A054135

/-! ## A054135.P8141476546675019436

`2-floor(1-a(n-1)-a(n-1))` with `a(0)=2, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A054135.P8141476546675019436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  2 - (1 - a (n - 1) - a (n - 1))

end

end A054135.P8141476546675019436

namespace A054135

/-- `2-floor(1-a(n-1)-a(n-1))` -/
def P8141476546675019436.Spec : Prop :=
  ∀ n, P8141476546675019436.a n = A054135 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8141476546675019436.correct : P8141476546675019436.Spec := by
  sequence_tactic Tactics.keepers_merged [A054135] [A054135.P8141476546675019436.a, A054135.P16289248508672803890.a] []

end A054135

/-! ## A054135.P15920251213637016067

`2-((1-a(n-1))%a(n-1)-a(n-1))` with `a(0)=2, a(1)=4`
-/

namespace A054135.P15920251213637016067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  2 - (Int.tmod (1 - a (n - 1)) (a (n - 1)) - a (n - 1))

end

end A054135.P15920251213637016067

namespace A054135

/-- `2-((1-a(n-1))%a(n-1)-a(n-1))` -/
def P15920251213637016067.Spec : Prop :=
  ∀ n, P15920251213637016067.a n = A054135 (n + 1)

end A054135

/-! ## A054135.P851221758070402969

`∑[A084215(n)]+1`
-/

namespace A054135.P851221758070402969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A054135.P851221758070402969

namespace A054135

/-- `∑[A084215(n)]+1` -/
def P851221758070402969.Spec : Prop :=
  ∀ n, P851221758070402969.a n = A054135 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P851221758070402969.correct : P851221758070402969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054135] [A054135.P851221758070402969.f1, A054135.P851221758070402969.a, A054135.P16289248508672803890.a] [A084215, A084215.P17935689327445096835.a]

end A054135

/-! ## A054135.P6205286826954254458

`A131051(n+1)+1`
-/

namespace A054135.P6205286826954254458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131051 (n + 1) + 1

end

end A054135.P6205286826954254458

namespace A054135

/-- `A131051(n+1)+1` -/
def P6205286826954254458.Spec : Prop :=
  ∀ n, P6205286826954254458.a n = A054135 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6205286826954254458.correct : P6205286826954254458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054135] [A054135.P6205286826954254458.a, A054135.P16289248508672803890.a] [A131051, A131051.P13950999472243714415.a]

end A054135

/-! ## A054135.P2991342196012042550

`A257113(n+2)-1`
-/

namespace A054135.P2991342196012042550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257113 (n + 2) - 1

end

end A054135.P2991342196012042550

namespace A054135

/-- `A257113(n+2)-1` -/
def P2991342196012042550.Spec : Prop :=
  ∀ n, P2991342196012042550.a n = A054135 (n + 1)

end A054135

/-! ## A054135.P17938243779710076032

`A083329(n)+2^n`
-/

namespace A054135.P17938243779710076032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083329 n + (2 ^ n : ℤ)

end

end A054135.P17938243779710076032

namespace A054135

/-- `A083329(n)+2^n` -/
def P17938243779710076032.Spec : Prop :=
  ∀ n, P17938243779710076032.a n = A054135 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17938243779710076032.correct : P17938243779710076032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054135] [A054135.P17938243779710076032.a, A054135.P16289248508672803890.a] [A083329, A083329.P4694049377414067129.a]

end A054135

/-! ## A054135.P13607814518645775908

`A228305(Δ[n²])-1`
-/

namespace A054135.P13607814518645775908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228305 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A054135.P13607814518645775908

namespace A054135

/-- `A228305(Δ[n²])-1` -/
def P13607814518645775908.Spec : Prop :=
  ∀ n, P13607814518645775908.a n = A054135 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13607814518645775908.correct : P13607814518645775908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054135] [A054135.P13607814518645775908.f1, A054135.P13607814518645775908.a, A054135.P16289248508672803890.a] [A228305, A228305.P11064539550250345772.a]

end A054135

/-! ## A054135.P5445812819709883179

`A333905(2*n+3)-1`
-/

namespace A054135.P5445812819709883179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333905 (2 * n + 3) - 1

end

end A054135.P5445812819709883179

namespace A054135

/-- `A333905(2*n+3)-1` -/
def P5445812819709883179.Spec : Prop :=
  ∀ n, P5445812819709883179.a n = A054135 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5445812819709883179.correct : P5445812819709883179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054135] [A054135.P5445812819709883179.a, A054135.P16289248508672803890.a] [A333905, A333905.P5790733750334327707.a]

end A054135

/-!
# A054136: a(n) = T(n,2), array T as in A054134.

The programs for A054136, the canonical program `A054136.P9460203778164336911` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054136 has offset 2).

The definition of A054136 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054136.P9460203778164336911

`∑[1+n]+2*a(n-1)` with `a(0)=2, a(1)=6`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054136

/-- `∑[1+n]+2*a(n-1)` -/
def P9460203778164336911.Spec : Prop :=
  ∀ n, (P9460203778164336911.a n : ℤ) = A054136 (n + 2)

theorem P9460203778164336911.correct : P9460203778164336911.Spec := by
  intro n
  simp only [A054136, Nat.add_sub_cancel]

end A054136

/-! ## A054136.P13540941680547790249

`∑[∑[∑[2^n]]]+ceil(2^(n-1))`
-/

namespace A054136.P13540941680547790249
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A054136.P13540941680547790249

namespace A054136

/-- `∑[∑[∑[2^n]]]+ceil(2^(n-1))` -/
def P13540941680547790249.Spec : Prop :=
  ∀ n, P13540941680547790249.a n = A054136 (n + 2)

end A054136

/-! ## A054136.P12347816750928859494

`∑[n+1]+a(n-1)+a(n-1)` with `a(0)=2, a(1)=6`
-/

namespace A054136.P12347816750928859494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 6] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1) + a (n - 1)

end

end A054136.P12347816750928859494

namespace A054136

/-- `∑[n+1]+a(n-1)+a(n-1)` -/
def P12347816750928859494.Spec : Prop :=
  ∀ n, (P12347816750928859494.a n : ℤ) = A054136 (n + 2)

/-- Found by the tactic `unfold_ring`. -/
theorem P12347816750928859494.correct : P12347816750928859494.Spec := by
  intro n
  simp only [A054136, Nat.add_sub_cancel, A054136.P12347816750928859494.f1, A054136.P12347816750928859494.a, A054136.P9460203778164336911.f1, A054136.P9460203778164336911.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A054136

/-! ## A054136.P13418948678309153903

`∑[floor(5*2^(n-2))+or(1, 3*(2^n-1))-n]`
-/

namespace A054136.P13418948678309153903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌋ + (Int.lor 1 (3 * ((2 ^ n : ℤ) - 1)) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054136.P13418948678309153903

namespace A054136

/-- `∑[floor(5*2^(n-2))+or(1, 3*(2^n-1))-n]` -/
def P13418948678309153903.Spec : Prop :=
  ∀ n, P13418948678309153903.a n = A054136 (n + 2)

end A054136

/-! ## A054136.P7194290753536775276

`∑[A130103(n+2)+A034008(n)]`
-/

namespace A054136.P7194290753536775276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130103 (n + 2) + A034008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054136.P7194290753536775276

namespace A054136

/-- `∑[A130103(n+2)+A034008(n)]` -/
def P7194290753536775276.Spec : Prop :=
  ∀ n, P7194290753536775276.a n = A054136 (n + 2)

end A054136

/-! ## A054136.P16443695829247696145

`A054134(∑[n+2]+3)`
-/

namespace A054136.P16443695829247696145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A054136.P16443695829247696145

namespace A054136

/-- `A054134(∑[n+2]+3)` -/
def P16443695829247696145.Spec : Prop :=
  ∀ n, P16443695829247696145.a n = A054136 (n + 2)

end A054136

/-! ## A054136.P16450101329350238097

`A054125(A090288(n+1))`
-/

namespace A054136.P16450101329350238097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054125 (A090288 (n + 1)).toNat

end

end A054136.P16450101329350238097

namespace A054136

/-- `A054125(A090288(n+1))` -/
def P16450101329350238097.Spec : Prop :=
  ∀ n, P16450101329350238097.a n = A054136 (n + 2)

end A054136

/-!
# A054137: T(n,3), array T as in A054134.

The programs for A054137, the canonical program `A054137.P17809517643631732314` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054137 has offset 3).

The definition of A054137 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054137.P17809517643631732314

`A011782(n)+A002664(n+5)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054137

/-- `A011782(n)+A002664(n+5)` -/
def P17809517643631732314.Spec : Prop :=
  ∀ n, P17809517643631732314.a n = A054137 (n + 3)

theorem P17809517643631732314.correct : P17809517643631732314.Spec := by
  intro n
  simp only [A054137, Nat.add_sub_cancel]

end A054137

/-! ## A054137.P13959307221687289316

`∑[A054128(n+2)]-A131577(n)`
-/

namespace A054137.P13959307221687289316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054128 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A131577 n

end

end A054137.P13959307221687289316

namespace A054137

/-- `∑[A054128(n+2)]-A131577(n)` -/
def P13959307221687289316.Spec : Prop :=
  ∀ n, P13959307221687289316.a n = A054137 (n + 3)

end A054137

/-! ## A054137.P8249458152392745789

`∑[A054128(2+n)-A166444(n)]`
-/

namespace A054137.P8249458152392745789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054128 (2 + n) - A166444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054137.P8249458152392745789

namespace A054137

/-- `∑[A054128(2+n)-A166444(n)]` -/
def P8249458152392745789.Spec : Prop :=
  ∀ n, P8249458152392745789.a n = A054137 (n + 3)

end A054137

/-! ## A054137.P13652928929313179466

`A011782(n)+∑[A002663(n+4)]`
-/

namespace A054137.P13652928929313179466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002663 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054137.P13652928929313179466

namespace A054137

/-- `A011782(n)+∑[A002663(n+4)]` -/
def P13652928929313179466.Spec : Prop :=
  ∀ n, P13652928929313179466.a n = A054137 (n + 3)

end A054137

/-! ## A054137.P9030623598628545732

`A054134(A167614(n+2))`
-/

namespace A054137.P9030623598628545732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 (A167614 (n + 2)).toNat

end

end A054137.P9030623598628545732

namespace A054137

/-- `A054134(A167614(n+2))` -/
def P9030623598628545732.Spec : Prop :=
  ∀ n, P9030623598628545732.a n = A054137 (n + 3)

end A054137

/-!
# A054138: T(n,4), array T as in A054134.

The programs for A054138, the canonical program `A054138.P2542160785684713049` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054138 has offset 4).

The definition of A054138 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054138.P2542160785684713049

`A035039(n+7)+A011782(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A054138

/-- `A035039(n+7)+A011782(n)` -/
def P2542160785684713049.Spec : Prop :=
  ∀ n, P2542160785684713049.a n = A054138 (n + 4)

theorem P2542160785684713049.correct : P2542160785684713049.Spec := by
  intro n
  simp only [A054138, Nat.add_sub_cancel]

end A054138

/-! ## A054138.P17671113495814013189

`∑[A054129(n+3)]-A131577(n)`
-/

namespace A054138.P17671113495814013189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054129 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A131577 n

end

end A054138.P17671113495814013189

namespace A054138

/-- `∑[A054129(n+3)]-A131577(n)` -/
def P17671113495814013189.Spec : Prop :=
  ∀ n, P17671113495814013189.a n = A054138 (n + 4)

end A054138

/-! ## A054138.P15488739874292217732

`∑[A054129(3+n)-A166444(n)]`
-/

namespace A054138.P15488739874292217732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054129 (3 + n) - A166444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054138.P15488739874292217732

namespace A054138

/-- `∑[A054129(3+n)-A166444(n)]` -/
def P15488739874292217732.Spec : Prop :=
  ∀ n, P15488739874292217732.a n = A054138 (n + 4)

end A054138

/-! ## A054138.P14090460125362077795

`A011782(n)+∑[∑[A002664(n+5)]]`
-/

namespace A054138.P14090460125362077795
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002664 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054138.P14090460125362077795

namespace A054138

/-- `A011782(n)+∑[∑[A002664(n+5)]]` -/
def P14090460125362077795.Spec : Prop :=
  ∀ n, P14090460125362077795.a n = A054138 (n + 4)

end A054138

/-! ## A054138.P7321248436884081223

`∑[A054129(n+3)]-A034008(n+1)`
-/

namespace A054138.P7321248436884081223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054129 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A034008 (n + 1)

end

end A054138.P7321248436884081223

namespace A054138

/-- `∑[A054129(n+3)]-A034008(n+1)` -/
def P7321248436884081223.Spec : Prop :=
  ∀ n, P7321248436884081223.a n = A054138 (n + 4)

end A054138

/-! ## A054138.P8601651795452264705

`A011782(n)+∑[A035038(A020715(n))]`
-/

namespace A054138.P8601651795452264705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035038 (A020715 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054138.P8601651795452264705

namespace A054138

/-- `A011782(n)+∑[A035038(A020715(n))]` -/
def P8601651795452264705.Spec : Prop :=
  ∀ n, P8601651795452264705.a n = A054138 (n + 4)

end A054138

/-! ## A054138.P6529802462050558973

`A054129(n+3)+A035039(A020715(n))`
-/

namespace A054138.P6529802462050558973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054129 (n + 3) + A035039 (A020715 n).toNat

end

end A054138.P6529802462050558973

namespace A054138

/-- `A054129(n+3)+A035039(A020715(n))` -/
def P6529802462050558973.Spec : Prop :=
  ∀ n, P6529802462050558973.a n = A054138 (n + 4)

end A054138

/-!
# A054139: T(2n,n), array T as in A054134.

The programs for A054139, there is no canonical definition to state claims against.
-/

/-! ## A054139.P14974206973539546910

`A054134(∑[4*n])`
-/

namespace A054139.P14974206973539546910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054139.P14974206973539546910

/-! ## A054139.P11980667881535542239

`record[A054134(A241496(n))]`
-/

namespace A054139.P11980667881535542239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 (A241496 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054139.P11980667881535542239

/-! ## A054139.P7911432670928895442

`record[A054134(n*A008619(n))]`
-/

namespace A054139.P7911432670928895442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 ((n : ℤ) * A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054139.P7911432670928895442

/-! ## A054139.P2870752165769244579

`record[A054134((n+1)*A331743(n))]`
-/

namespace A054139.P2870752165769244579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 ((n + 1 : ℤ) * A331743 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054139.P2870752165769244579

/-! ## A054139.P15432981402720387891

`A131577(n)+A008949(A022266(n))`
-/

namespace A054139.P15432981402720387891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + A008949 (A022266 n).toNat

end

end A054139.P15432981402720387891

/-!
# A054140: T(2n+1,n), array T as in A054134.

The programs for A054140, there is no canonical definition to state claims against.
-/

/-! ## A054140.P3135187164020882732

`A054134(A056220(1+n))`
-/

namespace A054140.P3135187164020882732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 (A056220 (1 + n)).toNat

end

end A054140.P3135187164020882732

/-!
# A054141: T(2n-1,n), array T as in A054134.

The programs for A054141, the canonical program `A054141.P11387286021896505430` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054141 has offset 1).

The definition of A054141 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 122 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054141.P11387286021896505430

`A160906(n)+A011782(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054141

/-- `A160906(n)+A011782(n)` -/
def P11387286021896505430.Spec : Prop :=
  ∀ n, P11387286021896505430.a n = A054141 (n + 1)

theorem P11387286021896505430.correct : P11387286021896505430.Spec := by
  intro n
  simp only [A054141, Nat.add_sub_cancel]

end A054141

/-! ## A054141.P12755144362359135735

`A054134(2*(n+1)²)`
-/

namespace A054141.P12755144362359135735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 (2 * (n + 1) ^ 2)

end

end A054141.P12755144362359135735

namespace A054141

/-- `A054134(2*(n+1)²)` -/
def P12755144362359135735.Spec : Prop :=
  ∀ n, P12755144362359135735.a n = A054141 (n + 1)

end A054141

/-! ## A054141.P8965379369932639539

`record[A054134(2*(1-n)²)]`
-/

namespace A054141.P8965379369932639539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054134 (2 * (1 - (n : ℤ)) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054141.P8965379369932639539

namespace A054141

/-- `record[A054134(2*(1-n)²)]` -/
def P8965379369932639539.Spec : Prop :=
  ∀ n, P8965379369932639539.a n = A054141 (n + 1)

end A054141

/-! ## A054141.P5877863654169638705

`A054143(A062725(n))+A011782(n)`
-/

namespace A054141.P5877863654169638705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054143 (A062725 n).toNat + A011782 n

end

end A054141.P5877863654169638705

namespace A054141

/-- `A054143(A062725(n))+A011782(n)` -/
def P5877863654169638705.Spec : Prop :=
  ∀ n, P5877863654169638705.a n = A054141 (n + 1)

end A054141

/-! ## A054141.P14571590046254909691

`A054125(A139272(n+1))`
-/

namespace A054141.P14571590046254909691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054125 (A139272 (n + 1)).toNat

end

end A054141.P14571590046254909691

namespace A054141

/-- `A054125(A139272(n+1))` -/
def P14571590046254909691.Spec : Prop :=
  ∀ n, P14571590046254909691.a n = A054141 (n + 1)

end A054141

/-!
# A054142: Triangular array binomial(2*n-k, k), k=0..n, n >= 0.

The programs for A054142, the canonical program `A054142.P14552566428943452970` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054142 has offset 0).

The definition of A054142 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054142.P14552566428943452970

`C(2*row(n)-col(n), col(n))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054142

/-- `C(2*row(n)-col(n), col(n))` -/
def P14552566428943452970.Spec : Prop :=
  ∀ n, (P14552566428943452970.a n : ℤ) = A054142 n

theorem P14552566428943452970.correct : P14552566428943452970.Spec := by
  intro n
  simp only [A054142]

end A054142

/-! ## A054142.P12799704599738363471

`A085478(C(row(n)+1, 2)+row(n)-col(n))`
-/

namespace A054142.P12799704599738363471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085478 ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A054142.P12799704599738363471

namespace A054142

/-- `A085478(C(row(n)+1, 2)+row(n)-col(n))` -/
def P12799704599738363471.Spec : Prop :=
  ∀ n, P12799704599738363471.a n = A054142 n

end A054142

/-! ## A054142.P15973512720778375898

`T(n-1,k)+2*T(n-1,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A054142.P15973512720778375898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A054142.P15973512720778375898

namespace A054142

/-- `T(n-1,k)+2*T(n-1,k-1)-T(row(n)-2, col(n)-2)` -/
def P15973512720778375898.Spec : Prop :=
  ∀ n, P15973512720778375898.a n = A054142 n

end A054142

/-! ## A054142.P10227843922170193459

`abs(A076756(n))`
-/

namespace A054142.P10227843922170193459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A076756 n|

end

end A054142.P10227843922170193459

namespace A054142

/-- `abs(A076756(n))` -/
def P10227843922170193459.Spec : Prop :=
  ∀ n, P10227843922170193459.a n = A054142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10227843922170193459.correct : P10227843922170193459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054142] [A054142.P10227843922170193459.a, A054142.P14552566428943452970.a] [A076756, A076756.P16032784192735833623.a, A025581, A025581.P16112744757063613497.a, A033999, A033999.P17703899380244199787.a]

end A054142

/-! ## A054142.P1763910672457096332

`C(A294317(n), col(n))`
-/

namespace A054142.P1763910672457096332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A294317 n).toNat (SequenceMachineLib.triCol n)

end

end A054142.P1763910672457096332

namespace A054142

/-- `C(A294317(n), col(n))` -/
def P1763910672457096332.Spec : Prop :=
  ∀ n, (P1763910672457096332.a n : ℤ) = A054142 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1763910672457096332.correct : P1763910672457096332.Spec := by
  sequence_tactic Tactics.offset_window_closers [A054142] [A054142.P1763910672457096332.a, A054142.P14552566428943452970.a] []

end A054142

/-! ## A054142.P3628509478147446989

`A076756(n)*A097807(n)`
-/

namespace A054142.P3628509478147446989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076756 n * A097807 n

end

end A054142.P3628509478147446989

namespace A054142

/-- `A076756(n)*A097807(n)` -/
def P3628509478147446989.Spec : Prop :=
  ∀ n, P3628509478147446989.a n = A054142 n

end A054142

/-! ## A054142.P12439275724617653392

`gcd(A000038(n), A076756(n))`
-/

namespace A054142.P12439275724617653392
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A076756 n)

end

end A054142.P12439275724617653392

namespace A054142

/-- `gcd(A000038(n), A076756(n))` -/
def P12439275724617653392.Spec : Prop :=
  ∀ n, (P12439275724617653392.a n : ℤ) = A054142 n

end A054142

/-! ## A054142.P4113374955232533796

`lcm(A020985(n), A076756(n))`
-/

namespace A054142.P4113374955232533796
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A076756 n)

end

end A054142.P4113374955232533796

namespace A054142

/-- `lcm(A020985(n), A076756(n))` -/
def P4113374955232533796.Spec : Prop :=
  ∀ n, (P4113374955232533796.a n : ℤ) = A054142 n

end A054142

/-! ## A054142.P1818663870196080050

`C(A294317(n), A002262(n))`
-/

namespace A054142.P1818663870196080050
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A294317 n).toNat (A002262 n).toNat

end

end A054142.P1818663870196080050

namespace A054142

/-- `C(A294317(n), A002262(n))` -/
def P1818663870196080050.Spec : Prop :=
  ∀ n, (P1818663870196080050.a n : ℤ) = A054142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1818663870196080050.correct : P1818663870196080050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054142] [A054142.P1818663870196080050.a, A054142.P14552566428943452970.a] [A002262, A002262.P17823619022233514403.a, A294317, A294317.P6597418737474744620.a]

end A054142

/-! ## A054142.P7766438163479684678

`A156717(n+1)-A085478(n)`
-/

namespace A054142.P7766438163479684678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156717 (n + 1) - A085478 n

end

end A054142.P7766438163479684678

namespace A054142

/-- `A156717(n+1)-A085478(n)` -/
def P7766438163479684678.Spec : Prop :=
  ∀ n, P7766438163479684678.a n = A054142 n

/-- Found by the tactic `unfold_references`. -/
theorem P7766438163479684678.correct : P7766438163479684678.Spec := by
  intro n
  simp only [A054142, Nat.add_sub_cancel, A054142.P7766438163479684678.a, A054142.P14552566428943452970.a, A085478, A085478.P11759972136797087667.a, A156717, A156717.P8230165376730895281.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054142

/-! ## A054142.P12729297294263552191

`C(A294317(n), 2*A025581(n))`
-/

namespace A054142.P12729297294263552191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A294317 n).toNat (2 * A025581 n).toNat

end

end A054142.P12729297294263552191

namespace A054142

/-- `C(A294317(n), 2*A025581(n))` -/
def P12729297294263552191.Spec : Prop :=
  ∀ n, (P12729297294263552191.a n : ℤ) = A054142 n

end A054142

/-! ## A054142.P9814905508038026101

`A258993(2-A158405(n+1)+n)`
-/

namespace A054142.P9814905508038026101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258993 (2 - A158405 (n + 1) + (n : ℤ)).toNat

end

end A054142.P9814905508038026101

namespace A054142

/-- `A258993(2-A158405(n+1)+n)` -/
def P9814905508038026101.Spec : Prop :=
  ∀ n, P9814905508038026101.a n = A054142 n

end A054142

/-! ## A054142.P5223836367905935033

`2*A172431(n+1)-A082985(n)`
-/

namespace A054142.P5223836367905935033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A172431 (n + 1) - A082985 n

end

end A054142.P5223836367905935033

namespace A054142

/-- `2*A172431(n+1)-A082985(n)` -/
def P5223836367905935033.Spec : Prop :=
  ∀ n, P5223836367905935033.a n = A054142 n

end A054142

/-! ## A054142.P2515478869367250043

`C(A128076(n+1)-1, A002262(n))`
-/

namespace A054142.P2515478869367250043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A128076 (n + 1) - 1).toNat (A002262 n).toNat

end

end A054142.P2515478869367250043

namespace A054142

/-- `C(A128076(n+1)-1, A002262(n))` -/
def P2515478869367250043.Spec : Prop :=
  ∀ n, (P2515478869367250043.a n : ℤ) = A054142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2515478869367250043.correct : P2515478869367250043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054142] [A054142.P2515478869367250043.a, A054142.P14552566428943452970.a] [A002262, A002262.P17823619022233514403.a, A128076, A128076.P18422387938473498740.a]

end A054142

/-! ## A054142.P932472698268847074

`A076756(n)/A085478(n)*A129818(n)`
-/

namespace A054142.P932472698268847074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076756 n : ℚ) / (A085478 n : ℚ) * (A129818 n : ℚ)

end

end A054142.P932472698268847074

namespace A054142

/-- `A076756(n)/A085478(n)*A129818(n)` -/
def P932472698268847074.Spec : Prop :=
  ∀ n, P932472698268847074.a n = (A054142 n : ℚ)

end A054142

/-! ## A054142.P6369338685803904687

`C(A025581(n)+A003056(n), A002262(n))`
-/

namespace A054142.P6369338685803904687
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A025581 n + A003056 n).toNat (A002262 n).toNat

end

end A054142.P6369338685803904687

namespace A054142

/-- `C(A025581(n)+A003056(n), A002262(n))` -/
def P6369338685803904687.Spec : Prop :=
  ∀ n, (P6369338685803904687.a n : ℤ) = A054142 n

end A054142

/-! ## A054142.P13656146456264554412

`A121314(comp[∑[n]])`
-/

namespace A054142.P13656146456264554412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121314 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A054142.P13656146456264554412

namespace A054142

/-- `A121314(comp[∑[n]])` -/
def P13656146456264554412.Spec : Prop :=
  ∀ n, P13656146456264554412.a n = A054142 n

end A054142

/-! ## A054142.P14532274141705951317

`A085478(row(n)-2*col(n)+n)`
-/

namespace A054142.P14532274141705951317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085478 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A054142.P14532274141705951317

namespace A054142

/-- `A085478(row(n)-2*col(n)+n)` -/
def P14532274141705951317.Spec : Prop :=
  ∀ n, P14532274141705951317.a n = A054142 n

end A054142

/-! ## A054142.P371420928556411345

`A104684(n)/A106187(n)`
-/

namespace A054142.P371420928556411345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104684 n : ℚ) / (A106187 n : ℚ)

end

end A054142.P371420928556411345

namespace A054142

/-- `A104684(n)/A106187(n)` -/
def P371420928556411345.Spec : Prop :=
  ∀ n, P371420928556411345.a n = (A054142 n : ℚ)

end A054142

/-! ## A054142.P1271087861144304423

`A171822(n)/A085478(n)`
-/

namespace A054142.P1271087861144304423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171822 n : ℚ) / (A085478 n : ℚ)

end

end A054142.P1271087861144304423

namespace A054142

/-- `A171822(n)/A085478(n)` -/
def P1271087861144304423.Spec : Prop :=
  ∀ n, P1271087861144304423.a n = (A054142 n : ℚ)

end A054142

/-!
# A054143: Triangular array T given by T(n,k) = Sum_{0 <= j <= i-n+k, n-k <= i <= n} C(i,j) for n >= 0 and 0 <= k <= n.

The programs for A054143, the canonical program `A054143.P7653705264076925638` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054143 has offset 0).

The definition of A054143 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054143.P7653705264076925638

`T(n-1,k)+3*T(n-1,k-1)-2*T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054143

/-- `T(n-1,k)+3*T(n-1,k-1)-2*T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` -/
def P7653705264076925638.Spec : Prop :=
  ∀ n, P7653705264076925638.a n = A054143 n

theorem P7653705264076925638.correct : P7653705264076925638.Spec := by
  intro n
  simp only [A054143]

end A054143

/-! ## A054143.P3924532800944173954

`∑{#}[col(n), C(row(n)+1, #)]`
-/

namespace A054143.P3924532800944173954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (SequenceMachineLib.triRow n + 1) k

end

end A054143.P3924532800944173954

namespace A054143

/-- `∑{#}[col(n), C(row(n)+1, #)]` -/
def P3924532800944173954.Spec : Prop :=
  ∀ n, (P3924532800944173954.a n : ℤ) = A054143 n

end A054143

/-! ## A054143.P5531629817378567287

`T(n,k-1)+C(row(n)+1, col(n))` with `a(0)=1`
-/

namespace A054143.P5531629817378567287
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n)

end

end A054143.P5531629817378567287

namespace A054143

/-- `T(n,k-1)+C(row(n)+1, col(n))` -/
def P5531629817378567287.Spec : Prop :=
  ∀ n, (P5531629817378567287.a n : ℤ) = A054143 n

end A054143

/-! ## A054143.P5207897616933950617

`2*T(n-1,k-1)+C(row(n), col(n))` with `a(0)=1`
-/

namespace A054143.P5207897616933950617
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n + Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A054143.P5207897616933950617

namespace A054143

/-- `2*T(n-1,k-1)+C(row(n), col(n))` -/
def P5207897616933950617.Spec : Prop :=
  ∀ n, (P5207897616933950617.a n : ℤ) = A054143 n

end A054143

/-! ## A054143.P2073107885632381959

`C(row(n), col(n))+T(n-1,k-1)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A054143.P2073107885632381959
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n

end

end A054143.P2073107885632381959

namespace A054143

/-- `C(row(n), col(n))+T(n-1,k-1)+T(n-1,k-1)` -/
def P2073107885632381959.Spec : Prop :=
  ∀ n, (P2073107885632381959.a n : ℤ) = A054143 n

end A054143

/-! ## A054143.P7531481768203080833

`or(T(n-1,k-1)+T(n-1,k)+Δ[row(n)], T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A054143.P7531481768203080833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A054143.P7531481768203080833

namespace A054143

/-- `or(T(n-1,k-1)+T(n-1,k)+Δ[row(n)], T(n-1,k)+T(n-1,k-1))` -/
def P7531481768203080833.Spec : Prop :=
  ∀ n, P7531481768203080833.a n = A054143 n

end A054143

/-! ## A054143.P11786520617549786709

`T(n-1,k-1)+T(n-1,k)+(T(n-1,k-1)+1)*T(col(n), T(n-1,k))` with `a(0)=1`
-/

namespace A054143.P11786520617549786709
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + (SequenceMachineLib.triUpLeft a n + 1) * SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ)

end

end A054143.P11786520617549786709

namespace A054143

/-- `T(n-1,k-1)+T(n-1,k)+(T(n-1,k-1)+1)*T(col(n), T(n-1,k))` -/
def P11786520617549786709.Spec : Prop :=
  ∀ n, (P11786520617549786709.a n : ℤ) = A054143 n

end A054143

/-! ## A054143.P4423500426387739379

`A008949(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A054143.P4423500426387739379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008949 n + SequenceMachineLib.triUpLeft a n

end

end A054143.P4423500426387739379

namespace A054143

/-- `A008949(n)+T(n-1,k-1)` -/
def P4423500426387739379.Spec : Prop :=
  ∀ n, P4423500426387739379.a n = A054143 n

end A054143

/-! ## A054143.P7431982568950001806

`A074909(n)+T(n,k-1)` with `a(0)=1`
-/

namespace A054143.P7431982568950001806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A074909 n + SequenceMachineLib.triLeft a n

end

end A054143.P7431982568950001806

namespace A054143

/-- `A074909(n)+T(n,k-1)` -/
def P7431982568950001806.Spec : Prop :=
  ∀ n, P7431982568950001806.a n = A054143 n

end A054143

/-! ## A054143.P9364530013824532265

`A007318(n)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A054143.P9364530013824532265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 n + 2 * SequenceMachineLib.triUpLeft a n

end

end A054143.P9364530013824532265

namespace A054143

/-- `A007318(n)+2*T(n-1,k-1)` -/
def P9364530013824532265.Spec : Prop :=
  ∀ n, P9364530013824532265.a n = A054143 n

end A054143

/-! ## A054143.P11642300755349127914

`A140513(n)-A104709(n)`
-/

namespace A054143.P11642300755349127914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140513 n - A104709 n

end

end A054143.P11642300755349127914

namespace A054143

/-- `A140513(n)-A104709(n)` -/
def P11642300755349127914.Spec : Prop :=
  ∀ n, P11642300755349127914.a n = A054143 n

end A054143

/-! ## A054143.P15225185750306322197

`A061929(n)/A175840(n)`
-/

namespace A054143.P15225185750306322197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061929 n : ℚ) / (A175840 n : ℚ)

end

end A054143.P15225185750306322197

namespace A054143

/-- `A061929(n)/A175840(n)` -/
def P15225185750306322197.Spec : Prop :=
  ∀ n, P15225185750306322197.a n = (A054143 n : ℚ)

end A054143

/-! ## A054143.P10141240357601675943

`A102363(n+1)-A055248(n)`
-/

namespace A054143.P10141240357601675943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 (n + 1) - A055248 n

end

end A054143.P10141240357601675943

namespace A054143

/-- `A102363(n+1)-A055248(n)` -/
def P10141240357601675943.Spec : Prop :=
  ∀ n, P10141240357601675943.a n = A054143 n

end A054143

/-! ## A054143.P3450063921290858117

`A204202(n+1)-A008949(n)`
-/

namespace A054143.P3450063921290858117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204202 (n + 1) - A008949 n

end

end A054143.P3450063921290858117

namespace A054143

/-- `A204202(n+1)-A008949(n)` -/
def P3450063921290858117.Spec : Prop :=
  ∀ n, P3450063921290858117.a n = A054143 n

end A054143

/-! ## A054143.P16834731073900745896

`A221881(n+1)-A014473(n)`
-/

namespace A054143.P16834731073900745896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221881 (n + 1) - A014473 n

end

end A054143.P16834731073900745896

namespace A054143

/-- `A221881(n+1)-A014473(n)` -/
def P16834731073900745896.Spec : Prop :=
  ∀ n, P16834731073900745896.a n = A054143 n

end A054143

/-! ## A054143.P11222314207562248900

`A204206(n+1)-A140513(n)`
-/

namespace A054143.P11222314207562248900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204206 (n + 1) - A140513 n

end

end A054143.P11222314207562248900

namespace A054143

/-- `A204206(n+1)-A140513(n)` -/
def P11222314207562248900.Spec : Prop :=
  ∀ n, P11222314207562248900.a n = A054143 n

end A054143

/-! ## A054143.P4741123023486971520

`2*A008949(n)-A007318(n)`
-/

namespace A054143.P4741123023486971520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008949 n - A007318 n

end

end A054143.P4741123023486971520

namespace A054143

/-- `2*A008949(n)-A007318(n)` -/
def P4741123023486971520.Spec : Prop :=
  ∀ n, P4741123023486971520.a n = A054143 n

end A054143

/-! ## A054143.P17973026635316074309

`2*A137688(n)-A104709(n)`
-/

namespace A054143.P17973026635316074309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A137688 n - A104709 n

end

end A054143.P17973026635316074309

namespace A054143

/-- `2*A137688(n)-A104709(n)` -/
def P17973026635316074309.Spec : Prop :=
  ∀ n, P17973026635316074309.a n = A054143 n

end A054143

/-! ## A054143.P17766253491940150326

`2*A008949(n)-sqrt(A008459(n))`
-/

namespace A054143.P17766253491940150326
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * A008949 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A054143.P17766253491940150326

namespace A054143

/-- `2*A008949(n)-sqrt(A008459(n))` -/
def P17766253491940150326.Spec : Prop :=
  ∀ n, P17766253491940150326.a n = (A054143 n : ℝ)

end A054143

/-! ## A054143.P13860023137727962616

`∑[A007318(n)]+1-A055248(n)`
-/

namespace A054143.P13860023137727962616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A055248 n)

end

end A054143.P13860023137727962616

namespace A054143

/-- `∑[A007318(n)]+1-A055248(n)` -/
def P13860023137727962616.Spec : Prop :=
  ∀ n, P13860023137727962616.a n = A054143 n

end A054143

/-!
# A054144: Triangular array T: put T(n,0)=n for all n >= 0 and all other T(n,k)=0; then put T(n,k)=Sum{T(i,j): 0<=j<=i-n+k, n-k<=i<=n}.

The programs for A054144, there is no canonical definition to state claims against.
-/

/-! ## A054144.P7471135836014376402

`A053199(n)-A003480(A002262(n))`
-/

namespace A054144.P7471135836014376402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053199 n - A003480 (A002262 n).toNat

end

end A054144.P7471135836014376402

/-! ## A054144.P1880713538923723505

`A335436(n)-A053199(n)`
-/

namespace A054144.P1880713538923723505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335436 n - A053199 n

end

end A054144.P1880713538923723505

/-! ## A054144.P9393377388682246597

`A335436(round(sqrt(n²+1)))%A053199(n)`
-/

namespace A054144.P9393377388682246597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335436 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat) (A053199 n)

end

end A054144.P9393377388682246597

/-! ## A054144.P6358726706519456047

`(A335436(n)%A003480(n))%A053199(n)`
-/

namespace A054144.P6358726706519456047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A335436 n) (A003480 n)) (A053199 n)

end

end A054144.P6358726706519456047

/-! ## A054144.P2671936862081715038

`and(A057428(n), A335436(n))%A053199(n)`
-/

namespace A054144.P2671936862081715038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (A057428 n) (A335436 n)) (A053199 n)

end

end A054144.P2671936862081715038

/-! ## A054144.P10208767078855363906

`or(A010054(n), A335436(n))%A053199(n)`
-/

namespace A054144.P10208767078855363906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.lor (A010054 n) (A335436 n)) (A053199 n)

end

end A054144.P10208767078855363906

/-!
# A054145: Row sums of array T as in A054144.

The programs for A054145, the canonical program `A054145.P4401512927213230967` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054145 has offset 0).

The definition of A054145 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054145.P1709751425782753968

`ogf((2x-4x^2+2x^3)/(1-8x+20x^2-16x^3+4x^4))`
-/

namespace A054145.P1709751425782753968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -4, 2] [1, -8, 20, -16, 4] n

end

end A054145.P1709751425782753968

namespace A054145

/-- `ogf((2x-4x^2+2x^3)/(1-8x+20x^2-16x^3+4x^4))` -/
def P1709751425782753968.Spec : Prop :=
  ∀ n, P1709751425782753968.a n = A054145 n

/-- Found by the tactic `generating_function`. -/
theorem P1709751425782753968.correct : P1709751425782753968.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054145, Nat.add_sub_cancel, A054145.P1709751425782753968.a, A054145.P4401512927213230967.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A054145

/-! ## A054145.P4401512927213230967

`8*a(n-1)-20*a(n-2)+16*a(n-3)-4*a(n-4)` with `a(0)=0, a(1)=2, a(2)=12, a(3)=58`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054145

/-- `8*a(n-1)-20*a(n-2)+16*a(n-3)-4*a(n-4)` -/
def P4401512927213230967.Spec : Prop :=
  ∀ n, P4401512927213230967.a n = A054145 n

theorem P4401512927213230967.correct : P4401512927213230967.Spec := by
  intro n
  simp only [A054145]

end A054145

/-! ## A054145.P12089382520342543649

`∑[A181294(n)]`
-/

namespace A054145.P12089382520342543649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054145.P12089382520342543649

namespace A054145

/-- `∑[A181294(n)]` -/
def P12089382520342543649.Spec : Prop :=
  ∀ n, P12089382520342543649.a n = A054145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12089382520342543649.correct : P12089382520342543649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054145] [A054145.P12089382520342543649.f1, A054145.P12089382520342543649.a, A054145.P4401512927213230967.a] [A181294, A181294.P1049499519370933208.a, A181331, A181331.P13784209696207003076.a]

end A054145

/-! ## A054145.P1670866643160910193

`2*A054146(n)`
-/

namespace A054145.P1670866643160910193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054146 n

end

end A054145.P1670866643160910193

namespace A054145

/-- `2*A054146(n)` -/
def P1670866643160910193.Spec : Prop :=
  ∀ n, P1670866643160910193.a n = A054145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1670866643160910193.correct : P1670866643160910193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054145] [A054145.P1670866643160910193.a, A054145.P4401512927213230967.a] [A054146, A054146.P10377957314755391080.a]

end A054145

/-! ## A054145.P10881812338816330571

`∑[2*A181331(n)]`
-/

namespace A054145.P10881812338816330571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A181331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054145.P10881812338816330571

namespace A054145

/-- `∑[2*A181331(n)]` -/
def P10881812338816330571.Spec : Prop :=
  ∀ n, P10881812338816330571.a n = A054145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10881812338816330571.correct : P10881812338816330571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054145] [A054145.P10881812338816330571.f1, A054145.P10881812338816330571.a, A054145.P4401512927213230967.a] [A181331, A181331.P13784209696207003076.a]

end A054145

/-! ## A054145.P9384425180057967578

`A053297(n+1)-A007052(n)`
-/

namespace A054145.P9384425180057967578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053297 (n + 1) - A007052 n

end

end A054145.P9384425180057967578

namespace A054145

/-- `A053297(n+1)-A007052(n)` -/
def P9384425180057967578.Spec : Prop :=
  ∀ n, P9384425180057967578.a n = A054145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9384425180057967578.correct : P9384425180057967578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054145] [A054145.P9384425180057967578.a, A054145.P4401512927213230967.a] [A007052, A007052.P1028179172353174515.a, A053297, A053297.P14306017823371628239.a]

end A054145

/-! ## A054145.P2359631255844810475

`A335087(n)-A053297(n+1)`
-/

namespace A054145.P2359631255844810475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335087 n - A053297 (n + 1)

end

end A054145.P2359631255844810475

namespace A054145

/-- `A335087(n)-A053297(n+1)` -/
def P2359631255844810475.Spec : Prop :=
  ∀ n, P2359631255844810475.a n = A054145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2359631255844810475.correct : P2359631255844810475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054145] [A054145.P2359631255844810475.a, A054145.P4401512927213230967.a] [A053297, A053297.P14306017823371628239.a, A335087, A335087.P7027067568735395978.a]

end A054145

/-! ## A054145.P8327243033870348312

`2*(A181290(n)-A181331(n))`
-/

namespace A054145.P8327243033870348312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A181290 n - A181331 n)

end

end A054145.P8327243033870348312

namespace A054145

/-- `2*(A181290(n)-A181331(n))` -/
def P8327243033870348312.Spec : Prop :=
  ∀ n, P8327243033870348312.a n = A054145 n

end A054145

/-! ## A054145.P9866146629736416328

`A181296(n)+∑[2*A181300(n)]`
-/

namespace A054145.P9866146629736416328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A181300 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181296 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054145.P9866146629736416328

namespace A054145

/-- `A181296(n)+∑[2*A181300(n)]` -/
def P9866146629736416328.Spec : Prop :=
  ∀ n, P9866146629736416328.a n = A054145 n

end A054145

/-! ## A054145.P6101943186621536645

`2*(A181305(n)+∑[A181300(n)])`
-/

namespace A054145.P6101943186621536645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181300 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A181305 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054145.P6101943186621536645

namespace A054145

/-- `2*(A181305(n)+∑[A181300(n)])` -/
def P6101943186621536645.Spec : Prop :=
  ∀ n, P6101943186621536645.a n = A054145 n

end A054145

/-! ## A054145.P4906191203157402610

`2*(∑[A181290(n)]-A181292(n))`
-/

namespace A054145.P4906191203157402610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - A181292 n)

end

end A054145.P4906191203157402610

namespace A054145

/-- `2*(∑[A181290(n)]-A181292(n))` -/
def P4906191203157402610.Spec : Prop :=
  ∀ n, P4906191203157402610.a n = A054145 n

end A054145

/-! ## A054145.P6632454780019780337

`A054146(n)+A054146(n%(n+1))`
-/

namespace A054145.P6632454780019780337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054146 n + A054146 (n % (n + 1))

end

end A054145.P6632454780019780337

namespace A054145

/-- `A054146(n)+A054146(n%(n+1))` -/
def P6632454780019780337.Spec : Prop :=
  ∀ n, P6632454780019780337.a n = A054145 n

end A054145

/-! ## A054145.P2232859259586356362

`A054146(A005843(n)/2)+A054146(n)`
-/

namespace A054145.P2232859259586356362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054146 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A054146 n

end

end A054145.P2232859259586356362

namespace A054145

/-- `A054146(A005843(n)/2)+A054146(n)` -/
def P2232859259586356362.Spec : Prop :=
  ∀ n, P2232859259586356362.a n = A054145 n

end A054145

/-! ## A054145.P7995821219752930987

`A054146(A005843(n)-n)+A054146(n)`
-/

namespace A054145.P7995821219752930987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054146 (A005843 n - (n : ℤ)).toNat + A054146 n

end

end A054145.P7995821219752930987

namespace A054145

/-- `A054146(A005843(n)-n)+A054146(n)` -/
def P7995821219752930987.Spec : Prop :=
  ∀ n, P7995821219752930987.a n = A054145 n

end A054145

/-! ## A054145.P11938815637342409910

`A054146(n)+A054146(A118759(n))`
-/

namespace A054145.P11938815637342409910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054146 n + A054146 (A118759 n).toNat

end

end A054145.P11938815637342409910

namespace A054145

/-- `A054146(n)+A054146(A118759(n))` -/
def P11938815637342409910.Spec : Prop :=
  ∀ n, P11938815637342409910.a n = A054145 n

end A054145

/-!
# A054146: a(n) = A054145(n)/2.

The programs for A054146, the canonical program `A054146.P10377957314755391080` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054146 has offset 0).

The definition of A054146 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054146.P10365750618673880144

`ogf((x-2x^2+x^3)/(1-8x+20x^2-16x^3+4x^4))`
-/

namespace A054146.P10365750618673880144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 1] [1, -8, 20, -16, 4] n

end

end A054146.P10365750618673880144

namespace A054146

/-- `ogf((x-2x^2+x^3)/(1-8x+20x^2-16x^3+4x^4))` -/
def P10365750618673880144.Spec : Prop :=
  ∀ n, P10365750618673880144.a n = A054146 n

/-- Found by the tactic `generating_function`. -/
theorem P10365750618673880144.correct : P10365750618673880144.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054146, Nat.add_sub_cancel, A054146.P10365750618673880144.a, A054146.P10377957314755391080.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A054146

/-! ## A054146.P10377957314755391080

`8*a(n-1)-20*a(n-2)+16*a(n-3)-4*a(n-4)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=29`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054146

/-- `8*a(n-1)-20*a(n-2)+16*a(n-3)-4*a(n-4)` -/
def P10377957314755391080.Spec : Prop :=
  ∀ n, P10377957314755391080.a n = A054146 n

theorem P10377957314755391080.correct : P10377957314755391080.Spec := by
  intro n
  simp only [A054146]

end A054146

/-! ## A054146.P4188936153157879037

`A054145(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054146.P4188936153157879037
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054145 n : ℚ) / 2

end

end A054146.P4188936153157879037

namespace A054146

/-- `A054145(n)/2` -/
def P4188936153157879037.Spec : Prop :=
  ∀ n, P4188936153157879037.a n = (A054146 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4188936153157879037.correct : P4188936153157879037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054146] [A054146.P4188936153157879037.a, A054146.P10377957314755391080.a] [A054145, A054145.P4401512927213230967.a]

end A054146

/-! ## A054146.P908357259515106208

`∑[A181331(n)]`
-/

namespace A054146.P908357259515106208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054146.P908357259515106208

namespace A054146

/-- `∑[A181331(n)]` -/
def P908357259515106208.Spec : Prop :=
  ∀ n, P908357259515106208.a n = A054146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P908357259515106208.correct : P908357259515106208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054146] [A054146.P908357259515106208.f1, A054146.P908357259515106208.a, A054146.P10377957314755391080.a] [A181331, A181331.P13784209696207003076.a]

end A054146

/-! ## A054146.P17341829772060277830

`∑[A181294(n)/2]`
-/

namespace A054146.P17341829772060277830
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181294 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054146.P17341829772060277830

namespace A054146

/-- `∑[A181294(n)/2]` -/
def P17341829772060277830.Spec : Prop :=
  ∀ n, P17341829772060277830.a n = (A054146 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17341829772060277830.correct : P17341829772060277830.Spec := by
  sequence_tactic Tactics.window7_closers_references [A054146] [A054146.P17341829772060277830.f1, A054146.P17341829772060277830.a, A054146.P10377957314755391080.a] [A181294, A181294.P1049499519370933208.a, A181331, A181331.P13784209696207003076.a]

end A054146

/-! ## A054146.P5611729145105609744

`A181290(n)-A181331(n)`
-/

namespace A054146.P5611729145105609744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181290 n - A181331 n

end

end A054146.P5611729145105609744

namespace A054146

/-- `A181290(n)-A181331(n)` -/
def P5611729145105609744.Spec : Prop :=
  ∀ n, P5611729145105609744.a n = A054146 n

end A054146

/-! ## A054146.P11477947604156294323

`A181305(n)+∑[A181300(n)]`
-/

namespace A054146.P11477947604156294323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181300 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181305 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054146.P11477947604156294323

namespace A054146

/-- `A181305(n)+∑[A181300(n)]` -/
def P11477947604156294323.Spec : Prop :=
  ∀ n, P11477947604156294323.a n = A054146 n

end A054146

/-! ## A054146.P14086451728416808808

`A181296(n)-A181300(n+1)`
-/

namespace A054146.P14086451728416808808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181296 n - A181300 (n + 1)

end

end A054146.P14086451728416808808

namespace A054146

/-- `A181296(n)-A181300(n+1)` -/
def P14086451728416808808.Spec : Prop :=
  ∀ n, P14086451728416808808.a n = A054146 n

end A054146

/-! ## A054146.P5187907436933894206

`∑[A181337(n)-∑[A181300(n)]]`
-/

namespace A054146.P5187907436933894206
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181300 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181337 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054146.P5187907436933894206

namespace A054146

/-- `∑[A181337(n)-∑[A181300(n)]]` -/
def P5187907436933894206.Spec : Prop :=
  ∀ n, P5187907436933894206.a n = A054146 n

end A054146

/-! ## A054146.P14867698755639667140

`∑[A181300(n+1)+A181300(n)]`
-/

namespace A054146.P14867698755639667140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181300 (n + 1) + A181300 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054146.P14867698755639667140

namespace A054146

/-- `∑[A181300(n+1)+A181300(n)]` -/
def P14867698755639667140.Spec : Prop :=
  ∀ n, P14867698755639667140.a n = A054146 n

end A054146

/-! ## A054146.P1435631827540623737

`∑[A181290(n)]-A181292(n)`
-/

namespace A054146.P1435631827540623737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A181292 n

end

end A054146.P1435631827540623737

namespace A054146

/-- `∑[A181290(n)]-A181292(n)` -/
def P1435631827540623737.Spec : Prop :=
  ∀ n, P1435631827540623737.a n = A054146 n

end A054146

/-! ## A054146.P9025372890183007246

`log2(sqrt(A040000(n)))*A054145(n)`
-/

namespace A054146.P9025372890183007246
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Real.sqrt (A040000 n : ℝ)) * (A054145 n : ℝ)

end

end A054146.P9025372890183007246

namespace A054146

/-- `log2(sqrt(A040000(n)))*A054145(n)` -/
def P9025372890183007246.Spec : Prop :=
  ∀ n, P9025372890183007246.a n = (A054146 n : ℝ)

end A054146

/-! ## A054146.P1298822450753062185

`(A053297(n+1)-A007052(n))/2`
-/

namespace A054146.P1298822450753062185
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053297 (n + 1) - A007052 n : ℚ) / 2

end

end A054146.P1298822450753062185

namespace A054146

/-- `(A053297(n+1)-A007052(n))/2` -/
def P1298822450753062185.Spec : Prop :=
  ∀ n, P1298822450753062185.a n = (A054146 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1298822450753062185.correct : P1298822450753062185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054146] [A054146.P1298822450753062185.a, A054146.P10377957314755391080.a] [A007052, A007052.P1028179172353174515.a, A053297, A053297.P14306017823371628239.a]

end A054146

/-! ## A054146.P18433789053363603886

`(A335087(n)-A053297(n+1))/2`
-/

namespace A054146.P18433789053363603886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335087 n - A053297 (n + 1) : ℚ) / 2

end

end A054146.P18433789053363603886

namespace A054146

/-- `(A335087(n)-A053297(n+1))/2` -/
def P18433789053363603886.Spec : Prop :=
  ∀ n, P18433789053363603886.a n = (A054146 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18433789053363603886.correct : P18433789053363603886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054146] [A054146.P18433789053363603886.a, A054146.P10377957314755391080.a] [A053297, A053297.P14306017823371628239.a, A335087, A335087.P7027067568735395978.a]

end A054146

/-! ## A054146.P12654579642124470188

`log2(sqrt(A036453(n+1)))*A054145(n)`
-/

namespace A054146.P12654579642124470188
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Real.sqrt (A036453 (n + 1) : ℝ)) * (A054145 n : ℝ)

end

end A054146.P12654579642124470188

namespace A054146

/-- `log2(sqrt(A036453(n+1)))*A054145(n)` -/
def P12654579642124470188.Spec : Prop :=
  ∀ n, P12654579642124470188.a n = (A054146 n : ℝ)

end A054146

/-! ## A054146.P1158437692551963536

`Δ[A181331(n)]-(A181331(n)+A003480(n))`
-/

namespace A054146.P1158437692551963536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A181331 n + A003480 n)

end

end A054146.P1158437692551963536

namespace A054146

/-- `Δ[A181331(n)]-(A181331(n)+A003480(n))` -/
def P1158437692551963536.Spec : Prop :=
  ∀ n, P1158437692551963536.a n = A054146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1158437692551963536.correct : P1158437692551963536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054146] [A054146.P1158437692551963536.f1, A054146.P1158437692551963536.a, A054146.P10377957314755391080.a] [A003480, A003480.P4618945227281260986.a, A181331, A181331.P13784209696207003076.a]

end A054146

/-! ## A054146.P10050180249290287593

`A181331(n+1)-(A181294(n)+A003480(n))`
-/

namespace A054146.P10050180249290287593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181331 (n + 1) - (A181294 n + A003480 n)

end

end A054146.P10050180249290287593

namespace A054146

/-- `A181331(n+1)-(A181294(n)+A003480(n))` -/
def P10050180249290287593.Spec : Prop :=
  ∀ n, P10050180249290287593.a n = A054146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10050180249290287593.correct : P10050180249290287593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054146] [A054146.P10050180249290287593.a, A054146.P10377957314755391080.a] [A003480, A003480.P4618945227281260986.a, A181294, A181294.P1049499519370933208.a, A181331, A181331.P13784209696207003076.a]

end A054146

/-! ## A054146.P17712316288909449268

`A181292(n+1)-(A181331(n+1)+A181292(n))`
-/

namespace A054146.P17712316288909449268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181292 (n + 1) - (A181331 (n + 1) + A181292 n)

end

end A054146.P17712316288909449268

namespace A054146

/-- `A181292(n+1)-(A181331(n+1)+A181292(n))` -/
def P17712316288909449268.Spec : Prop :=
  ∀ n, P17712316288909449268.a n = A054146 n

end A054146

/-! ## A054146.P2631848632832239486

`A181305(n+1)+A181296(n)-A181337(n+1)`
-/

namespace A054146.P2631848632832239486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181305 (n + 1) + (A181296 n - A181337 (n + 1))

end

end A054146.P2631848632832239486

namespace A054146

/-- `A181305(n+1)+A181296(n)-A181337(n+1)` -/
def P2631848632832239486.Spec : Prop :=
  ∀ n, P2631848632832239486.a n = A054146 n

end A054146

/-!
# A054147: a(n) = T(2n,n), array T as in A054144.

The programs for A054147, the canonical program `A054147.P4851139862118195362` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054147 has offset 0).

The definition of A054147 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054147.P7633503551212610237

`ogf((3x-3x^2)/(1-8x+20x^2-16x^3+4x^4))`
-/

namespace A054147.P7633503551212610237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -3] [1, -8, 20, -16, 4] n

end

end A054147.P7633503551212610237

namespace A054147

/-- `ogf((3x-3x^2)/(1-8x+20x^2-16x^3+4x^4))` -/
def P7633503551212610237.Spec : Prop :=
  ∀ n, P7633503551212610237.a n = A054147 n

/-- Found by the tactic `generating_function`. -/
theorem P7633503551212610237.correct : P7633503551212610237.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054147, Nat.add_sub_cancel, A054147.P7633503551212610237.a, A054147.P4851139862118195362.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A054147

/-! ## A054147.P4851139862118195362

`8*a(n-1)-20*a(n-2)+16*a(n-3)-4*a(n-4)` with `a(0)=0, a(1)=3, a(2)=21, a(3)=108`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054147

/-- `8*a(n-1)-20*a(n-2)+16*a(n-3)-4*a(n-4)` -/
def P4851139862118195362.Spec : Prop :=
  ∀ n, P4851139862118195362.a n = A054147 n

theorem P4851139862118195362.correct : P4851139862118195362.Spec := by
  intro n
  simp only [A054147]

end A054147

/-! ## A054147.P6380030828198861299

`3*A181292(n)`
-/

namespace A054147.P6380030828198861299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A181292 n

end

end A054147.P6380030828198861299

namespace A054147

/-- `3*A181292(n)` -/
def P6380030828198861299.Spec : Prop :=
  ∀ n, P6380030828198861299.a n = A054147 n

end A054147

/-! ## A054147.P7828874296222981332

`∑[3*A054146(n)]`
-/

namespace A054147.P7828874296222981332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A054146 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054147.P7828874296222981332

namespace A054147

/-- `∑[3*A054146(n)]` -/
def P7828874296222981332.Spec : Prop :=
  ∀ n, P7828874296222981332.a n = A054147 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7828874296222981332.correct : P7828874296222981332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054147] [A054147.P7828874296222981332.f1, A054147.P7828874296222981332.a, A054147.P4851139862118195362.a] [A054146, A054146.P10377957314755391080.a]

end A054147

/-! ## A054147.P5414826506907404808

`∑[∑[3*A181331(n)]]`
-/

namespace A054147.P5414826506907404808
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A181331 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054147.P5414826506907404808

namespace A054147

/-- `∑[∑[3*A181331(n)]]` -/
def P5414826506907404808.Spec : Prop :=
  ∀ n, P5414826506907404808.a n = A054147 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5414826506907404808.correct : P5414826506907404808.Spec := by
  sequence_tactic Tactics.window7_closers_references [A054147] [A054147.P5414826506907404808.f2, A054147.P5414826506907404808.f1, A054147.P5414826506907404808.a, A054147.P4851139862118195362.a] [A181331, A181331.P13784209696207003076.a]

end A054147

/-! ## A054147.P3775830913990203843

`3*n/2*A003480(n)`
-/

namespace A054147.P3775830913990203843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((n : ℚ) / 2 * (A003480 n : ℚ))

end

end A054147.P3775830913990203843

namespace A054147

/-- `3*n/2*A003480(n)` -/
def P3775830913990203843.Spec : Prop :=
  ∀ n, P3775830913990203843.a n = (A054147 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3775830913990203843.correct : P3775830913990203843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054147] [A054147.P3775830913990203843.a, A054147.P4851139862118195362.a] [A003480, A003480.P4618945227281260986.a]

end A054147

/-! ## A054147.P16433674933270550345

`3*∑[∑[A181294(n)/2]]`
-/

namespace A054147.P16433674933270550345
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181294 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054147.P16433674933270550345

namespace A054147

/-- `3*∑[∑[A181294(n)/2]]` -/
def P16433674933270550345.Spec : Prop :=
  ∀ n, P16433674933270550345.a n = (A054147 n : ℚ)

end A054147

/-! ## A054147.P1405037113998933414

`3*n*A007068(2*n+1)/4`
-/

namespace A054147.P1405037113998933414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((n : ℚ) * ((A007068 (2 * n + 1) : ℚ) / 4))

end

end A054147.P1405037113998933414

namespace A054147

/-- `3*n*A007068(2*n+1)/4` -/
def P1405037113998933414.Spec : Prop :=
  ∀ n, P1405037113998933414.a n = (A054147 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1405037113998933414.correct : P1405037113998933414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054147] [A054147.P1405037113998933414.a, A054147.P4851139862118195362.a] [A007068, A007068.P13868158098468142425.a]

end A054147

/-! ## A054147.P8432935846475971342

`A054148(n)-A003480(n)`
-/

namespace A054147.P8432935846475971342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054148 n - A003480 n

end

end A054147.P8432935846475971342

namespace A054147

/-- `A054148(n)-A003480(n)` -/
def P8432935846475971342.Spec : Prop :=
  ∀ n, P8432935846475971342.a n = A054147 n

/-- Found by the tactic `unfold_references`. -/
theorem P8432935846475971342.correct : P8432935846475971342.Spec := by
  intro n
  simp only [A054147, Nat.add_sub_cancel, A054147.P8432935846475971342.a, A054147.P4851139862118195362.a, A003480, A003480.P4618945227281260986.a, A054148, A054148.P7291168594695174351.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054147

/-! ## A054147.P5341803321261342968

`∑[A054146(n)+A054145(n)]`
-/

namespace A054147.P5341803321261342968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054146 n + A054145 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054147.P5341803321261342968

namespace A054147

/-- `∑[A054146(n)+A054145(n)]` -/
def P5341803321261342968.Spec : Prop :=
  ∀ n, P5341803321261342968.a n = A054147 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5341803321261342968.correct : P5341803321261342968.Spec := by
  sequence_tactic Tactics.window7_closers_references [A054147] [A054147.P5341803321261342968.f1, A054147.P5341803321261342968.a, A054147.P4851139862118195362.a] [A054145, A054145.P4401512927213230967.a, A054146, A054146.P10377957314755391080.a]

end A054147

/-! ## A054147.P15755863612663157492

`A181292(n)+∑[A054145(n)]`
-/

namespace A054147.P15755863612663157492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054145 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181292 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054147.P15755863612663157492

namespace A054147

/-- `A181292(n)+∑[A054145(n)]` -/
def P15755863612663157492.Spec : Prop :=
  ∀ n, P15755863612663157492.a n = A054147 n

end A054147

/-! ## A054147.P4051448273516391131

`A003480(n)/2*A008585(n)`
-/

namespace A054147.P4051448273516391131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003480 n : ℚ) / 2 * (A008585 n : ℚ)

end

end A054147.P4051448273516391131

namespace A054147

/-- `A003480(n)/2*A008585(n)` -/
def P4051448273516391131.Spec : Prop :=
  ∀ n, P4051448273516391131.a n = (A054147 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4051448273516391131.correct : P4051448273516391131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054147] [A054147.P4051448273516391131.a, A054147.P4851139862118195362.a] [A003480, A003480.P4618945227281260986.a, A008585, A008585.P13732812384316341435.a]

end A054147

/-! ## A054147.P17740633177552340531

`A007070(n)/4*A008585(n)`
-/

namespace A054147.P17740633177552340531
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007070 n : ℚ) / 4 * (A008585 n : ℚ)

end

end A054147.P17740633177552340531

namespace A054147

/-- `A007070(n)/4*A008585(n)` -/
def P17740633177552340531.Spec : Prop :=
  ∀ n, P17740633177552340531.a n = (A054147 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17740633177552340531.correct : P17740633177552340531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054147] [A054147.P17740633177552340531.a, A054147.P4851139862118195362.a] [A007070, A007070.P13442380677436507997.a, A008585, A008585.P13732812384316341435.a]

end A054147

/-! ## A054147.P11131318443332222797

`A007070(n)/8*A008588(n)`
-/

namespace A054147.P11131318443332222797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007070 n : ℚ) / 8 * (A008588 n : ℚ)

end

end A054147.P11131318443332222797

namespace A054147

/-- `A007070(n)/8*A008588(n)` -/
def P11131318443332222797.Spec : Prop :=
  ∀ n, P11131318443332222797.a n = (A054147 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11131318443332222797.correct : P11131318443332222797.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054147] [A054147.P11131318443332222797.a, A054147.P4851139862118195362.a] [A007070, A007070.P13442380677436507997.a, A008588, A008588.P12386450284809463491.a]

end A054147

/-!
# A054148: T(2n+1,n), array T as in A054144.

The programs for A054148, the canonical program `A054148.P7291168594695174351` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054148 has offset 0).

The definition of A054148 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 184 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054148.P8873336643394811189

`(3*n+2)/2*A003480(n)`
-/

namespace A054148.P8873336643394811189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n + 2 : ℚ) / 2 * (A003480 n : ℚ)

end

end A054148.P8873336643394811189

namespace A054148

/-- `(3*n+2)/2*A003480(n)` -/
def P8873336643394811189.Spec : Prop :=
  ∀ n, P8873336643394811189.a n = (A054148 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8873336643394811189.correct : P8873336643394811189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054148] [A054148.P8873336643394811189.a, A054148.P7291168594695174351.a] [A003480, A003480.P4618945227281260986.a, A054147, A054147.P4851139862118195362.a]

end A054148

/-! ## A054148.P7291168594695174351

`A054147(n)+A003480(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054148

/-- `A054147(n)+A003480(n)` -/
def P7291168594695174351.Spec : Prop :=
  ∀ n, P7291168594695174351.a n = A054148 n

theorem P7291168594695174351.correct : P7291168594695174351.Spec := by
  intro n
  simp only [A054148]

end A054148

/-! ## A054148.P14448975848356800531

`A003480(n)+3*A181292(n)`
-/

namespace A054148.P14448975848356800531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003480 n + 3 * A181292 n

end

end A054148.P14448975848356800531

namespace A054148

/-- `A003480(n)+3*A181292(n)` -/
def P14448975848356800531.Spec : Prop :=
  ∀ n, P14448975848356800531.a n = A054148 n

end A054148

/-! ## A054148.P18315934799979904002

`A003480(n)/2*A016789(n)`
-/

namespace A054148.P18315934799979904002
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003480 n : ℚ) / 2 * (A016789 n : ℚ)

end

end A054148.P18315934799979904002

namespace A054148

/-- `A003480(n)/2*A016789(n)` -/
def P18315934799979904002.Spec : Prop :=
  ∀ n, P18315934799979904002.a n = (A054148 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18315934799979904002.correct : P18315934799979904002.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054148] [A054148.P18315934799979904002.a, A054148.P7291168594695174351.a] [A003480, A003480.P4618945227281260986.a, A016789, A016789.P8277564872725303677.a, A054147, A054147.P4851139862118195362.a]

end A054148

/-! ## A054148.P7936221600784724621

`ceil(A007070(n)/4*A016789(n))`
-/

namespace A054148.P7936221600784724621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007070 n : ℚ) / 4 * (A016789 n : ℚ)⌉

end

end A054148.P7936221600784724621

namespace A054148

/-- `ceil(A007070(n)/4*A016789(n))` -/
def P7936221600784724621.Spec : Prop :=
  ∀ n, P7936221600784724621.a n = A054148 n

end A054148

/-! ## A054148.P8611323588202742344

`(A016777(n)+1)*A003480(n)/2`
-/

namespace A054148.P8611323588202742344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016777 n + 1 : ℚ) * ((A003480 n : ℚ) / 2)

end

end A054148.P8611323588202742344

namespace A054148

/-- `(A016777(n)+1)*A003480(n)/2` -/
def P8611323588202742344.Spec : Prop :=
  ∀ n, P8611323588202742344.a n = (A054148 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8611323588202742344.correct : P8611323588202742344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054148] [A054148.P8611323588202742344.a, A054148.P7291168594695174351.a] [A003480, A003480.P4618945227281260986.a, A016777, A016777.P9931792138852554157.a, A054147, A054147.P4851139862118195362.a]

end A054148

/-! ## A054148.P4958641600759225056

`A007070(n)/4*A016789(n)*A075117(A000217(n))`
-/

namespace A054148.P4958641600759225056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007070 n : ℚ) / 4 * (A016789 n : ℚ) * (A075117 (A000217 n).toNat : ℚ)

end

end A054148.P4958641600759225056

namespace A054148

/-- `A007070(n)/4*A016789(n)*A075117(A000217(n))` -/
def P4958641600759225056.Spec : Prop :=
  ∀ n, P4958641600759225056.a n = (A054148 n : ℚ)

end A054148

/-! ## A054148.P13222980612117523956

`A053199(∑[4*n])`
-/

namespace A054148.P13222980612117523956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053199 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054148.P13222980612117523956

namespace A054148

/-- `A053199(∑[4*n])` -/
def P13222980612117523956.Spec : Prop :=
  ∀ n, P13222980612117523956.a n = A054148 n

end A054148

/-! ## A054148.P291147053212387952

`A054144(A056220(n+1))`
-/

namespace A054148.P291147053212387952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054144 (A056220 (n + 1)).toNat

end

end A054148.P291147053212387952

namespace A054148

/-- `A054144(A056220(n+1))` -/
def P291147053212387952.Spec : Prop :=
  ∀ n, P291147053212387952.a n = A054148 n

end A054148

/-!
# A054149: T(2n-1,n), array T as in A054144.

The programs for A054149, the canonical program `A054149.P7132182223608226584` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054149 has offset 1).

The definition of A054149 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 182 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054149.P207206135347663002

`ogf((1+6x-8x^2+2x^3)/(1-8x+20x^2-16x^3+4x^4))`
-/

namespace A054149.P207206135347663002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -8, 2] [1, -8, 20, -16, 4] n

end

end A054149.P207206135347663002

namespace A054149

/-- `ogf((1+6x-8x^2+2x^3)/(1-8x+20x^2-16x^3+4x^4))` -/
def P207206135347663002.Spec : Prop :=
  ∀ n, P207206135347663002.a n = A054149 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P207206135347663002.correct : P207206135347663002.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054149, Nat.add_sub_cancel, A054149.P207206135347663002.a, A054149.P7132182223608226584.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A054149

/-! ## A054149.P7132182223608226584

`8*a(n-1)-20*a(n-2)+16*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=14, a(2)=84, a(3)=410`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054149

/-- `8*a(n-1)-20*a(n-2)+16*a(n-3)-4*a(n-4)` -/
def P7132182223608226584.Spec : Prop :=
  ∀ n, P7132182223608226584.a n = A054149 (n + 1)

theorem P7132182223608226584.correct : P7132182223608226584.Spec := by
  intro n
  simp only [A054149, Nat.add_sub_cancel]

end A054149

/-! ## A054149.P1322092865489720122

`A054147(1+n)-A020727(n)`
-/

namespace A054149.P1322092865489720122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054147 (1 + n) - A020727 n

end

end A054149.P1322092865489720122

namespace A054149

/-- `A054147(1+n)-A020727(n)` -/
def P1322092865489720122.Spec : Prop :=
  ∀ n, P1322092865489720122.a n = A054149 (n + 1)

end A054149

/-! ## A054149.P5982158587949352507

`A016777(n)/2*A020727(n)`
-/

namespace A054149.P5982158587949352507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016777 n : ℚ) / 2 * (A020727 n : ℚ)

end

end A054149.P5982158587949352507

namespace A054149

/-- `A016777(n)/2*A020727(n)` -/
def P5982158587949352507.Spec : Prop :=
  ∀ n, P5982158587949352507.a n = (A054149 (n + 1) : ℚ)

end A054149

/-! ## A054149.P17436434287780223631

`A054147(n+1)-A003480(n+1)`
-/

namespace A054149.P17436434287780223631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054147 (n + 1) - A003480 (n + 1)

end

end A054149.P17436434287780223631

namespace A054149

/-- `A054147(n+1)-A003480(n+1)` -/
def P17436434287780223631.Spec : Prop :=
  ∀ n, P17436434287780223631.a n = A054149 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17436434287780223631.correct : P17436434287780223631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054149] [A054149.P17436434287780223631.a, A054149.P7132182223608226584.a] [A003480, A003480.P4618945227281260986.a, A054147, A054147.P4851139862118195362.a]

end A054149

/-! ## A054149.P2897858230224950532

`A003480(n+1)/2*A016777(n)`
-/

namespace A054149.P2897858230224950532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003480 (n + 1) : ℚ) / 2 * (A016777 n : ℚ)

end

end A054149.P2897858230224950532

namespace A054149

/-- `A003480(n+1)/2*A016777(n)` -/
def P2897858230224950532.Spec : Prop :=
  ∀ n, P2897858230224950532.a n = (A054149 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2897858230224950532.correct : P2897858230224950532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054149] [A054149.P2897858230224950532.a, A054149.P7132182223608226584.a] [A003480, A003480.P4618945227281260986.a, A016777, A016777.P9931792138852554157.a]

end A054149

/-! ## A054149.P11703646026886716219

`A007070(n+1)/4*A016777(n)`
-/

namespace A054149.P11703646026886716219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007070 (n + 1) : ℚ) / 4 * (A016777 n : ℚ)

end

end A054149.P11703646026886716219

namespace A054149

/-- `A007070(n+1)/4*A016777(n)` -/
def P11703646026886716219.Spec : Prop :=
  ∀ n, P11703646026886716219.a n = (A054149 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11703646026886716219.correct : P11703646026886716219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054149] [A054149.P11703646026886716219.a, A054149.P7132182223608226584.a] [A007070, A007070.P13442380677436507997.a, A016777, A016777.P9931792138852554157.a]

end A054149

/-! ## A054149.P7594730961694089866

`A003480(n+1)/2*Δ[A000326(n)]`
-/

namespace A054149.P7594730961694089866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003480 (n + 1) : ℚ) / 2 * (f1 (n + 1) - f1 n : ℚ)

end

end A054149.P7594730961694089866

namespace A054149

/-- `A003480(n+1)/2*Δ[A000326(n)]` -/
def P7594730961694089866.Spec : Prop :=
  ∀ n, P7594730961694089866.a n = (A054149 (n + 1) : ℚ)

end A054149

/-! ## A054149.P1827050331780803401

`A054148(n+1)-2*A003480(n+1)`
-/

namespace A054149.P1827050331780803401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054148 (n + 1) - 2 * A003480 (n + 1)

end

end A054149.P1827050331780803401

namespace A054149

/-- `A054148(n+1)-2*A003480(n+1)` -/
def P1827050331780803401.Spec : Prop :=
  ∀ n, P1827050331780803401.a n = A054149 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1827050331780803401.correct : P1827050331780803401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054149] [A054149.P1827050331780803401.a, A054149.P7132182223608226584.a] [A003480, A003480.P4618945227281260986.a, A054148, A054148.P7291168594695174351.a, A054147, A054147.P4851139862118195362.a]

end A054149

/-! ## A054149.P6160846247887341081

`A181292(n+1)+n*A003480(n+1)`
-/

namespace A054149.P6160846247887341081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181292 (n + 1) + (n : ℤ) * A003480 (n + 1)

end

end A054149.P6160846247887341081

namespace A054149

/-- `A181292(n+1)+n*A003480(n+1)` -/
def P6160846247887341081.Spec : Prop :=
  ∀ n, P6160846247887341081.a n = A054149 (n + 1)

end A054149

/-! ## A054149.P18020703953294968492

`A054147(n+1)+A054147(n+1)-A054148(n+1)`
-/

namespace A054149.P18020703953294968492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054147 (n + 1) + (A054147 (n + 1) - A054148 (n + 1))

end

end A054149.P18020703953294968492

namespace A054149

/-- `A054147(n+1)+A054147(n+1)-A054148(n+1)` -/
def P18020703953294968492.Spec : Prop :=
  ∀ n, P18020703953294968492.a n = A054149 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18020703953294968492.correct : P18020703953294968492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054149] [A054149.P18020703953294968492.a, A054149.P7132182223608226584.a] [A054147, A054147.P4851139862118195362.a, A054148, A054148.P7291168594695174351.a, A003480, A003480.P4618945227281260986.a]

end A054149

/-! ## A054149.P15862466308653756031

`2*A054147(n+1)-A054148(n+1)`
-/

namespace A054149.P15862466308653756031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054147 (n + 1) - A054148 (n + 1)

end

end A054149.P15862466308653756031

namespace A054149

/-- `2*A054147(n+1)-A054148(n+1)` -/
def P15862466308653756031.Spec : Prop :=
  ∀ n, P15862466308653756031.a n = A054149 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15862466308653756031.correct : P15862466308653756031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054149] [A054149.P15862466308653756031.a, A054149.P7132182223608226584.a] [A054147, A054147.P4851139862118195362.a, A054148, A054148.P7291168594695174351.a, A003480, A003480.P4618945227281260986.a]

end A054149

/-!
# A054150: Number of positive integers <= 2^n of the form x^2 + 5*y^2.

The programs for A054150, there is no canonical definition to state claims against.
-/

/-! ## A054150.P12504827422249707505

`fp[log2(A020669(n+2))]`
-/

namespace A054150.P12504827422249707505
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020669 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054150.P12504827422249707505

/-! ## A054150.P10967848559345275252

`A024417(A292322(n))`
-/

namespace A054150.P10967848559345275252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A292322 n).toNat

end

end A054150.P10967848559345275252

/-! ## A054150.P9980268620010371380

`round(log(A018077(A018077(n))))`
-/

namespace A054150.P9980268620010371380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A018077 (A018077 n).toNat : ℝ))

end

end A054150.P9980268620010371380

/-! ## A054150.P3769624981141015800

`A226762(∑[A018487(n+1)])`
-/

namespace A054150.P3769624981141015800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018487 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A054150.P3769624981141015800

/-! ## A054150.P7631596501151059970

`A003005(A255937(n))`
-/

namespace A054150.P7631596501151059970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003005 (A255937 n).toNat

end

end A054150.P7631596501151059970

/-!
# A054151: Number of positive integers <= 2^n of form x^2 + 7 y^2.

The programs for A054151, there is no canonical definition to state claims against.
-/

/-! ## A054151.P2644318113707328970

`fp[log2(A020670(n+2))]`
-/

namespace A054151.P2644318113707328970
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020670 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054151.P2644318113707328970

/-! ## A054151.P4941375357262980099

`A280951(∑[record[A069345(n+1)]])`
-/

namespace A054151.P4941375357262980099
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069345 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280951 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A054151.P4941375357262980099

/-! ## A054151.P3521342958290529185

`A000196(A001471(n))+A000045(n+1)`
-/

namespace A054151.P3521342958290529185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A001471 n).toNat + A000045 (n + 1)

end

end A054151.P3521342958290529185

/-! ## A054151.P1637406001869971775

`A003059(A001470(n))+A000071(n+1)`
-/

namespace A054151.P1637406001869971775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A001470 n).toNat + A000071 (n + 1)

end

end A054151.P1637406001869971775

/-! ## A054151.P13425190812131129676

`A000194(A052899(n))`
-/

namespace A054151.P13425190812131129676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A052899 n).toNat

end

end A054151.P13425190812131129676

/-!
# A054152: Number of positive integers <= 2^n of form x^2 + 8 y^2.

The programs for A054152, there is no canonical definition to state claims against.
-/

/-! ## A054152.P12061661889340671866

`fp[log2(A020671(n+2))]`
-/

namespace A054152.P12061661889340671866
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020671 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054152.P12061661889340671866

/-! ## A054152.P5072734919108879300

`A261104(∑[A318899(n+3)])`
-/

namespace A054152.P5072734919108879300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318899 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A054152.P5072734919108879300

/-! ## A054152.P9713289467747856187

`A193832(A148315(n)+A025431(n))`
-/

namespace A054152.P9713289467747856187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193832 (A148315 n + A025431 n).toNat

end

end A054152.P9713289467747856187

/-! ## A054152.P16847790117123023618

`A000006(A361270(n)+A057513(n))`
-/

namespace A054152.P16847790117123023618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A361270 n + A057513 n).toNat

end

end A054152.P16847790117123023618

/-! ## A054152.P7178900671724205106

`A185283(A185292(n)+A148788(n))`
-/

namespace A054152.P7178900671724205106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185283 (A185292 n + A148788 n).toNat

end

end A054152.P7178900671724205106

/-!
# A054153: Number of positive integers <= 2^n of form x^2 + 9 y^2.

The programs for A054153, there is no canonical definition to state claims against.
-/

/-! ## A054153.P8497959579562190311

`fp[log2(A020672(n+2))]`
-/

namespace A054153.P8497959579562190311
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020672 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054153.P8497959579562190311

/-! ## A054153.P9470200132724764243

`A010101(n+1)+1-A344610(2*n+1)`
-/

namespace A054153.P9470200132724764243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010101 (n + 1) + 1 - A344610 (2 * n + 1)

end

end A054153.P9470200132724764243

/-! ## A054153.P5975301904391176518

`A004526(n)+A003984(A322294(n))`
-/

namespace A054153.P5975301904391176518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + A003984 (A322294 n).toNat

end

end A054153.P5975301904391176518

/-! ## A054153.P2794276625283726679

`A322132(n)+A170980(A114298(n))`
-/

namespace A054153.P2794276625283726679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322132 n + A170980 (A114298 n).toNat

end

end A054153.P2794276625283726679

/-! ## A054153.P9264233799985202695

`xor(A304912(n), A352514(A304912(n)))`
-/

namespace A054153.P9264233799985202695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A304912 n) (A352514 (A304912 n).toNat)

end

end A054153.P9264233799985202695

/-!
# A054154: Moebius transform of A001037 (starting at term 0).

The programs for A054154, the canonical program `A054154.P14939316349495369977` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054154 has offset 0).

The definition of A054154 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054154.P14939316349495369977

`∑{d}[n+1, A001037(#-1)*A008683((n+1)/#)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A054154

/-- `∑{d}[n+1, A001037(#-1)*A008683((n+1)/#)]` -/
def P14939316349495369977.Spec : Prop :=
  ∀ n, P14939316349495369977.a n = A054154 n

theorem P14939316349495369977.correct : P14939316349495369977.Spec := by
  intro n
  simp only [A054154]

end A054154

/-! ## A054154.P2858100774383408441

`∑{d}[n+1, A007427(#)*A054080((n+1)/#-1)]`
-/

namespace A054154.P2858100774383408441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A054080 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054154.P2858100774383408441

namespace A054154

/-- `∑{d}[n+1, A007427(#)*A054080((n+1)/#-1)]` -/
def P2858100774383408441.Spec : Prop :=
  ∀ n, P2858100774383408441.a n = A054154 n

end A054154

/-! ## A054154.P5391667177568661595

`A072088(A059076(n))+A054160(n)`
-/

namespace A054154.P5391667177568661595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A059076 n).toNat + A054160 n

end

end A054154.P5391667177568661595

namespace A054154

/-- `A072088(A059076(n))+A054160(n)` -/
def P5391667177568661595.Spec : Prop :=
  ∀ n, P5391667177568661595.a n = A054154 n

end A054154

/-! ## A054154.P12523818983031854814

`A059076(A004917(n+1))+A054160(n)`
-/

namespace A054154.P12523818983031854814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059076 (A004917 (n + 1)).toNat + A054160 n

end

end A054154.P12523818983031854814

namespace A054154

/-- `A059076(A004917(n+1))+A054160(n)` -/
def P12523818983031854814.Spec : Prop :=
  ∀ n, P12523818983031854814.a n = A054154 n

end A054154

/-! ## A054154.P12395448897924251699

`A002024(A384072(n))-A010888(n)`
-/

namespace A054154.P12395448897924251699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A384072 n).toNat - A010888 n

end

end A054154.P12395448897924251699

namespace A054154

/-- `A002024(A384072(n))-A010888(n)` -/
def P12395448897924251699.Spec : Prop :=
  ∀ n, P12395448897924251699.a n = A054154 n

end A054154

/-!
# A054155: Inverse Moebius transform of A000029 (starting at term 0).

The programs for A054155, the canonical program `A054155.P12944308435037020564` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054155 has offset 0).

The definition of A054155 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054155.P12944308435037020564

`∑{d}[1+n, A000029(#-1)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A054155

/-- `∑{d}[1+n, A000029(#-1)]` -/
def P12944308435037020564.Spec : Prop :=
  ∀ n, P12944308435037020564.a n = A054155 n

theorem P12944308435037020564.correct : P12944308435037020564.Spec := by
  intro n
  simp only [A054155]

end A054155

/-! ## A054155.P10430332965364799773

`∑{d}[n+1, A000005(#)*A054156((n+1)/#-1)]`
-/

namespace A054155.P10430332965364799773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A054156 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054155.P10430332965364799773

namespace A054155

/-- `∑{d}[n+1, A000005(#)*A054156((n+1)/#-1)]` -/
def P10430332965364799773.Spec : Prop :=
  ∀ n, P10430332965364799773.a n = A054155 n

end A054155

/-! ## A054155.P15107730252333503929

`∑{d}[n+1, A054156(#-1)*A179942((n+1)/#)]`
-/

namespace A054155.P15107730252333503929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054156 (d - 1) * A179942 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054155.P15107730252333503929

namespace A054155

/-- `∑{d}[n+1, A054156(#-1)*A179942((n+1)/#)]` -/
def P15107730252333503929.Spec : Prop :=
  ∀ n, P15107730252333503929.a n = A054155 n

end A054155

/-! ## A054155.P8238266989251366073

`A054058(A004917(n+1))-A059076(n)`
-/

namespace A054155.P8238266989251366073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054058 (A004917 (n + 1)).toNat - A059076 n

end

end A054155.P8238266989251366073

namespace A054155

/-- `A054058(A004917(n+1))-A059076(n)` -/
def P8238266989251366073.Spec : Prop :=
  ∀ n, P8238266989251366073.a n = A054155 n

end A054155

/-! ## A054155.P14856791804574721571

`A001065(A082217(n+1))+A000029(n)`
-/

namespace A054155.P14856791804574721571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A082217 (n + 1)).toNat + A000029 n

end

end A054155.P14856791804574721571

namespace A054155

/-- `A001065(A082217(n+1))+A000029(n)` -/
def P14856791804574721571.Spec : Prop :=
  ∀ n, P14856791804574721571.a n = A054155 n

end A054155

/-!
# A054156: Moebius transform of A000029 (starting at term 0).

The programs for A054156, the canonical program `A054156.P13461329148621851711` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054156 has offset 0).

The definition of A054156 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054156.P13461329148621851711

`∑{d}[n+1, A000029(#-1)*A008683((n+1)/#)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A054156

/-- `∑{d}[n+1, A000029(#-1)*A008683((n+1)/#)]` -/
def P13461329148621851711.Spec : Prop :=
  ∀ n, P13461329148621851711.a n = A054156 n

theorem P13461329148621851711.correct : P13461329148621851711.Spec := by
  intro n
  simp only [A054156]

end A054156

/-! ## A054156.P8550885371786975017

`∑{d}[n+1, A007427(#)*A054155((n+1)/#-1)]`
-/

namespace A054156.P8550885371786975017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A054155 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054156.P8550885371786975017

namespace A054156

/-- `∑{d}[n+1, A007427(#)*A054155((n+1)/#-1)]` -/
def P8550885371786975017.Spec : Prop :=
  ∀ n, P8550885371786975017.a n = A054156 n

end A054156

/-! ## A054156.P3814629819292185724

`A054079(A004917(n+1))-A059076(n)`
-/

namespace A054156.P3814629819292185724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054079 (A004917 (n + 1)).toNat - A059076 n

end

end A054156.P3814629819292185724

namespace A054156

/-- `A054079(A004917(n+1))-A059076(n)` -/
def P3814629819292185724.Spec : Prop :=
  ∀ n, P3814629819292185724.a n = A054156 n

end A054156

/-!
# A054157: Number of positive integers <= 2^n of form 2 x^2 + 7 y^2.

The programs for A054157, there is no canonical definition to state claims against.
-/

/-! ## A054157.P9083988185785525483

`fp[log2(A020675(n+2))]`
-/

namespace A054157.P9083988185785525483
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020675 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054157.P9083988185785525483

/-! ## A054157.P5895491860221912188

`A003056(A000081(n)*A361860(n+1))`
-/

namespace A054157.P5895491860221912188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A000081 n * A361860 (n + 1)).toNat

end

end A054157.P5895491860221912188

/-! ## A054157.P16154760186929407222

`A277194(round(A279277(n+1)/A001612(n)))`
-/

namespace A054157.P16154760186929407222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277194 (SequenceMachineLib.roundAway ((A279277 (n + 1) : ℚ) / (A001612 n : ℚ))).toNat

end

end A054157.P16154760186929407222

/-! ## A054157.P3609721173681771114

`A085141(A148540(n+1))`
-/

namespace A054157.P3609721173681771114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085141 (A148540 (n + 1)).toNat

end

end A054157.P3609721173681771114

/-! ## A054157.P1109842620024246525

`A259361(A148234(n+1))`
-/

namespace A054157.P1109842620024246525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A148234 (n + 1)).toNat

end

end A054157.P1109842620024246525

/-!
# A054158: Inverse Moebius transform of A001371 (starting at term 0).

The programs for A054158, there is no canonical definition to state claims against.
-/

/-! ## A054158.P6216612372969607626

`∑{d}[1+n, A001371(#-1)]`
-/

namespace A054158.P6216612372969607626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001371 (d - 1)

end

end A054158.P6216612372969607626

/-! ## A054158.P13751811647641234405

`∑{d}[n+1, A000005(#)*A054160((n+1)/#-1)]`
-/

namespace A054158.P13751811647641234405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A054160 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054158.P13751811647641234405

/-! ## A054158.P13015291227698463556

`∑{d}[n+1, A054160(#-1)*A179942((n+1)/#)]`
-/

namespace A054158.P13015291227698463556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054160 (d - 1) * A179942 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054158.P13015291227698463556

/-! ## A054158.P5307980016804750322

`∑{d}[n+1, A276550(A212342(#))]`
-/

namespace A054158.P5307980016804750322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A276550 (A212342 d).toNat

end

end A054158.P5307980016804750322

/-! ## A054158.P15208522628499444747

`A054080(n)-A072088(A059076(n))`
-/

namespace A054158.P15208522628499444747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054080 n - A072088 (A059076 n).toNat

end

end A054158.P15208522628499444747

/-!
# A054159: Number of positive integers <= 2^n of form 2 x^2 + 9 y^2.

The programs for A054159, there is no canonical definition to state claims against.
-/

/-! ## A054159.P13437616398997740979

`fp[log2(A020676(n+2))]`
-/

namespace A054159.P13437616398997740979
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020676 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054159.P13437616398997740979

/-! ## A054159.P3868264369840635519

`A000196(A295873(n)-(-1)^∑{e}[n+1, #])`
-/

namespace A054159.P3868264369840635519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A295873 n - (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)).toNat

end

end A054159.P3868264369840635519

/-! ## A054159.P14628627570336996615

`A003056(A000108(n)-A006505(n))`
-/

namespace A054159.P14628627570336996615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A000108 n - A006505 n).toNat

end

end A054159.P14628627570336996615

/-! ## A054159.P10784304381210127871

`A003056(A000108(n))-A014374(n)`
-/

namespace A054159.P10784304381210127871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A000108 n).toNat - A014374 n

end

end A054159.P10784304381210127871

/-! ## A054159.P17054416616326005222

`A180447(A050181(n))`
-/

namespace A054159.P17054416616326005222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180447 (A050181 n).toNat

end

end A054159.P17054416616326005222

/-!
# A054160: Moebius transform of A001371 (starting at term 0).

The programs for A054160, there is no canonical definition to state claims against.
-/

/-! ## A054160.P15049859359254131731

`∑{d}[n+1, A001371(#-1)*A008683((n+1)/#)]`
-/

namespace A054160.P15049859359254131731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001371 (d - 1) * A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054160.P15049859359254131731

/-! ## A054160.P14843593427022772954

`∑{d}[n+1, A007427(#)*A054158((n+1)/#-1)]`
-/

namespace A054160.P14843593427022772954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A054158 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054160.P14843593427022772954

/-! ## A054160.P128085343497863510

`A054154(n)-A072088(A059076(n))`
-/

namespace A054160.P128085343497863510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054154 n - A072088 (A059076 n).toNat

end

end A054160.P128085343497863510

/-! ## A054160.P13990589125629749561

`A054154(A004917(n+1))-A059076(n)`
-/

namespace A054160.P13990589125629749561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054154 (A004917 (n + 1)).toNat - A059076 n

end

end A054160.P13990589125629749561

/-! ## A054160.P3531474505157857664

`A054154(A004917(n+1))+A054158(n)-A054080(n)`
-/

namespace A054160.P3531474505157857664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054154 (A004917 (n + 1)).toNat + (A054158 n - A054080 n)

end

end A054160.P3531474505157857664

/-!
# A054161: Number of positive integers <= 2^n of form 3 x^2 + 3 y^2.

The programs for A054161, there is no canonical definition to state claims against.
-/

/-! ## A054161.P17607001338874357153

`∑[A135662(A337067(n))]`
-/

namespace A054161.P17607001338874357153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135662 (A337067 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054161.P17607001338874357153

/-! ## A054161.P4621382930204609343

`A261104(A299167(n)-1)`
-/

namespace A054161.P4621382930204609343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (A299167 n - 1).toNat

end

end A054161.P4621382930204609343

/-! ## A054161.P7803164186940432857

`A003056(A090826(n-char[1]))`
-/

namespace A054161.P7803164186940432857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A090826 (n - (if ∃ j, f1 j = n then 1 else 0))).toNat

end

end A054161.P7803164186940432857

/-! ## A054161.P7745298798383113210

`A184415(a(n-1)+1)-A002264(n)` with `a(0)=0, a(1)=0`
-/

namespace A054161.P7745298798383113210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  A184415 (a (n - 1) + 1).toNat - A002264 n

end

end A054161.P7745298798383113210

/-!
# A054162: Number of positive integers <= 2^n of form 3 x^2 + 5 y^2.

The programs for A054162, there is no canonical definition to state claims against.
-/

/-! ## A054162.P14046433200977672869

`fp[log2(A020678(n+2))]`
-/

namespace A054162.P14046433200977672869
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020678 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054162.P14046433200977672869

/-! ## A054162.P5650106992238044753

`A057354(A113863(n+1))+A057354(n)`
-/

namespace A054162.P5650106992238044753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (A113863 (n + 1)).toNat + A057354 n

end

end A054162.P5650106992238044753

/-! ## A054162.P9024645419729211189

`A335235(A169986(n))-A022865(n+1)`
-/

namespace A054162.P9024645419729211189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335235 (A169986 n).toNat - A022865 (n + 1)

end

end A054162.P9024645419729211189

/-! ## A054162.P13314523272643328061

`A072292(C(A246655(n+1), A000009(n)))`
-/

namespace A054162.P13314523272643328061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072292 (Nat.choose (A246655 (n + 1)).toNat (A000009 n).toNat)

end

end A054162.P13314523272643328061

/-!
# A054163: Number of positive integers <= 2^n of form 3 x^2 + 6 y^2.

The programs for A054163, there is no canonical definition to state claims against.
-/

/-! ## A054163.P15298978688008821632

`A108296(n)-A103451(A339017(n))`
-/

namespace A054163.P15298978688008821632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108296 n - A103451 (A339017 n).toNat

end

end A054163.P15298978688008821632

/-! ## A054163.P5280728601657406622

`A108296(n)-A084681(A324415(n+1)+1)`
-/

namespace A054163.P5280728601657406622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108296 n - A084681 (A324415 (n + 1) + 1).toNat

end

end A054163.P5280728601657406622

/-! ## A054163.P8771410252943406344

`floor(record[A255122(n+1)/5])`
-/

namespace A054163.P8771410252943406344
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255122 (n + 1) : ℚ) / 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌋

end

end A054163.P8771410252943406344

/-! ## A054163.P2747606700614276246

`ceil(log(A079969(A079969(n))))`
-/

namespace A054163.P2747606700614276246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A079969 (A079969 n).toNat : ℝ)⌉

end

end A054163.P2747606700614276246

/-! ## A054163.P3316294067785396695

`A172471(A148770(n)-A000108(n))`
-/

namespace A054163.P3316294067785396695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A148770 n - A000108 n).toNat

end

end A054163.P3316294067785396695

/-!
# A054164: Number of positive integers <= 2^n of form 3 x^2 + 7 y^2.

The programs for A054164, there is no canonical definition to state claims against.
-/

/-! ## A054164.P5014862605747202932

`fp[log2(A020679(n+2))]`
-/

namespace A054164.P5014862605747202932
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020679 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054164.P5014862605747202932

/-! ## A054164.P17959406915261831569

`A098357(A002220(n+2))`
-/

namespace A054164.P17959406915261831569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098357 (A002220 (n + 2)).toNat

end

end A054164.P17959406915261831569

/-! ## A054164.P17886502125442289581

`A000196(∑[xor(1, A054392(n))])`
-/

namespace A054164.P17886502125442289581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A054392 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A054164.P17886502125442289581

/-! ## A054164.P13618093009119711701

`A094683(floor(3^(n-1))+1)-A165045(2*(n+1))`
-/

namespace A054164.P13618093009119711701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094683 (⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + 1).toNat - A165045 (2 * (n + 1))

end

end A054164.P13618093009119711701

/-! ## A054164.P12354280833553276407

`A003056(A135310(n)-A124540(n))`
-/

namespace A054164.P12354280833553276407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A135310 n - A124540 n).toNat

end

end A054164.P12354280833553276407

/-!
# A054165: Number of positive integers <= 2^n of form 3 x^2 + 8 y^2.

The programs for A054165, there is no canonical definition to state claims against.
-/

/-! ## A054165.P13101858304482725921

`fp[log2(A020680(n+2))]`
-/

namespace A054165.P13101858304482725921
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020680 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054165.P13101858304482725921

/-! ## A054165.P5383821821372298538

`A036378(n)-A336569(A292258(n+1))`
-/

namespace A054165.P5383821821372298538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036378 n - A336569 (A292258 (n + 1)).toNat

end

end A054165.P5383821821372298538

/-! ## A054165.P6423622904582851005

`A162145(n+1)-A355912(A087980(n+1))`
-/

namespace A054165.P6423622904582851005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162145 (n + 1) - A355912 (A087980 (n + 1)).toNat

end

end A054165.P6423622904582851005

/-! ## A054165.P16475734080846336744

`floor(A275491(n+3)/12)`
-/

namespace A054165.P16475734080846336744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A275491 (n + 3) : ℚ) / 12⌋

end

end A054165.P16475734080846336744

/-! ## A054165.P18202009631224897055

`A339186(A148667(n))`
-/

namespace A054165.P18202009631224897055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339186 (A148667 n).toNat

end

end A054165.P18202009631224897055

/-!
# A054166: Number of positive integers <= 2^n of form 3 x^2 + 9 y^2.

The programs for A054166, there is no canonical definition to state claims against.
-/

/-! ## A054166.P9587989983622828929

`fp[log2(A270672(n+2))]`
-/

namespace A054166.P9587989983622828929
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A270672 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054166.P9587989983622828929

/-! ## A054166.P6406944470297808274

`A002024(A148043(n))-A055642(n)`
-/

namespace A054166.P6406944470297808274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A148043 n).toNat - A055642 n

end

end A054166.P6406944470297808274

/-! ## A054166.P10811171210436239519

`A353573(A320745(n+1))+A093368(n+3)`
-/

namespace A054166.P10811171210436239519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353573 (A320745 (n + 1)).toNat + A093368 (n + 3)

end

end A054166.P10811171210436239519

/-! ## A054166.P16917730271827923257

`A057358((A001037(n+1)/(A254667(n+1)-n))^A333807(n+1))`
-/

namespace A054166.P16917730271827923257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057358 (SequenceMachineLib.roundAway (((A001037 (n + 1) : ℚ) / (A254667 (n + 1) - (n : ℤ) : ℚ)) ^ (A333807 (n + 1) : ℤ))).toNat

end

end A054166.P16917730271827923257

/-! ## A054166.P3081312199144027299

`A024327(A087432(n))`
-/

namespace A054166.P3081312199144027299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024327 (A087432 n).toNat

end

end A054166.P3081312199144027299

/-!
# A054167: Number of positive integers <= 2^n of form 3 x^2 + 10 y^2.

The programs for A054167, there is no canonical definition to state claims against.
-/

/-! ## A054167.P6046083999719173688

`fp[log2(A020681(n+2))]`
-/

namespace A054167.P6046083999719173688
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020681 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054167.P6046083999719173688

/-! ## A054167.P8670734501926059859

`A079500(n)-A296773(A266233(n+1))`
-/

namespace A054167.P8670734501926059859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079500 n - A296773 (A266233 (n + 1)).toNat

end

end A054167.P8670734501926059859

/-! ## A054167.P7014500632312448370

`A003056(A219232(n)-A238346(2*n+1))`
-/

namespace A054167.P7014500632312448370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A219232 n - A238346 (2 * n + 1)).toNat

end

end A054167.P7014500632312448370

/-! ## A054167.P4873615048365873746

`A079500(n)-A001030(A273536(3*(n+1)))`
-/

namespace A054167.P4873615048365873746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079500 n - A001030 (A273536 (3 * (n + 1))).toNat

end

end A054167.P4873615048365873746

/-! ## A054167.P10689804311447282039

`A024327(or(A029862(n), A135851(3*n+2)))`
-/

namespace A054167.P10689804311447282039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024327 (Int.lor (A029862 n) (A135851 (3 * n + 2))).toNat

end

end A054167.P10689804311447282039

/-!
# A054168: Inverse Moebius transform of A000013 (starting at term 0).

The programs for A054168, the canonical program `A054168.P10795097897197224784` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054168 has offset 0).

The definition of A054168 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054168.P10795097897197224784

`∑{d}[1+n, A000013(#-1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054168

/-- `∑{d}[1+n, A000013(#-1)]` -/
def P10795097897197224784.Spec : Prop :=
  ∀ n, P10795097897197224784.a n = A054168 n

theorem P10795097897197224784.correct : P10795097897197224784.Spec := by
  intro n
  simp only [A054168]

end A054168

/-! ## A054168.P4737719111148870732

`∑{d}[n+1, A000005(#)*A054170((n+1)/#-1)]`
-/

namespace A054168.P4737719111148870732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A054170 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054168.P4737719111148870732

namespace A054168

/-- `∑{d}[n+1, A000005(#)*A054170((n+1)/#-1)]` -/
def P4737719111148870732.Spec : Prop :=
  ∀ n, P4737719111148870732.a n = A054168 n

end A054168

/-! ## A054168.P4482304115550750759

`∑{d}[n+1, A054170(#-1)*A179942((n+1)/#)]`
-/

namespace A054168.P4482304115550750759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054170 (d - 1) * A179942 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054168.P4482304115550750759

namespace A054168

/-- `∑{d}[n+1, A054170(#-1)*A179942((n+1)/#)]` -/
def P4482304115550750759.Spec : Prop :=
  ∀ n, P4482304115550750759.a n = A054168 n

end A054168

/-! ## A054168.P6278342836502603231

`A316112(A000040(2*(n+1)))+A000045(n)`
-/

namespace A054168.P6278342836502603231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316112 (A000040 (2 * (n + 1))).toNat + A000045 n

end

end A054168.P6278342836502603231

namespace A054168

/-- `A316112(A000040(2*(n+1)))+A000045(n)` -/
def P6278342836502603231.Spec : Prop :=
  ∀ n, P6278342836502603231.a n = A054168 n

end A054168

/-! ## A054168.P14376811777362184696

`A316112(A029743(2*n+1))+A000045(n)`
-/

namespace A054168.P14376811777362184696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316112 (A029743 (2 * n + 1)).toNat + A000045 n

end

end A054168.P14376811777362184696

namespace A054168

/-- `A316112(A029743(2*n+1))+A000045(n)` -/
def P14376811777362184696.Spec : Prop :=
  ∀ n, P14376811777362184696.a n = A054168 n

end A054168

/-!
# A054169: Number of positive integers <= 2^n of form 4 x^2 + 5 y^2.

The programs for A054169, there is no canonical definition to state claims against.
-/

/-! ## A054169.P15464259479789055894

`A000194(∑[∏[(n-1)/a(n-1)+1]]+1)-2` with `a(0)=2`
-/

namespace A054169.P15464259479789055894
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f2 =>
  ((n : ℤ) - 1 : ℚ) / f2 (n - 1) + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j + 1)).toNat - 2

end

end A054169.P15464259479789055894

/-! ## A054169.P1951025087859022488

`A052146(A245176(n))`
-/

namespace A054169.P1951025087859022488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052146 (A245176 n).toNat

end

end A054169.P1951025087859022488

/-! ## A054169.P628798528764859730

`A095861(A270062(n))`
-/

namespace A054169.P628798528764859730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095861 (A270062 n).toNat

end

end A054169.P628798528764859730

/-! ## A054169.P5378231236681066011

`A367193(A014595(n))`
-/

namespace A054169.P5378231236681066011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367193 (A014595 n).toNat

end

end A054169.P5378231236681066011

/-! ## A054169.P9041542354373282915

`A367328(A026021(n))`
-/

namespace A054169.P9041542354373282915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367328 (A026021 n).toNat

end

end A054169.P9041542354373282915

/-!
# A054170: Moebius transform of A000013 (starting at term 0).

The programs for A054170, the canonical program `A054170.P15719622128540370698` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054170 has offset 0).

The definition of A054170 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054170.P15719622128540370698

`∑{d}[n+1, A000013(#-1)*A008683((n+1)/#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054170

/-- `∑{d}[n+1, A000013(#-1)*A008683((n+1)/#)]` -/
def P15719622128540370698.Spec : Prop :=
  ∀ n, P15719622128540370698.a n = A054170 n

theorem P15719622128540370698.correct : P15719622128540370698.Spec := by
  intro n
  simp only [A054170]

end A054170

/-! ## A054170.P13606894199932437979

`∑{d}[n+1, A007427(#)*A054168((n+1)/#-1)]`
-/

namespace A054170.P13606894199932437979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A054168 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054170.P13606894199932437979

namespace A054170

/-- `∑{d}[n+1, A007427(#)*A054168((n+1)/#-1)]` -/
def P13606894199932437979.Spec : Prop :=
  ∀ n, P13606894199932437979.a n = A054170 n

end A054170

/-! ## A054170.P10076524525453870896

`A056476(A187829(n+1))+2*A059053(n)`
-/

namespace A054170.P10076524525453870896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056476 (A187829 (n + 1)).toNat + 2 * A059053 n

end

end A054170.P10076524525453870896

namespace A054170

/-- `A056476(A187829(n+1))+2*A059053(n)` -/
def P10076524525453870896.Spec : Prop :=
  ∀ n, P10076524525453870896.a n = A054170 n

end A054170

/-! ## A054170.P8447109559065293216

`A210671(n)-A046051(n+1)`
-/

namespace A054170.P8447109559065293216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210671 n - A046051 (n + 1)

end

end A054170.P8447109559065293216

namespace A054170

/-- `A210671(n)-A046051(n+1)` -/
def P8447109559065293216.Spec : Prop :=
  ∀ n, P8447109559065293216.a n = A054170 n

end A054170

/-!
# A054171: Number of positive integers <= 2^n of form 4 x^2 + 7 y^2.

The programs for A054171, there is no canonical definition to state claims against.
-/

/-! ## A054171.P8935818808842458466

`floor(floor(A213594(A175161(n))/3)/3)`
-/

namespace A054171.P8935818808842458466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(A213594 (A175161 n).toNat : ℚ) / 3⌋ : ℚ) / 3⌋

end

end A054171.P8935818808842458466

/-! ## A054171.P1938836919064239157

`A055086(A077003(n+2))-A078391(A008611(n))`
-/

namespace A054171.P1938836919064239157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A077003 (n + 2)).toNat - A078391 (A008611 n).toNat

end

end A054171.P1938836919064239157

/-! ## A054171.P10551378133376283411

`round(sqrt(1+A319565(n+1)))-1`
-/

namespace A054171.P10551378133376283411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (1 + A319565 (n + 1) : ℝ)) - 1

end

end A054171.P10551378133376283411

/-! ## A054171.P3083085292837543072

`A000194(A247210(n))`
-/

namespace A054171.P3083085292837543072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A247210 n).toNat

end

end A054171.P3083085292837543072

/-! ## A054171.P6110920488240300047

`A259361(A319565(n+1))`
-/

namespace A054171.P6110920488240300047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A319565 (n + 1)).toNat

end

end A054171.P6110920488240300047

/-!
# A054172: Inverse Moebius transform of A000048 (starting at term 0).

The programs for A054172, the canonical program `A054172.P12956355885534894433` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054172 has offset 0).

The definition of A054172 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054172.P12956355885534894433

`∑{d}[1+n, A000048(#-1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054172

/-- `∑{d}[1+n, A000048(#-1)]` -/
def P12956355885534894433.Spec : Prop :=
  ∀ n, P12956355885534894433.a n = A054172 n

theorem P12956355885534894433.correct : P12956355885534894433.Spec := by
  intro n
  simp only [A054172]

end A054172

/-! ## A054172.P14511530273539920501

`∑{d}[n+1, A000005(#)*A054174((n+1)/#-1)]`
-/

namespace A054172.P14511530273539920501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A054174 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054172.P14511530273539920501

namespace A054172

/-- `∑{d}[n+1, A000005(#)*A054174((n+1)/#-1)]` -/
def P14511530273539920501.Spec : Prop :=
  ∀ n, P14511530273539920501.a n = A054172 n

end A054172

/-! ## A054172.P2532297845222090178

`∑{d}[n+1, A054174(#-1)*A179942((n+1)/#)]`
-/

namespace A054172.P2532297845222090178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054174 (d - 1) * A179942 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054172.P2532297845222090178

namespace A054172

/-- `∑{d}[n+1, A054174(#-1)*A179942((n+1)/#)]` -/
def P2532297845222090178.Spec : Prop :=
  ∀ n, P2532297845222090178.a n = A054172 n

end A054172

/-! ## A054172.P13186062275762548623

`∑{d}[n+1, A053633(A152947(#))]`
-/

namespace A054172.P13186062275762548623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053633 (A152947 d).toNat

end

end A054172.P13186062275762548623

namespace A054172

/-- `∑{d}[n+1, A053633(A152947(#))]` -/
def P13186062275762548623.Spec : Prop :=
  ∀ n, P13186062275762548623.a n = A054172 n

end A054172

/-! ## A054172.P8989853454833713053

`∑{d}[n+1, A053633(A184218(#))]`
-/

namespace A054172.P8989853454833713053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053633 (A184218 d).toNat

end

end A054172.P8989853454833713053

namespace A054172

/-- `∑{d}[n+1, A053633(A184218(#))]` -/
def P8989853454833713053.Spec : Prop :=
  ∀ n, P8989853454833713053.a n = A054172 n

end A054172

/-!
# A054173: Number of positive integers <= 2^n of form 4 x^2 + 9 y^2.

The programs for A054173, there is no canonical definition to state claims against.
-/

/-! ## A054173.P5148328727388457024

`fp[log2(A020684(n+2))]`
-/

namespace A054173.P5148328727388457024
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020684 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054173.P5148328727388457024

/-! ## A054173.P16756227795685645192

`A259361(A148300(n))+A004198(n)`
-/

namespace A054173.P16756227795685645192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A148300 n).toNat + A004198 n

end

end A054173.P16756227795685645192

/-! ## A054173.P1323507232178825772

`A001899(n)+A000196(A061566(n+1))`
-/

namespace A054173.P1323507232178825772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001899 n + A000196 (A061566 (n + 1)).toNat

end

end A054173.P1323507232178825772

/-! ## A054173.P4960014043358387145

`A349219(A181665(n)+A079694(2*n))`
-/

namespace A054173.P4960014043358387145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349219 (A181665 n + A079694 (2 * n)).toNat

end

end A054173.P4960014043358387145

/-! ## A054173.P12061449252531493345

`A178830(A117719(n))`
-/

namespace A054173.P12061449252531493345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178830 (A117719 n).toNat

end

end A054173.P12061449252531493345

/-!
# A054174: Moebius transform of A000048 (starting at term 0).

The programs for A054174, the canonical program `A054174.P10145721077152883775` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054174 has offset 0).

The definition of A054174 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054174.P10145721077152883775

`∑{d}[n+1, A000048(#-1)*A008683((n+1)/#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054174

/-- `∑{d}[n+1, A000048(#-1)*A008683((n+1)/#)]` -/
def P10145721077152883775.Spec : Prop :=
  ∀ n, P10145721077152883775.a n = A054174 n

theorem P10145721077152883775.correct : P10145721077152883775.Spec := by
  intro n
  simp only [A054174]

end A054174

/-! ## A054174.P8307787408390573261

`∑{d}[n+1, A007427(#)*A054172((n+1)/#-1)]`
-/

namespace A054174.P8307787408390573261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A054172 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054174.P8307787408390573261

namespace A054174

/-- `∑{d}[n+1, A007427(#)*A054172((n+1)/#-1)]` -/
def P8307787408390573261.Spec : Prop :=
  ∀ n, P8307787408390573261.a n = A054174 n

end A054174

/-! ## A054174.P16181117609974855185

`A000048(n)-A126043(A292381(n+2))`
-/

namespace A054174.P16181117609974855185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 n - A126043 (A292381 (n + 2)).toNat

end

end A054174.P16181117609974855185

namespace A054174

/-- `A000048(n)-A126043(A292381(n+2))` -/
def P16181117609974855185.Spec : Prop :=
  ∀ n, P16181117609974855185.a n = A054174 n

end A054174

/-! ## A054174.P4241227879385584093

`A000048(n)-A071625(A213245(n+3))`
-/

namespace A054174.P4241227879385584093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 n - A071625 (A213245 (n + 3)).toNat

end

end A054174.P4241227879385584093

namespace A054174

/-- `A000048(n)-A071625(A213245(n+3))` -/
def P4241227879385584093.Spec : Prop :=
  ∀ n, P4241227879385584093.a n = A054174 n

end A054174

/-! ## A054174.P7614444888418855929

`A000016(n)-A001221(A054539(2*n+3))`
-/

namespace A054174.P7614444888418855929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000016 n - A001221 (A054539 (2 * n + 3)).toNat

end

end A054174.P7614444888418855929

namespace A054174

/-- `A000016(n)-A001221(A054539(2*n+3))` -/
def P7614444888418855929.Spec : Prop :=
  ∀ n, P7614444888418855929.a n = A054174 n

end A054174

/-!
# A054175: Number of positive integers <= 2^n of form 5 x^2 + 5 y^2.

The programs for A054175, there is no canonical definition to state claims against.
-/

/-! ## A054175.P14813784561970974860

`A055086(A292790(n+1))-1`
-/

namespace A054175.P14813784561970974860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A292790 (n + 1)).toNat - 1

end

end A054175.P14813784561970974860

/-! ## A054175.P8740891361850266259

`floor(A183138(A066425(n+1)+1)/(n+1))`
-/

namespace A054175.P8740891361850266259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A183138 (A066425 (n + 1) + 1).toNat : ℚ) / (n + 1 : ℚ)⌋

end

end A054175.P8740891361850266259

/-! ## A054175.P879304397025493476

`A000073(n)-A091225(A014138(n))`
-/

namespace A054175.P879304397025493476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n - A091225 (A014138 n).toNat

end

end A054175.P879304397025493476

/-! ## A054175.P7705016612249117943

`A000073(n)-A275926(A015440(n))`
-/

namespace A054175.P7705016612249117943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n - A275926 (A015440 n).toNat

end

end A054175.P7705016612249117943

/-! ## A054175.P15589693386234931203

`A000073(n)-A174875(A141459(n))`
-/

namespace A054175.P15589693386234931203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n - A174875 (A141459 n).toNat

end

end A054175.P15589693386234931203

/-!
# A054176: Number of positive integers <= 2^n of form 5 x^2 + 6 y^2.

The programs for A054176, there is no canonical definition to state claims against.
-/

/-! ## A054176.P16566834044495433383

`A285495(A007716(n))+A275439(n)`
-/

namespace A054176.P16566834044495433383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285495 (A007716 n).toNat + A275439 n

end

end A054176.P16566834044495433383

/-! ## A054176.P3015085626814127641

`A353495(A045900(n))+A275439(n)`
-/

namespace A054176.P3015085626814127641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353495 (A045900 n).toNat + A275439 n

end

end A054176.P3015085626814127641

/-! ## A054176.P8941054854224257722

`A000194(A240610(n)-A060632(n))`
-/

namespace A054176.P8941054854224257722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A240610 n - A060632 n).toNat

end

end A054176.P8941054854224257722

/-! ## A054176.P3449531276443043648

`A238859(n)-A321401(A000008(n))`
-/

namespace A054176.P3449531276443043648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238859 n - A321401 (A000008 n).toNat

end

end A054176.P3449531276443043648

/-! ## A054176.P15095050544445429383

`A175427(A206268(n))`
-/

namespace A054176.P15095050544445429383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175427 (A206268 n).toNat

end

end A054176.P15095050544445429383

/-!
# A054177: Number of positive integers <= 2^n of form 5 x^2 + 7 y^2.

The programs for A054177, there is no canonical definition to state claims against.
-/

/-! ## A054177.P2485763660073346858

`A121856(A214198(n)/2)`
-/

namespace A054177.P2485763660073346858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121856 (SequenceMachineLib.roundAway ((A214198 n : ℚ) / 2)).toNat

end

end A054177.P2485763660073346858

/-! ## A054177.P10107531165622813276

`A052146(or(n, A052854(n)))`
-/

namespace A054177.P10107531165622813276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052146 (Int.lor (n : ℤ) (A052854 n)).toNat

end

end A054177.P10107531165622813276

/-! ## A054177.P13946558446741269898

`A186546(n)-char[A272685(n+1)]`
-/

namespace A054177.P13946558446741269898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272685 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186546 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A054177.P13946558446741269898

/-! ## A054177.P4520776911241158016

`A123578(A036719(n)-A108350(n))`
-/

namespace A054177.P4520776911241158016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (A036719 n - A108350 n).toNat

end

end A054177.P4520776911241158016

/-! ## A054177.P17551813404016293048

`A339186(A246604(n))`
-/

namespace A054177.P17551813404016293048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339186 (A246604 n).toNat

end

end A054177.P17551813404016293048

/-!
# A054178: Number of positive integers <= 2^n of form 5 x^2 + 8 y^2.

The programs for A054178, there is no canonical definition to state claims against.
-/

/-! ## A054178.P12839333061495061316

`fp[log2(A020687(n+2))]`
-/

namespace A054178.P12839333061495061316
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020687 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054178.P12839333061495061316

/-! ## A054178.P14045720516657240491

`A003056(A148083(n)-A137735(n))`
-/

namespace A054178.P14045720516657240491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A148083 n - A137735 n).toNat

end

end A054178.P14045720516657240491

/-! ## A054178.P16386625480140412221

`A172471(A148083(n)-A016116(n))`
-/

namespace A054178.P16386625480140412221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A148083 n - A016116 n).toNat

end

end A054178.P16386625480140412221

/-! ## A054178.P14276312180616762184

`A227309(n)-A030213(A025527(n+1))`
-/

namespace A054178.P14276312180616762184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227309 n - A030213 (A025527 (n + 1)).toNat

end

end A054178.P14276312180616762184

/-! ## A054178.P8103449167033269184

`A340745(A092483(n+1))`
-/

namespace A054178.P8103449167033269184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340745 (A092483 (n + 1)).toNat

end

end A054178.P8103449167033269184

/-!
# A054179: Number of positive integers <= 2^n of form 5 x^2 + 9 y^2.

The programs for A054179, there is no canonical definition to state claims against.
-/

/-! ## A054179.P1264804848142071802

`fp[log2(A020688(n+2))]`
-/

namespace A054179.P1264804848142071802
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A020688 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054179.P1264804848142071802

/-! ## A054179.P525802532198459722

`A052146(A060776(n+1)+and(1, n))`
-/

namespace A054179.P525802532198459722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052146 (A060776 (n + 1) + (Nat.land 1 n : ℤ)).toNat

end

end A054179.P525802532198459722

/-! ## A054179.P13036343695953490914

`A340134(A243412(n))`
-/

namespace A054179.P13036343695953490914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340134 (A243412 n).toNat

end

end A054179.P13036343695953490914

/-! ## A054179.P14591825385928008778

`A095861(A148095(n+1))`
-/

namespace A054179.P14591825385928008778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095861 (A148095 (n + 1)).toNat

end

end A054179.P14591825385928008778

/-! ## A054179.P13693661430069994950

`A121902(A027853(n))`
-/

namespace A054179.P13693661430069994950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 (A027853 n).toNat

end

end A054179.P13693661430069994950

/-!
# A054180: Number of positive integers <= 2^n of form 5 x^2 + 10 y^2.

The programs for A054180, there is no canonical definition to state claims against.
-/

/-! ## A054180.P16688789770332715901

`A172471(A114852(2*n+3))%A303980(n)`
-/

namespace A054180.P16688789770332715901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A172471 (A114852 (2 * n + 3)).toNat) (A303980 n)

end

end A054180.P16688789770332715901

/-! ## A054180.P17870474536426720258

`A259361(Δ[A005251(n)²])`
-/

namespace A054180.P17870474536426720258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005251 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (f1 (n + 1) - f1 n).toNat

end

end A054180.P17870474536426720258

/-! ## A054180.P2214362115076882239

`A033810(A101488(n+1))-2`
-/

namespace A054180.P2214362115076882239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033810 (A101488 (n + 1)).toNat - 2

end

end A054180.P2214362115076882239

/-! ## A054180.P16654547378456658643

`A003056(and(-2, A025272(n+1)))`
-/

namespace A054180.P16654547378456658643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Int.land (-2) (A025272 (n + 1))).toNat

end

end A054180.P16654547378456658643

/-! ## A054180.P4945993557569823756

`A093700(A307058(n))`
-/

namespace A054180.P4945993557569823756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093700 (A307058 n).toNat

end

end A054180.P4945993557569823756

/-!
# A054181: Inverse Moebius transform of A000011 (starting at term 0).

The programs for A054181, the canonical program `A054181.P18360591472246908447` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054181 has offset 0).

The definition of A054181 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 343 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054181.P18360591472246908447

`∑{d}[1+n, A000011(#-1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054181

/-- `∑{d}[1+n, A000011(#-1)]` -/
def P18360591472246908447.Spec : Prop :=
  ∀ n, P18360591472246908447.a n = A054181 n

theorem P18360591472246908447.correct : P18360591472246908447.Spec := by
  intro n
  simp only [A054181]

end A054181

/-! ## A054181.P9369749003078334458

`∑{d}[n+1, A000005(#)*A054183((n+1)/#-1)]`
-/

namespace A054181.P9369749003078334458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A054183 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054181.P9369749003078334458

namespace A054181

/-- `∑{d}[n+1, A000005(#)*A054183((n+1)/#-1)]` -/
def P9369749003078334458.Spec : Prop :=
  ∀ n, P9369749003078334458.a n = A054181 n

end A054181

/-! ## A054181.P5906452678055926420

`∑{d}[n+1, A054183(#-1)*A179942((n+1)/#)]`
-/

namespace A054181.P5906452678055926420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054183 (d - 1) * A179942 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054181.P5906452678055926420

namespace A054181

/-- `∑{d}[n+1, A054183(#-1)*A179942((n+1)/#)]` -/
def P5906452678055926420.Spec : Prop :=
  ∀ n, P5906452678055926420.a n = A054181 n

end A054181

/-! ## A054181.P8236519061936013080

`A332013(A099651(n+4))+A004694(n)`
-/

namespace A054181.P8236519061936013080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332013 (A099651 (n + 4)).toNat + A004694 n

end

end A054181.P8236519061936013080

namespace A054181

/-- `A332013(A099651(n+4))+A004694(n)` -/
def P8236519061936013080.Spec : Prop :=
  ∀ n, P8236519061936013080.a n = A054181 n

end A054181

/-!
# A054182: Number of positive integers <= 2^n of form 6*x^2 + 7*y^2.

The programs for A054182, there is no canonical definition to state claims against.
-/

/-! ## A054182.P13999538473219137472

`A123578(A036719(n)-A108350(n))-A138471(A030105(n))`
-/

namespace A054182.P13999538473219137472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (A036719 n - A108350 n).toNat - A138471 (A030105 n).toNat

end

end A054182.P13999538473219137472

/-! ## A054182.P4876272465743755114

`A324935(A279785(n))-1`
-/

namespace A054182.P4876272465743755114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324935 (A279785 n).toNat - 1

end

end A054182.P4876272465743755114

/-! ## A054182.P17476776053629665523

`A000196(and(-4, A000108(n)))-char[8]`
-/

namespace A054182.P17476776053629665523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (Int.land (-4) (A000108 n)).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A054182.P17476776053629665523

/-! ## A054182.P7697254367894757942

`A000196(A000108(n)%n!)-char[8]`
-/

namespace A054182.P7697254367894757942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (Int.tmod (A000108 n) (Nat.factorial n : ℤ)).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A054182.P7697254367894757942

/-! ## A054182.P17906395400190339749

`A000194(A389441(n)-A238385(n))`
-/

namespace A054182.P17906395400190339749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A389441 n - A238385 n).toNat

end

end A054182.P17906395400190339749

/-!
# A054183: Moebius transform of A000011 (starting at term 0).

The programs for A054183, the canonical program `A054183.P17782024646663310574` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054183 has offset 0).

The definition of A054183 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 343 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054183.P17782024646663310574

`∑{d}[n+1, A000011(#-1)*A008683((n+1)/#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054183

/-- `∑{d}[n+1, A000011(#-1)*A008683((n+1)/#)]` -/
def P17782024646663310574.Spec : Prop :=
  ∀ n, P17782024646663310574.a n = A054183 n

theorem P17782024646663310574.correct : P17782024646663310574.Spec := by
  intro n
  simp only [A054183]

end A054183

/-! ## A054183.P1140057344383389060

`∑{d}[n+1, A007427(#)*A054181((n+1)/#-1)]`
-/

namespace A054183.P1140057344383389060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A054181 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A054183.P1140057344383389060

namespace A054183

/-- `∑{d}[n+1, A007427(#)*A054181((n+1)/#-1)]` -/
def P1140057344383389060.Spec : Prop :=
  ∀ n, P1140057344383389060.a n = A054183 n

end A054183

/-! ## A054183.P231714733371704561

`A059053(n)+A056476(A187829(n+1))`
-/

namespace A054183.P231714733371704561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059053 n + A056476 (A187829 (n + 1)).toNat

end

end A054183.P231714733371704561

namespace A054183

/-- `A059053(n)+A056476(A187829(n+1))` -/
def P231714733371704561.Spec : Prop :=
  ∀ n, P231714733371704561.a n = A054183 n

end A054183

/-! ## A054183.P2271455846661555227

`A210671(n)-A046051(n+1)-A308706(n)`
-/

namespace A054183.P2271455846661555227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210671 n - A046051 (n + 1) - A308706 n

end

end A054183.P2271455846661555227

namespace A054183

/-- `A210671(n)-A046051(n+1)-A308706(n)` -/
def P2271455846661555227.Spec : Prop :=
  ∀ n, P2271455846661555227.a n = A054183 n

end A054183

/-!
# A054184: Number of positive integers <= 2^n of form 6 x^2 + 9 y^2.

The programs for A054184, there is no canonical definition to state claims against.
-/

/-! ## A054184.P12199666155458713003

`A331933(n+1)-A296976(A331933(n+1))`
-/

namespace A054184.P12199666155458713003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331933 (n + 1) - A296976 (A331933 (n + 1)).toNat

end

end A054184.P12199666155458713003

/-!
# A054185: Binomial transform of A000031.

The programs for A054185, the canonical program `A054185.P13065165919071565477` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054185 has offset 0).

The definition of A054185 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054185.P13065165919071565477

`∑{#}[n, C(n, #)*A000031(#)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A054185

/-- `∑{#}[n, C(n, #)*A000031(#)]` -/
def P13065165919071565477.Spec : Prop :=
  ∀ n, P13065165919071565477.a n = A054185 n

theorem P13065165919071565477.correct : P13065165919071565477.Spec := by
  intro n
  simp only [A054185]

end A054185

/-! ## A054185.P9931011317717819119

`2*A054192(n)-A048739(n)`
-/

namespace A054185.P9931011317717819119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054192 n - A048739 n

end

end A054185.P9931011317717819119

namespace A054185

/-- `2*A054192(n)-A048739(n)` -/
def P9931011317717819119.Spec : Prop :=
  ∀ n, P9931011317717819119.a n = A054185 n

end A054185

/-! ## A054185.P845745339713187055

`A297247(A297201(n))+A124523(n)`
-/

namespace A054185.P845745339713187055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297247 (A297201 n).toNat + A124523 n

end

end A054185.P845745339713187055

namespace A054185

/-- `A297247(A297201(n))+A124523(n)` -/
def P845745339713187055.Spec : Prop :=
  ∀ n, P845745339713187055.a n = A054185 n

end A054185

/-! ## A054185.P5908757251691876220

`A048739(n)+2*A007037(A000013(n))`
-/

namespace A054185.P5908757251691876220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048739 n + 2 * A007037 (A000013 n).toNat

end

end A054185.P5908757251691876220

namespace A054185

/-- `A048739(n)+2*A007037(A000013(n))` -/
def P5908757251691876220.Spec : Prop :=
  ∀ n, P5908757251691876220.a n = A054185 n

end A054185

/-!
# A054186: Number of positive integers <= 2^n of form 7 x^2 + 7 y^2.

The programs for A054186, there is no canonical definition to state claims against.
-/

/-! ## A054186.P14467573438488055818

`A257639(3*A287901(n))-A020912(A128023(n+1))`
-/

namespace A054186.P14467573438488055818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (3 * A287901 n).toNat - A020912 (A128023 (n + 1)).toNat

end

end A054186.P14467573438488055818

/-! ## A054186.P12066982780377331334

`A257639(3*A287901(n))-A020912(A128022(n+1)/(n+1))`
-/

namespace A054186.P12066982780377331334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (3 * A287901 n).toNat - A020912 (SequenceMachineLib.roundAway ((A128022 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A054186.P12066982780377331334

/-! ## A054186.P11619280878144780138

`A135665(A034341(n+1))`
-/

namespace A054186.P11619280878144780138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135665 (A034341 (n + 1)).toNat

end

end A054186.P11619280878144780138

/-! ## A054186.P17267960718094083787

`A123345(A337495(n))-1`
-/

namespace A054186.P17267960718094083787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123345 (A337495 n).toNat - 1

end

end A054186.P17267960718094083787

/-! ## A054186.P1772282117266884803

`A141002(n)-A104368(A000055(n))`
-/

namespace A054186.P1772282117266884803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141002 n - A104368 (A000055 n).toNat

end

end A054186.P1772282117266884803

/-!
# A054187: Number of positive integers <= 2^n of form 7 x^2 + 8 y^2.

The programs for A054187, there is no canonical definition to state claims against.
-/

/-! ## A054187.P8800904547418975774

`A339186(A292698(n+2))`
-/

namespace A054187.P8800904547418975774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339186 (A292698 (n + 2)).toNat

end

end A054187.P8800904547418975774

/-! ## A054187.P18092505606599449228

`A156350(A001590(n+1)+1)`
-/

namespace A054187.P18092505606599449228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156350 (A001590 (n + 1) + 1).toNat

end

end A054187.P18092505606599449228

/-! ## A054187.P14275882170594005743

`A130573(A057285(n+1)-A288569(n+1))`
-/

namespace A054187.P14275882170594005743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130573 (A057285 (n + 1) - A288569 (n + 1)).toNat

end

end A054187.P14275882170594005743

/-! ## A054187.P1290523806586463357

`A000196(A118974(n))-A010054(3*n+4)`
-/

namespace A054187.P1290523806586463357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A118974 n).toNat - A010054 (3 * n + 4)

end

end A054187.P1290523806586463357

/-!
# A054188: Number of positive integers <= 2^n of form 7 x^2 + 9 y^2.

The programs for A054188, there is no canonical definition to state claims against.
-/

/-! ## A054188.P13159988396350006109

`A172471(A303030(n)+1)-2`
-/

namespace A054188.P13159988396350006109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A303030 n + 1).toNat - 2

end

end A054188.P13159988396350006109

/-! ## A054188.P4590928894166833101

`A172471(A303030(n)-A001405(n))`
-/

namespace A054188.P4590928894166833101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A303030 n - A001405 n).toNat

end

end A054188.P4590928894166833101

/-! ## A054188.P7465178134808128598

`A003056(A303030(n)-A213709(n))`
-/

namespace A054188.P7465178134808128598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A303030 n - A213709 n).toNat

end

end A054188.P7465178134808128598

/-! ## A054188.P10397097294470098926

`A322407(A054193(n+1))`
-/

namespace A054188.P10397097294470098926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322407 (A054193 (n + 1)).toNat

end

end A054188.P10397097294470098926

/-! ## A054188.P2524861068865032882

`A000196(A219232(n)-A117494(2*n+5))`
-/

namespace A054188.P2524861068865032882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A219232 n - A117494 (2 * n + 5)).toNat

end

end A054188.P2524861068865032882

/-!
# A054189: Number of positive integers <= 2^n of form 7 x^2 + 10 y^2.

The programs for A054189, there is no canonical definition to state claims against.
-/

/-! ## A054189.P8910778217884836193

`∑[∑[A117173(A266504(n))]]`
-/

namespace A054189.P8910778217884836193
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117173 (A266504 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054189.P8910778217884836193

/-! ## A054189.P4450317583513159432

`A333223(A100482(n+1)-A000071(n+1))`
-/

namespace A054189.P4450317583513159432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333223 (A100482 (n + 1) - A000071 (n + 1)).toNat

end

end A054189.P4450317583513159432

/-! ## A054189.P17531668029781603987

`A057354(C(A336142(n), A118914(3*n+2)))`
-/

namespace A054189.P17531668029781603987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (Nat.choose (A336142 n).toNat (A118914 (3 * n + 2)).toNat)

end

end A054189.P17531668029781603987

/-! ## A054189.P33939046609370695

`Δ[A265529(a(n-1))+a(n-1)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A054189.P33939046609370695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1] fun n f1 =>
  A265529 (f1 (n - 1)).toNat + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054189.P33939046609370695

/-! ## A054189.P18402962101551842643

`A273859(A121649(n))`
-/

namespace A054189.P18402962101551842643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273859 (A121649 n).toNat

end

end A054189.P18402962101551842643

/-!
# A054190: Binomial transform of A001037.

The programs for A054190, the canonical program `A054190.P16795925632748562184` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054190 has offset 0).

The definition of A054190 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054190.P16795925632748562184

`∑{#}[n, C(n, #)*A001037(#)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A054190

/-- `∑{#}[n, C(n, #)*A001037(#)]` -/
def P16795925632748562184.Spec : Prop :=
  ∀ n, P16795925632748562184.a n = A054190 n

theorem P16795925632748562184.correct : P16795925632748562184.Spec := by
  intro n
  simp only [A054190]

end A054190

/-! ## A054190.P11042253742499614707

`A126257(∑[∑[A002605(n)]+3])`
-/

namespace A054190.P11042253742499614707
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126257 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A054190.P11042253742499614707

namespace A054190

/-- `A126257(∑[∑[A002605(n)]+3])` -/
def P11042253742499614707.Spec : Prop :=
  ∀ n, P11042253742499614707.a n = A054190 n

end A054190

/-! ## A054190.P2939313799976550234

`2*A325251(a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A054190.P2939313799976550234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * A325251 (a (n - 1)).toNat

end

end A054190.P2939313799976550234

namespace A054190

/-- `2*A325251(a(n-1))` -/
def P2939313799976550234.Spec : Prop :=
  ∀ n, P2939313799976550234.a n = A054190 n

end A054190

/-!
# A054191: Number of positive integers <= 2^n of form 8 x^2 + 9 y^2.

The programs for A054191, there is no canonical definition to state claims against.
-/

/-! ## A054191.P17006394193438932996

`A257639(A148301(n))-1`
-/

namespace A054191.P17006394193438932996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A148301 n).toNat - 1

end

end A054191.P17006394193438932996

/-! ## A054191.P3413165135421050599

`A003056(floor(A148327(n)/4))`
-/

namespace A054191.P3413165135421050599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 ⌊(A148327 n : ℚ) / 4⌋.toNat

end

end A054191.P3413165135421050599

/-! ## A054191.P12056707060544520972

`A000196(∑[A221586(n)-1])`
-/

namespace A054191.P12056707060544520972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221586 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A054191.P12056707060544520972

/-! ## A054191.P9211109252445424978

`A259361(A130380(n))+A053392(n)`
-/

namespace A054191.P9211109252445424978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A130380 n).toNat + A053392 n

end

end A054191.P9211109252445424978

/-! ## A054191.P13190687643920547262

`A095861(A000108(n))`
-/

namespace A054191.P13190687643920547262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095861 (A000108 n).toNat

end

end A054191.P13190687643920547262

/-!
# A054192: Binomial transform of A000029.

The programs for A054192, the canonical program `A054192.P11548444923901900807` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054192 has offset 0).

The definition of A054192 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054192.P11548444923901900807

`∑{#}[n, C(n, #)*A000029(#)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A054192

/-- `∑{#}[n, C(n, #)*A000029(#)]` -/
def P11548444923901900807.Spec : Prop :=
  ∀ n, P11548444923901900807.a n = A054192 n

theorem P11548444923901900807.correct : P11548444923901900807.Spec := by
  intro n
  simp only [A054192]

end A054192

/-! ## A054192.P9575782028424798874

`(A054185(n)+A048739(n))/2`
-/

namespace A054192.P9575782028424798874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054185 n + A048739 n : ℚ) / 2

end

end A054192.P9575782028424798874

namespace A054192

/-- `(A054185(n)+A048739(n))/2` -/
def P9575782028424798874.Spec : Prop :=
  ∀ n, P9575782028424798874.a n = (A054192 n : ℚ)

end A054192

/-! ## A054192.P17033937340772107993

`A027826(n+2)-A051903(A002189(n))`
-/

namespace A054192.P17033937340772107993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027826 (n + 2) - A051903 (A002189 n).toNat

end

end A054192.P17033937340772107993

namespace A054192

/-- `A027826(n+2)-A051903(A002189(n))` -/
def P17033937340772107993.Spec : Prop :=
  ∀ n, P17033937340772107993.a n = A054192 n

end A054192

/-! ## A054192.P7939277024731375533

`A027826(n+2)-A115583(A057977(n))`
-/

namespace A054192.P7939277024731375533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027826 (n + 2) - A115583 (A057977 n).toNat

end

end A054192.P7939277024731375533

namespace A054192

/-- `A027826(n+2)-A115583(A057977(n))` -/
def P7939277024731375533.Spec : Prop :=
  ∀ n, P7939277024731375533.a n = A054192 n

end A054192

/-! ## A054192.P15673521544069221161

`A027826(n+2)-A072880(A278234(n))`
-/

namespace A054192.P15673521544069221161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027826 (n + 2) - A072880 (A278234 n).toNat

end

end A054192.P15673521544069221161

namespace A054192

/-- `A027826(n+2)-A072880(A278234(n))` -/
def P15673521544069221161.Spec : Prop :=
  ∀ n, P15673521544069221161.a n = A054192 n

end A054192

/-!
# A054193: Number of positive integers <= 2^n of form 9 x^2 + 9 y^2.

The programs for A054193, there is no canonical definition to state claims against.
-/

/-! ## A054193.P16905596265137584598

`A003056(floor(A148040(n)/4))`
-/

namespace A054193.P16905596265137584598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 ⌊(A148040 n : ℚ) / 4⌋.toNat

end

end A054193.P16905596265137584598

/-! ## A054193.P5967791279002573463

`A000196(ceil((A238708(∑[n])-1)/2))`
-/

namespace A054193.P5967791279002573463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ⌈(A238708 (∑ j ∈ Finset.range (n + 1), f1 j) - 1 : ℚ) / 2⌉.toNat

end

end A054193.P5967791279002573463

/-! ## A054193.P3968679773982591731

`A034397((2*n+3)^A237291(n+1))`
-/

namespace A054193.P3968679773982591731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034397 (SequenceMachineLib.roundAway ((2 * n + 3 : ℚ) ^ (A237291 (n + 1) : ℤ))).toNat

end

end A054193.P3968679773982591731

/-! ## A054193.P12597116682023861434

`A173711(A057608(n)-A002265(n))`
-/

namespace A054193.P12597116682023861434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173711 (A057608 n - A002265 n).toNat

end

end A054193.P12597116682023861434

/-! ## A054193.P4328456889331817294

`A100617(A055226(n))-A261585(n)`
-/

namespace A054193.P4328456889331817294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100617 (A055226 n).toNat - A261585 n

end

end A054193.P4328456889331817294

/-!
# A054194: Number of positive integers <= 2^n of form 9 x^2 + 10 y^2.

The programs for A054194, there is no canonical definition to state claims against.
-/

/-! ## A054194.P424170717655455823

`A259361(A148100(n)-A123498(n))`
-/

namespace A054194.P424170717655455823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A148100 n - A123498 n).toNat

end

end A054194.P424170717655455823

/-! ## A054194.P18340255590163609135

`A052146(A360569(n+1)+A325200(n))`
-/

namespace A054194.P18340255590163609135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052146 (A360569 (n + 1) + A325200 n).toNat

end

end A054194.P18340255590163609135

/-! ## A054194.P8556413791095681833

`A003056(A005817(n))-A134816(n+1)`
-/

namespace A054194.P8556413791095681833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A005817 n).toNat - A134816 (n + 1)

end

end A054194.P8556413791095681833

/-! ## A054194.P9234085145626452214

`A135665(or(A022166(n), A076822(n+1)))`
-/

namespace A054194.P9234085145626452214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135665 (Int.lor (A022166 n) (A076822 (n + 1))).toNat

end

end A054194.P9234085145626452214

/-! ## A054194.P10182755597874582994

`A394303(A148452(n))`
-/

namespace A054194.P10182755597874582994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394303 (A148452 n).toNat

end

end A054194.P10182755597874582994

/-!
# A054195: Binomial transform of A001371.

The programs for A054195, there is no canonical definition to state claims against.
-/

/-! ## A054195.P5840914143553571184

`∑{#}[n, C(n, #)*A001371(#)]`
-/

namespace A054195.P5840914143553571184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A001371 k

end

end A054195.P5840914143553571184

/-! ## A054195.P3962847540462772634

`∑[A077767(A210529(3*n+2)+A037544(n+1))]`
-/

namespace A054195.P3962847540462772634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077767 (A210529 (3 * n + 2) + A037544 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054195.P3962847540462772634

/-! ## A054195.P1946615879464022906

`∑[floor(sqrt(A108598((n+1)!+1)))]`
-/

namespace A054195.P1946615879464022906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A108598 (Nat.factorial (n + 1) + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054195.P1946615879464022906

/-!
# A054196: Binomial transform of A000013.

The programs for A054196, the canonical program `A054196.P8406955468850925800` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054196 has offset 0).

The definition of A054196 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054196.P8406955468850925800

`∑{#}[n, C(n, #)*A000013(#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054196

/-- `∑{#}[n, C(n, #)*A000013(#)]` -/
def P8406955468850925800.Spec : Prop :=
  ∀ n, P8406955468850925800.a n = A054196 n

theorem P8406955468850925800.correct : P8406955468850925800.Spec := by
  intro n
  simp only [A054196]

end A054196

/-! ## A054196.P9207434858156816761

`A054846(A113437(n))`
-/

namespace A054196.P9207434858156816761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A113437 n).toNat

end

end A054196.P9207434858156816761

namespace A054196

/-- `A054846(A113437(n))` -/
def P9207434858156816761.Spec : Prop :=
  ∀ n, P9207434858156816761.a n = A054196 n

end A054196

/-! ## A054196.P10759937739142879272

`A210357(∑[A191625(n)])`
-/

namespace A054196.P10759937739142879272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191625 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210357 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A054196.P10759937739142879272

namespace A054196

/-- `A210357(∑[A191625(n)])` -/
def P10759937739142879272.Spec : Prop :=
  ∀ n, P10759937739142879272.a n = A054196 n

end A054196

/-! ## A054196.P16097585686410673407

`∑[A078678(n)-char[A368025(n)]]`
-/

namespace A054196.P16097585686410673407
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368025 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078678 n - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054196.P16097585686410673407

namespace A054196

/-- `∑[A078678(n)-char[A368025(n)]]` -/
def P16097585686410673407.Spec : Prop :=
  ∀ n, P16097585686410673407.a n = A054196 n

end A054196

/-!
# A054197: Binomial transform of A000048.

The programs for A054197, the canonical program `A054197.P10846909975857436708` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054197 has offset 0).

The definition of A054197 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054197.P10846909975857436708

`∑{#}[n, C(n, #)*A000048(#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054197

/-- `∑{#}[n, C(n, #)*A000048(#)]` -/
def P10846909975857436708.Spec : Prop :=
  ∀ n, P10846909975857436708.a n = A054197 n

theorem P10846909975857436708.correct : P10846909975857436708.Spec := by
  intro n
  simp only [A054197]

end A054197

/-! ## A054197.P4430985464336248945

`∑[A152225(A004892(n+1))]`
-/

namespace A054197.P4430985464336248945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152225 (A004892 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054197.P4430985464336248945

namespace A054197

/-- `∑[A152225(A004892(n+1))]` -/
def P4430985464336248945.Spec : Prop :=
  ∀ n, P4430985464336248945.a n = A054197 n

end A054197

/-! ## A054197.P10519737316694201891

`A287776(∑[2^A285527(n)])`
-/

namespace A054197.P10519737316694201891
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A285527 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287776 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A054197.P10519737316694201891

namespace A054197

/-- `A287776(∑[2^A285527(n)])` -/
def P10519737316694201891.Spec : Prop :=
  ∀ n, P10519737316694201891.a n = A054197 n

end A054197

/-!
# A054198: Binomial transform of A000011.

The programs for A054198, the canonical program `A054198.P5839417292076737462` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054198 has offset 0).

The definition of A054198 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054198.P5839417292076737462

`∑{#}[n, C(n, #)*A000011(#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054198

/-- `∑{#}[n, C(n, #)*A000011(#)]` -/
def P5839417292076737462.Spec : Prop :=
  ∀ n, P5839417292076737462.a n = A054198 n

theorem P5839417292076737462.correct : P5839417292076737462.Spec := by
  intro n
  simp only [A054198]

end A054198

/-! ## A054198.P12215506660342480534

`A054846(A077830(n))`
-/

namespace A054198.P12215506660342480534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A077830 n).toNat

end

end A054198.P12215506660342480534

namespace A054198

/-- `A054846(A077830(n))` -/
def P12215506660342480534.Spec : Prop :=
  ∀ n, P12215506660342480534.a n = A054198 n

end A054198

/-! ## A054198.P8689266304286784868

`A209081(A078343(n+1))`
-/

namespace A054198.P8689266304286784868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209081 (A078343 (n + 1)).toNat

end

end A054198.P8689266304286784868

namespace A054198

/-- `A209081(A078343(n+1))` -/
def P8689266304286784868.Spec : Prop :=
  ∀ n, P8689266304286784868.a n = A054198 n

end A054198

/-! ## A054198.P12482348702374260913

`A194698(17*A078057(n))`
-/

namespace A054198.P12482348702374260913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194698 (17 * A078057 n).toNat

end

end A054198.P12482348702374260913

namespace A054198

/-- `A194698(17*A078057(n))` -/
def P12482348702374260913.Spec : Prop :=
  ∀ n, P12482348702374260913.a n = A054198 n

end A054198

/-!
# A054199: Binomial transform of A000046 (1, 1, 1, 1, 2, 3, 5, 8, 14, 21, 39, 62, 112, ...).

The programs for A054199, the canonical program `A054199.P7060287540855556324` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054199 has offset 0).

The definition of A054199 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054199.P7060287540855556324

`∑{#}[n, C(n, #)*A000046(#)]`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A054199

/-- `∑{#}[n, C(n, #)*A000046(#)]` -/
def P7060287540855556324.Spec : Prop :=
  ∀ n, P7060287540855556324.a n = A054199 n

theorem P7060287540855556324.correct : P7060287540855556324.Spec := by
  intro n
  simp only [A054199]

end A054199

/-! ## A054199.P2729628624507945379

`A007496(A110304(n+1))+A001519(n)`
-/

namespace A054199.P2729628624507945379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007496 (A110304 (n + 1)).toNat + A001519 n

end

end A054199.P2729628624507945379

namespace A054199

/-- `A007496(A110304(n+1))+A001519(n)` -/
def P2729628624507945379.Spec : Prop :=
  ∀ n, P2729628624507945379.a n = A054199 n

end A054199

/-! ## A054199.P6934242371116723193

`A007496(A161604(n+1))+A001519(n)`
-/

namespace A054199.P6934242371116723193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007496 (A161604 (n + 1)).toNat + A001519 n

end

end A054199.P6934242371116723193

namespace A054199

/-- `A007496(A161604(n+1))+A001519(n)` -/
def P6934242371116723193.Spec : Prop :=
  ∀ n, P6934242371116723193.a n = A054199 n

end A054199

/-! ## A054199.P17039419792598143451

`A007496(n+1)+A005350(A000045(2*n+1))`
-/

namespace A054199.P17039419792598143451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007496 (n + 1) + A005350 (A000045 (2 * n + 1)).toNat

end

end A054199.P17039419792598143451

namespace A054199

/-- `A007496(n+1)+A005350(A000045(2*n+1))` -/
def P17039419792598143451.Spec : Prop :=
  ∀ n, P17039419792598143451.a n = A054199 n

end A054199

/-! ## A054199.P1454256430638820261

`A265554(n)+A152251(∑[n+1])`
-/

namespace A054199.P1454256430638820261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265554 n + A152251 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054199.P1454256430638820261

namespace A054199

/-- `A265554(n)+A152251(∑[n+1])` -/
def P1454256430638820261.Spec : Prop :=
  ∀ n, P1454256430638820261.a n = A054199 n

end A054199

