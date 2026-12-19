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
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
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
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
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
# A257200: a(n) = n*(n+1)*(n+2)*(n+3)*(n^2+3*n+26)/720.

The programs for A257200, the canonical program `A257200.P5357699023791979774` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257200 has offset 1).

The definition of A257200 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A257200.anchor (n : ℕ) : (A257200 (n + 1) : ℚ) = ((n + 1) * (n + 2) * (n + 3) * (n + 4) * ((n + 1) ^ 2 + 3 * (n + 1) + 26) : ℚ) / 720` in `Proof.A257.A257200`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257200.P15906495723270513893

`ogf((1-x+x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A257200.P15906495723270513893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A257200.P15906495723270513893

namespace A257200

/-- `ogf((1-x+x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P15906495723270513893.Spec : Prop :=
  ∀ n, P15906495723270513893.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P5357699023791979774

`(n+1)*(n+2)*(n+3)*(n+4)*((n+1)²+3*(n+1)+26)/720`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257200

/-- `(n+1)*(n+2)*(n+3)*(n+4)*((n+1)²+3*(n+1)+26)/720` -/
def P5357699023791979774.Spec : Prop :=
  ∀ n, P5357699023791979774.a n = (A257200 (n + 1) : ℚ)

end A257200

/-! ## A257200.P10769246193487077229

`C(n+6, 6)-C(n+4, 5)`
-/

namespace A257200.P10769246193487077229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 6) 6 : ℤ) - (Nat.choose (n + 4) 5 : ℤ)

end

end A257200.P10769246193487077229

namespace A257200

/-- `C(n+6, 6)-C(n+4, 5)` -/
def P10769246193487077229.Spec : Prop :=
  ∀ n, P10769246193487077229.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P11018319686591989453

`∑[∑[∑[C(n+2, 3)+n+1]]]`
-/

namespace A257200.P11018319686591989453
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 3 + (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257200.P11018319686591989453

namespace A257200

/-- `∑[∑[∑[C(n+2, 3)+n+1]]]` -/
def P11018319686591989453.Spec : Prop :=
  ∀ n, (P11018319686591989453.a n : ℤ) = A257200 (n + 1)

end A257200

/-! ## A257200.P14340346893501846359

`∑[A257199(n+1)]`
-/

namespace A257200.P14340346893501846359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257199 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257200.P14340346893501846359

namespace A257200

/-- `∑[A257199(n+1)]` -/
def P14340346893501846359.Spec : Prop :=
  ∀ n, P14340346893501846359.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P13008246517577683728

`∑[A027658(n)+∑[∑[n]]]`
-/

namespace A257200.P13008246517577683728
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027658 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257200.P13008246517577683728

namespace A257200

/-- `∑[A027658(n)+∑[∑[n]]]` -/
def P13008246517577683728.Spec : Prop :=
  ∀ n, P13008246517577683728.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P13783602566254942724

`A145128(n)+A005582(n)`
-/

namespace A257200.P13783602566254942724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145128 n + A005582 n

end

end A257200.P13783602566254942724

namespace A257200

/-- `A145128(n)+A005582(n)` -/
def P13783602566254942724.Spec : Prop :=
  ∀ n, P13783602566254942724.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P4995533630042195167

`A095669(n)-A059599(n)`
-/

namespace A257200.P4995533630042195167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095669 n - A059599 n

end

end A257200.P4995533630042195167

namespace A257200

/-- `A095669(n)-A059599(n)` -/
def P4995533630042195167.Spec : Prop :=
  ∀ n, P4995533630042195167.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P9169765959663173678

`A256860(n+1)-A034264(n)`
-/

namespace A257200.P9169765959663173678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256860 (n + 1) - A034264 n

end

end A257200.P9169765959663173678

namespace A257200

/-- `A256860(n+1)-A034264(n)` -/
def P9169765959663173678.Spec : Prop :=
  ∀ n, P9169765959663173678.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P9876727905914499565

`A096944(n)-A027764(n+3)`
-/

namespace A257200.P9876727905914499565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096944 n - A027764 (n + 3)

end

end A257200.P9876727905914499565

namespace A257200

/-- `A096944(n)-A027764(n+3)` -/
def P9876727905914499565.Spec : Prop :=
  ∀ n, P9876727905914499565.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P16670975653078416546

`A096945(n)-A005715(n+4)`
-/

namespace A257200.P16670975653078416546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096945 n - A005715 (n + 4)

end

end A257200.P16670975653078416546

namespace A257200

/-- `A096945(n)-A005715(n+4)` -/
def P16670975653078416546.Spec : Prop :=
  ∀ n, P16670975653078416546.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P9224468454288190622

`A000292(n)+A223659(n)+n`
-/

namespace A257200.P9224468454288190622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n + (A223659 n + (n : ℤ))

end

end A257200.P9224468454288190622

namespace A257200

/-- `A000292(n)+A223659(n)+n` -/
def P9224468454288190622.Spec : Prop :=
  ∀ n, P9224468454288190622.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P16525003758139212276

`A005584(n+1)-A005585(n+1)`
-/

namespace A257200.P16525003758139212276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005584 (n + 1) - A005585 (n + 1)

end

end A257200.P16525003758139212276

namespace A257200

/-- `A005584(n+1)-A005585(n+1)` -/
def P16525003758139212276.Spec : Prop :=
  ∀ n, P16525003758139212276.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P12355031268897033271

`A001769(n)+A001769(n)-A011888(n+1)`
-/

namespace A257200.P12355031268897033271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001769 n + (A001769 n - A011888 (n + 1))

end

end A257200.P12355031268897033271

namespace A257200

/-- `A001769(n)+A001769(n)-A011888(n+1)` -/
def P12355031268897033271.Spec : Prop :=
  ∀ n, P12355031268897033271.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P10316466214778925914

`∑[A027928(n+4)-(n+2)]`
-/

namespace A257200.P10316466214778925914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027928 (n + 4) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257200.P10316466214778925914

namespace A257200

/-- `∑[A027928(n+4)-(n+2)]` -/
def P10316466214778925914.Spec : Prop :=
  ∀ n, P10316466214778925914.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P10758945368460483436

`A283551(n+1)+A223659(n)`
-/

namespace A257200.P10758945368460483436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283551 (n + 1) + A223659 n

end

end A257200.P10758945368460483436

namespace A257200

/-- `A283551(n+1)+A223659(n)` -/
def P10758945368460483436.Spec : Prop :=
  ∀ n, P10758945368460483436.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P9331826315266322956

`A003600(n+1)+A223659(n)-A000124(n+1)`
-/

namespace A257200.P9331826315266322956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003600 (n + 1) + (A223659 n - A000124 (n + 1))

end

end A257200.P9331826315266322956

namespace A257200

/-- `A003600(n+1)+A223659(n)-A000124(n+1)` -/
def P9331826315266322956.Spec : Prop :=
  ∀ n, P9331826315266322956.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P18122458460800689802

`A033547(n+1)+A223659(n)-A000125(n+1)`
-/

namespace A257200.P18122458460800689802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033547 (n + 1) + (A223659 n - A000125 (n + 1))

end

end A257200.P18122458460800689802

namespace A257200

/-- `A033547(n+1)+A223659(n)-A000125(n+1)` -/
def P18122458460800689802.Spec : Prop :=
  ∀ n, P18122458460800689802.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P8240109833926240004

`A257201(n+2)-(A257201(n+1)+A257199(n+2))`
-/

namespace A257200.P8240109833926240004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257201 (n + 2) - (A257201 (n + 1) + A257199 (n + 2))

end

end A257200.P8240109833926240004

namespace A257200

/-- `A257201(n+2)-(A257201(n+1)+A257199(n+2))` -/
def P8240109833926240004.Spec : Prop :=
  ∀ n, P8240109833926240004.a n = A257200 (n + 1)

end A257200

/-! ## A257200.P9504280349174807385

`A027929(n+5)-A000124(n+2)`
-/

namespace A257200.P9504280349174807385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027929 (n + 5) - A000124 (n + 2)

end

end A257200.P9504280349174807385

namespace A257200

/-- `A027929(n+5)-A000124(n+2)` -/
def P9504280349174807385.Spec : Prop :=
  ∀ n, P9504280349174807385.a n = A257200 (n + 1)

end A257200

/-!
# A257201: a(n) = n*(n+1)*(n+2)*(n+3)*(n+4)*(n^2+4*n+37)/5040.

The programs for A257201, the canonical program `A257201.P2543156660756791520` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257201 has offset 1).

The definition of A257201 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257201.P2543156660756791520

`ogf((1-x+x^2)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257201

/-- `ogf((1-x+x^2)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P2543156660756791520.Spec : Prop :=
  ∀ n, P2543156660756791520.a n = A257201 (n + 1)

theorem P2543156660756791520.correct : P2543156660756791520.Spec := by
  intro n
  simp only [A257201, Nat.add_sub_cancel]

end A257201

/-! ## A257201.P8985889805843026128

`∑[∑[∑[∑[∑[∑[n]+1]]]]]`
-/

namespace A257201.P8985889805843026128
noncomputable section

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257201.P8985889805843026128

namespace A257201

/-- `∑[∑[∑[∑[∑[∑[n]+1]]]]]` -/
def P8985889805843026128.Spec : Prop :=
  ∀ n, (P8985889805843026128.a n : ℤ) = A257201 (n + 1)

end A257201

/-! ## A257201.P17671926788984014070

`C(n+6, 7)+C(n+5, 5)`
-/

namespace A257201.P17671926788984014070
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 6) 7 + Nat.choose (n + 5) 5

end

end A257201.P17671926788984014070

namespace A257201

/-- `C(n+6, 7)+C(n+5, 5)` -/
def P17671926788984014070.Spec : Prop :=
  ∀ n, (P17671926788984014070.a n : ℤ) = A257201 (n + 1)

end A257201

/-! ## A257201.P1689457791742467785

`A257200(1+n)+a(n-1)` with `a(0)=1`
-/

namespace A257201.P1689457791742467785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A257200 (1 + n) + a (n - 1)

end

end A257201.P1689457791742467785

namespace A257201

/-- `A257200(1+n)+a(n-1)` -/
def P1689457791742467785.Spec : Prop :=
  ∀ n, P1689457791742467785.a n = A257201 (n + 1)

end A257201

/-! ## A257201.P4996267714522433492

`A097298(n)-A027765(n+4)`
-/

namespace A257201.P4996267714522433492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097298 n - A027765 (n + 4)

end

end A257201.P4996267714522433492

namespace A257201

/-- `A097298(n)-A027765(n+4)` -/
def P4996267714522433492.Spec : Prop :=
  ∀ n, P4996267714522433492.a n = A257201 (n + 1)

end A257201

/-! ## A257201.P14600852850294154427

`2*A001779(n)-A166189(n)`
-/

namespace A257201.P14600852850294154427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001779 n - A166189 n

end

end A257201.P14600852850294154427

namespace A257201

/-- `2*A001779(n)-A166189(n)` -/
def P14600852850294154427.Spec : Prop :=
  ∀ n, P14600852850294154427.a n = A257201 (n + 1)

end A257201

/-! ## A257201.P726491260188484987

`∑[A005584(n+1)]-A040977(n)`
-/

namespace A257201.P726491260188484987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005584 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A040977 n

end

end A257201.P726491260188484987

namespace A257201

/-- `∑[A005584(n+1)]-A040977(n)` -/
def P726491260188484987.Spec : Prop :=
  ∀ n, P726491260188484987.a n = A257201 (n + 1)

end A257201

/-! ## A257201.P5429076622328451685

`A000580(n+7)-A000579(n+5)`
-/

namespace A257201.P5429076622328451685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7) - A000579 (n + 5)

end

end A257201.P5429076622328451685

namespace A257201

/-- `A000580(n+7)-A000579(n+5)` -/
def P5429076622328451685.Spec : Prop :=
  ∀ n, P5429076622328451685.a n = A257201 (n + 1)

end A257201

/-! ## A257201.P3205179143312181410

`A236376(A167614(n+2))`
-/

namespace A257201.P3205179143312181410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236376 (A167614 (n + 2)).toNat

end

end A257201.P3205179143312181410

namespace A257201

/-- `A236376(A167614(n+2))` -/
def P3205179143312181410.Spec : Prop :=
  ∀ n, P3205179143312181410.a n = A257201 (n + 1)

end A257201

/-! ## A257201.P14088868126943983677

`A072405(A000124(n+7)+6)`
-/

namespace A257201.P14088868126943983677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072405 (A000124 (n + 7) + 6).toNat

end

end A257201.P14088868126943983677

namespace A257201

/-- `A072405(A000124(n+7)+6)` -/
def P14088868126943983677.Spec : Prop :=
  ∀ n, P14088868126943983677.a n = A257201 (n + 1)

end A257201

/-! ## A257201.P10683470493949250852

`A000580(n+7)-A097805(eq[6, A025581(n)])`
-/

namespace A257201.P10683470493949250852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (n + 7) - A097805 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A257201.P10683470493949250852

namespace A257201

/-- `A000580(n+7)-A097805(eq[6, A025581(n)])` -/
def P10683470493949250852.Spec : Prop :=
  ∀ n, P10683470493949250852.a n = A257201 (n + 1)

end A257201

/-!
# A257202: Number of (n+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the diagonal and antidiagonal minus the two minimums of the central column and central row nondecreasing horizontally and vertically.

The programs for A257202, there is no canonical definition to state claims against.
-/

/-! ## A257202.P2139949245536247633

`A257209((n+1)²+n²)`
-/

namespace A257202.P2139949245536247633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 ((n + 1) ^ 2 + n ^ 2)

end

end A257202.P2139949245536247633

/-!
# A257203: Number of (n+2)X(2+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the diagonal and antidiagonal minus the two minimums of the central column and central row nondecreasing horizontally and vertically.

The programs for A257203, there is no canonical definition to state claims against.
-/

/-! ## A257203.P3138311382724874823

`A257209(∑[n+1]+2)`
-/

namespace A257203.P3138311382724874823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A257203.P3138311382724874823

/-! ## A257203.P10071221890630836894

`record[A010054(n)*A257209(n+2)]`
-/

namespace A257203.P10071221890630836894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A257209 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257203.P10071221890630836894

/-! ## A257203.P14113310195781519111

`record[gcd(A141169(n), A257209(n+2))]`
-/

namespace A257203.P14113310195781519111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A141169 n) (A257209 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257203.P14113310195781519111

/-! ## A257203.P8813651002288815878

`record[A257209(A133263(A008612(n)))]`
-/

namespace A257203.P8813651002288815878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (A133263 (A008612 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257203.P8813651002288815878

/-! ## A257203.P8727711695346270842

`record[A257209(A152948(A344180(n)))]`
-/

namespace A257203.P8727711695346270842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (A152948 (A344180 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257203.P8727711695346270842

/-!
# A257204: Number of (n+2)X(3+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the diagonal and antidiagonal minus the two minimums of the central column and central row nondecreasing horizontally and vertically.

The programs for A257204, there is no canonical definition to state claims against.
-/

/-! ## A257204.P11914210835414126821

`record[A257209(∑[n-2]+6)]`
-/

namespace A257204.P11914210835414126821
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (∑ j ∈ Finset.range (n + 1), f2 j + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257204.P11914210835414126821

/-! ## A257204.P13487029966433133775

`A257209(A167614(n+1))`
-/

namespace A257204.P13487029966433133775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (A167614 (n + 1)).toNat

end

end A257204.P13487029966433133775

/-! ## A257204.P9928035496823149280

`A257209(∑[n+3]+1)`
-/

namespace A257204.P9928035496823149280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A257204.P9928035496823149280

/-!
# A257205: Number of (n+2)X(4+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the diagonal and antidiagonal minus the two minimums of the central column and central row nondecreasing horizontally and vertically.

The programs for A257205, there is no canonical definition to state claims against.
-/

/-! ## A257205.P14734140371981493768

`A257209(∑[n+3]+7)`
-/

namespace A257205.P14734140371981493768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A257205.P14734140371981493768

/-!
# A257206: Number of (n+2) X (5+2) 0..1 arrays with every 3 X 3 subblock sum of the two sums of the diagonal and antidiagonal minus the two minimums of the central column and central row nondecreasing horizontally and vertically.

The programs for A257206, there is no canonical definition to state claims against.
-/

/-! ## A257206.P7998826266530408489

`A257209(A167499(n+3))`
-/

namespace A257206.P7998826266530408489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (A167499 (n + 3)).toNat

end

end A257206.P7998826266530408489

/-! ## A257206.P1297949312787424369

`A257209(∑[n+5]+6)`
-/

namespace A257206.P1297949312787424369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A257206.P1297949312787424369

/-!
# A257207: Number of (n+2)X(6+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the diagonal and antidiagonal minus the two minimums of the central column and central row nondecreasing horizontally and vertically.

The programs for A257207, there is no canonical definition to state claims against.
-/

/-! ## A257207.P12044457940049502264

`A257209(A000124(n+5)+5)`
-/

namespace A257207.P12044457940049502264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (A000124 (n + 5) + 5).toNat

end

end A257207.P12044457940049502264

/-! ## A257207.P8680834551944631557

`A257209((n+4)²-∑[n+1]+1)`
-/

namespace A257207.P8680834551944631557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (((n + 4) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + 1).toNat

end

end A257207.P8680834551944631557

/-!
# A257208: Number of (n+2)X(7+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the diagonal and antidiagonal minus the two minimums of the central column and central row nondecreasing horizontally and vertically.

The programs for A257208, there is no canonical definition to state claims against.
-/

/-! ## A257208.P17823054030287450643

`A257209(A000217(n+6)+7)`
-/

namespace A257208.P17823054030287450643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (A000217 (n + 6) + 7).toNat

end

end A257208.P17823054030287450643

/-! ## A257208.P6980069571368949623

`A257209(A374008(n+1))`
-/

namespace A257208.P6980069571368949623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257209 (A374008 (n + 1)).toNat

end

end A257208.P6980069571368949623

/-!
# A257212: Least d>0 such that floor(n/d) - floor(n/(d+1)) <= 1.

The programs for A257212, the canonical program `A257212.P17809962343028456933` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257212 has offset 0).

The definition of A257212 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257212.P17809962343028456933

`floor(A257213(Δ[n²])/2)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A257212

/-- `floor(A257213(Δ[n²])/2)` -/
def P17809962343028456933.Spec : Prop :=
  ∀ n, P17809962343028456933.a n = A257212 n

theorem P17809962343028456933.correct : P17809962343028456933.Spec := by
  intro n
  simp only [A257212]

end A257212

/-! ## A257212.P15988717111350020070

`A123108(A257213(Δ[n²]))`
-/

namespace A257212.P15988717111350020070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A257213 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A257212.P15988717111350020070

namespace A257212

/-- `A123108(A257213(Δ[n²]))` -/
def P15988717111350020070.Spec : Prop :=
  ∀ n, P15988717111350020070.a n = A257212 n

end A257212

/-! ## A257212.P11017821782442939049

`A004526(A257213(2*n+1))`
-/

namespace A257212.P11017821782442939049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A257213 (2 * n + 1)).toNat

end

end A257212.P11017821782442939049

namespace A257212

/-- `A004526(A257213(2*n+1))` -/
def P11017821782442939049.Spec : Prop :=
  ∀ n, P11017821782442939049.a n = A257212 n

end A257212

/-! ## A257212.P13372143579524520588

`A064727(A257213(2*n+1)²)`
-/

namespace A257212.P13372143579524520588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064727 (A257213 (2 * n + 1) ^ 2).toNat

end

end A257212.P13372143579524520588

namespace A257212

/-- `A064727(A257213(2*n+1)²)` -/
def P13372143579524520588.Spec : Prop :=
  ∀ n, P13372143579524520588.a n = A257212 n

end A257212

/-! ## A257212.P544373641283577963

`A008619(A257213(2*n+1)-2)`
-/

namespace A257212.P544373641283577963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A257213 (2 * n + 1) - 2).toNat

end

end A257212.P544373641283577963

namespace A257212

/-- `A008619(A257213(2*n+1)-2)` -/
def P544373641283577963.Spec : Prop :=
  ∀ n, P544373641283577963.a n = A257212 n

end A257212

/-! ## A257212.P8253529519930836345

`A002265(2*A257213(2*n+1))`
-/

namespace A257212.P8253529519930836345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * A257213 (2 * n + 1)).toNat

end

end A257212.P8253529519930836345

namespace A257212

/-- `A002265(2*A257213(2*n+1))` -/
def P8253529519930836345.Spec : Prop :=
  ∀ n, P8253529519930836345.a n = A257212 n

end A257212

/-!
# A257213: Least d>0 such that floor(n/d) = floor(n/(d+1)).

The programs for A257213, the canonical program `A257213.P15189177021721227426` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257213 has offset 0).

The definition of A257213 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A232091, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A257213.P15189177021721227426

`A259361(n)+1+floor(sqrt(A232091(n+1)-1-n+A079813(n+1))+A079813(n+1)/2)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A257213

/-- `A259361(n)+1+floor(sqrt(A232091(n+1)-1-n+A079813(n+1))+A079813(n+1)/2)` -/
def P15189177021721227426.Spec : Prop :=
  ∀ n, P15189177021721227426.a n = A257213 n

theorem P15189177021721227426.correct : P15189177021721227426.Spec := by
  intro n
  simp only [A257213]

end A257213

/-! ## A257213.P4816828604483223119

`A257217(n)+A135034(n)`
-/

namespace A257213.P4816828604483223119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257217 n + A135034 n

end

end A257213.P4816828604483223119

namespace A257213

/-- `A257217(n)+A135034(n)` -/
def P4816828604483223119.Spec : Prop :=
  ∀ n, P4816828604483223119.a n = A257213 n

end A257213

/-! ## A257213.P9774278438049063928

`A393697(or(A328335(3*n+4), A354914(n+1)))`
-/

namespace A257213.P9774278438049063928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393697 (Int.lor (A328335 (3 * n + 4)) (A354914 (n + 1))).toNat

end

end A257213.P9774278438049063928

namespace A257213

/-- `A393697(or(A328335(3*n+4), A354914(n+1)))` -/
def P9774278438049063928.Spec : Prop :=
  ∀ n, P9774278438049063928.a n = A257213 n

end A257213

/-! ## A257213.P734101532958694652

`A297770(A090581(n+1)-floor((2*n+1)/3))`
-/

namespace A257213.P734101532958694652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297770 (A090581 (n + 1) - ⌊(2 * n + 1 : ℚ) / 3⌋).toNat

end

end A257213.P734101532958694652

namespace A257213

/-- `A297770(A090581(n+1)-floor((2*n+1)/3))` -/
def P734101532958694652.Spec : Prop :=
  ∀ n, P734101532958694652.a n = A257213 n

end A257213

/-! ## A257213.P17746192593219057504

`A023516(A000225(n)+A000040(n+1))`
-/

namespace A257213.P17746192593219057504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023516 (A000225 n + A000040 (n + 1)).toNat

end

end A257213.P17746192593219057504

namespace A257213

/-- `A023516(A000225(n)+A000040(n+1))` -/
def P17746192593219057504.Spec : Prop :=
  ∀ n, P17746192593219057504.a n = A257213 n

end A257213

/-!
# A257214: E.g.f.: C(x) = Sum_{n>=0} cosh((2*n+1)*x) * x^n / (1 + x^(2*n+1)).

The programs for A257214, there is no canonical definition to state claims against.
-/

/-! ## A257214.P4828572088148851517

`A190202(A250001(n))-n`
-/

namespace A257214.P4828572088148851517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190202 (A250001 n).toNat - (n : ℤ)

end

end A257214.P4828572088148851517

/-!
# A257215: E.g.f.: S(x) = Sum_{n>=0} sinh((2*n+1)*x) * x^n / (1 - x^(2*n+1)).

The programs for A257215, there is no canonical definition to state claims against.
-/

/-! ## A257215.P9963467291369734578

`A257216(n+1)-A257214(n+1)`
-/

namespace A257215.P9963467291369734578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257216 (n + 1) - A257214 (n + 1)

end

end A257215.P9963467291369734578

/-!
# A257216: E.g.f.: Sum_{n>=0} exp((2*n+1)*x) * (1 - x^(2*n+1)*exp(-(4*n+2)*x)) * x^n/(1 - x^(4*n+2)).

The programs for A257216, there is no canonical definition to state claims against.
-/

/-! ## A257216.P346494548511670703

`A273064(A383605(n))`
-/

namespace A257216.P346494548511670703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273064 (A383605 n).toNat

end

end A257216.P346494548511670703

/-!
# A257217: A257213 - A003059, where A257213(n) = min{d>0 | floor(n/d) = floor(n/(d+1))}, A003059(n) = ceiling(sqrt(n)).

The programs for A257217, there is no canonical definition to state claims against.
-/

/-! ## A257217.P13967132361752328737

`floor(A257213(n)-sqrt(n))`
-/

namespace A257217.P13967132361752328737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A257213 n : ℝ) - Real.sqrt (n : ℝ)⌋

end

end A257217.P13967132361752328737

/-! ## A257217.P17526946771698449569

`A257213(n)-A135034(n)`
-/

namespace A257217.P17526946771698449569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257213 n - A135034 n

end

end A257217.P17526946771698449569

/-! ## A257217.P12889423351673045113

`A257213(n)-sqrt(A048761(n))`
-/

namespace A257217.P12889423351673045113
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A257213 n : ℝ) - Real.sqrt (A048761 n : ℝ)

end

end A257217.P12889423351673045113

/-! ## A257217.P12638947302615597884

`A257213(n)-ceil(sqrt(A232091(n)))`
-/

namespace A257217.P12638947302615597884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257213 n - ⌈Real.sqrt (A232091 n : ℝ)⌉

end

end A257217.P12638947302615597884

/-! ## A257217.P3932187328349440459

`A257213(n)-∑[char[A002522(n)]]`
-/

namespace A257217.P3932187328349440459
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257213 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A257217.P3932187328349440459

/-! ## A257217.P18050314993915347304

`A257213(n)-A000194(ceil(sqrt(n))²)`
-/

namespace A257217.P18050314993915347304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257213 n - A000194 (⌈Real.sqrt (n : ℝ)⌉ ^ 2).toNat

end

end A257217.P18050314993915347304

/-! ## A257217.P13278180585483610291

`char[n²]+A257213(n)-A003059(n+1)`
-/

namespace A257217.P13278180585483610291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A257213 n - A003059 (n + 1))

end

end A257217.P13278180585483610291

/-!
# A257218: Lexicographically earliest sequence of distinct positive integers such that gcd(a(n), a(n-1)) takes no value more than twice.

The programs for A257218, there is no canonical definition to state claims against.
-/

/-! ## A257218.P9604795710667345355

`fo[A257122(n+1)-1]+1`
-/

namespace A257218.P9604795710667345355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257122 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A257218.P9604795710667345355

/-!
# A257219: Numbers that have at least one divisor containing the digit 2 in base 10.

The programs for A257219, the canonical program `A257219.P11131234933796199561` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257219 has offset 1).

The definition of A257219 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7823 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257219.P11131234933796199561

`lt[0, A387394(1+n)]+1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A257219

/-- `lt[0, A387394(1+n)]+1` -/
def P11131234933796199561.Spec : Prop :=
  ∀ n, (P11131234933796199561.a n : ℤ) = A257219 (n + 1)

theorem P11131234933796199561.correct : P11131234933796199561.Spec := by
  intro n
  simp only [A257219, Nat.add_sub_cancel]

end A257219

/-! ## A257219.P2632069805879215310

`eq[1, A057427(A387394(n+1))]+1`
-/

namespace A257219.P2632069805879215310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A387394 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A257219.P2632069805879215310

namespace A257219

/-- `eq[1, A057427(A387394(n+1))]+1` -/
def P2632069805879215310.Spec : Prop :=
  ∀ n, (P2632069805879215310.a n : ℤ) = A257219 (n + 1)

end A257219

/-! ## A257219.P2604883569881410177

`∑[A000034(A045306(n+1))]`
-/

namespace A257219.P2604883569881410177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A045306 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257219.P2604883569881410177

namespace A257219

/-- `∑[A000034(A045306(n+1))]` -/
def P2604883569881410177.Spec : Prop :=
  ∀ n, P2604883569881410177.a n = A257219 (n + 1)

end A257219

/-!
# A257220: Numbers that have at least one divisor containing the digit 3 in base 10.

The programs for A257220, the canonical program `A257220.P9530330673359379265` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257220 has offset 1).

The definition of A257220 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8394 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257220.P9530330673359379265

`lt[0, A387463(1+n)]+1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A257220

/-- `lt[0, A387463(1+n)]+1` -/
def P9530330673359379265.Spec : Prop :=
  ∀ n, (P9530330673359379265.a n : ℤ) = A257220 (n + 1)

theorem P9530330673359379265.correct : P9530330673359379265.Spec := by
  intro n
  simp only [A257220, Nat.add_sub_cancel]

end A257220

/-! ## A257220.P17351674563444466986

`lt[2, 2*a(A387463(n))]` with `a(0)=1`
-/

namespace A257220.P17351674563444466986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 * f2 (A387463 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257220.P17351674563444466986

namespace A257220

/-- `lt[2, 2*a(A387463(n))]` -/
def P17351674563444466986.Spec : Prop :=
  ∀ n, (P17351674563444466986.a n : ℤ) = A257220 (n + 1)

end A257220

/-! ## A257220.P6997837746761317810

`lt[A346154(n+1), A056534(A327631(n+1))]`
-/

namespace A257220.P6997837746761317810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346154 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056534 (A327631 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257220.P6997837746761317810

namespace A257220

/-- `lt[A346154(n+1), A056534(A327631(n+1))]` -/
def P6997837746761317810.Spec : Prop :=
  ∀ n, (P6997837746761317810.a n : ℤ) = A257220 (n + 1)

end A257220

/-!
# A257221: Numbers that have at least one divisor containing the digit 4 in base 10.

The programs for A257221, there is no canonical definition to state claims against.
-/

/-! ## A257221.P11797506438087608715

`eq[A170957(n), A361967(n+1)]`
-/

namespace A257221.P11797506438087608715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170957 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361967 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257221.P11797506438087608715

/-! ## A257221.P2658655862844913903

`eq[A284316(n), A369961(n)]`
-/

namespace A257221.P2658655862844913903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284316 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369961 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257221.P2658655862844913903

/-! ## A257221.P5736004626338232261

`eq[A165634(n+1), A173732(n)]`
-/

namespace A257221.P5736004626338232261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165634 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173732 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257221.P5736004626338232261

/-! ## A257221.P6025859449081363922

`eq[A147599(n), A361967(n+1)]`
-/

namespace A257221.P6025859449081363922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147599 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361967 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257221.P6025859449081363922

/-!
# A257222: Numbers that have at least one divisor containing the digit 5 in base 10.

The programs for A257222, there is no canonical definition to state claims against.
-/

/-! ## A257222.P11939821281170262075

`eq[0, A204690(A061205(n))]`
-/

namespace A257222.P11939821281170262075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204690 (A061205 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257222.P11939821281170262075

/-! ## A257222.P15915337656942450004

`A350744(A004907(n+2))`
-/

namespace A257222.P15915337656942450004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350744 (A004907 (n + 2)).toNat

end

end A257222.P15915337656942450004

/-! ## A257222.P18042439969970945770

`A350744(A077741(n+1))`
-/

namespace A257222.P18042439969970945770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350744 (A077741 (n + 1)).toNat

end

end A257222.P18042439969970945770

/-!
# A257223: Numbers that have at least one divisor containing the digit 6 in base 10.

The programs for A257223, there is no canonical definition to state claims against.
-/

/-! ## A257223.P827101952494529098

`lt[gcd(A083893(n+1), A305911(3*n+5)), 2]+1`
-/

namespace A257223.P827101952494529098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083893 (n + 1)) (A305911 (3 * n + 5))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A257223.P827101952494529098

/-! ## A257223.P16999587638096100249

`lt[A364019(n+1), A374012(n+1)]+1`
-/

namespace A257223.P16999587638096100249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374012 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A257223.P16999587638096100249

/-! ## A257223.P11556163471759385909

`lt[gcd(A083893(n+1), A317611(3*(n+1))), 2]+1`
-/

namespace A257223.P11556163471759385909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083893 (n + 1)) (A317611 (3 * (n + 1)))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A257223.P11556163471759385909

/-! ## A257223.P15652569003666872281

`lt[A016114(A347381(2*n+3)), A035363(n)]`
-/

namespace A257223.P15652569003666872281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016114 (A347381 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257223.P15652569003666872281

/-! ## A257223.P4488655660233752746

`A020725(lt[A335460(2*n+3), A083916(n+1)])`
-/

namespace A257223.P4488655660233752746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335460 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083916 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A257223.P4488655660233752746

/-!
# A257224: Numbers that have at least one divisor containing the digit 7 in base 10.

The programs for A257224, there is no canonical definition to state claims against.
-/

/-! ## A257224.P16327837472442584624

`A131209(eq[1, A083894(n+1)])`
-/

namespace A257224.P16327837472442584624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131209 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A257224.P16327837472442584624

/-! ## A257224.P8581319616475870504

`A293754(eq[1, A083894(n+1)])`
-/

namespace A257224.P8581319616475870504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293754 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A257224.P8581319616475870504

/-! ## A257224.P6724515471353042974

`lt[1, A083917(n+1)^A000040(A055998(2*(n+1)))+1]+1`
-/

namespace A257224.P6724515471353042974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083917 (n + 1) : ℚ) ^ (A000040 (A055998 (2 * (n + 1))).toNat : ℤ) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A257224.P6724515471353042974

/-!
# A257225: Numbers that have at least one divisor containing the digit 8 in base 10.

The programs for A257225, there is no canonical definition to state claims against.
-/

/-! ## A257225.P2190267335978111069

`lt[A379671(n+1), A083895(n+1)]+1`
-/

namespace A257225.P2190267335978111069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379671 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083895 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A257225.P2190267335978111069

/-! ## A257225.P464910637953642005

`A293754(lt[0, A083895(n+1)])`
-/

namespace A257225.P464910637953642005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083895 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293754 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A257225.P464910637953642005

/-! ## A257225.P9959099902259070978

`lt[A010673(n), A083895(A160755(n+1))]`
-/

namespace A257225.P9959099902259070978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083895 (A160755 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257225.P9959099902259070978

/-! ## A257225.P17240418000289431658

`lt[A083895(n+1), A083895(A160755(n+1))]`
-/

namespace A257225.P17240418000289431658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083895 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083895 (A160755 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257225.P17240418000289431658

/-!
# A257226: Numbers that have at least one divisor containing the digit 9 in base 10.

The programs for A257226, there is no canonical definition to state claims against.
-/

/-! ## A257226.P251694369450568959

`lt[4, a(A083896(n))²]` with `a(0)=2`
-/

namespace A257226.P251694369450568959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (A083896 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257226.P251694369450568959

/-! ## A257226.P6494254846316520145

`lt[0, A083896(1+n)]+1`
-/

namespace A257226.P6494254846316520145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083896 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A257226.P6494254846316520145

/-! ## A257226.P8807067772462020693

`lt[8, A209928(n+1)]+1`
-/

namespace A257226.P8807067772462020693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209928 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A257226.P8807067772462020693

/-! ## A257226.P4000696586285762090

`lt[0, A083896(A028310(n))]`
-/

namespace A257226.P4000696586285762090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083896 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A257226.P4000696586285762090

/-! ## A257226.P9165172891323808004

`A020725(lt[0, A083896(n+1)])`
-/

namespace A257226.P9165172891323808004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083896 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A257226.P9165172891323808004

/-! ## A257226.P7341776600132504039

`eq[1, A000010(a(A083896(n)))]` with `a(0)=3`
-/

namespace A257226.P7341776600132504039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000010 (f2 (A083896 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257226.P7341776600132504039

/-! ## A257226.P15661243067314726513

`eq[1, A000045(a(A083896(n)))]` with `a(0)=3`
-/

namespace A257226.P15661243067314726513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000045 (f2 (A083896 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257226.P15661243067314726513

/-! ## A257226.P5014238461746937773

`comp[(1-A083896(n+1))*(n+1)]`
-/

namespace A257226.P5014238461746937773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A083896 (n + 1)) * (n + 1 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A257226.P5014238461746937773

/-!
# A257229: Pentatorial sequence.

The programs for A257229, there is no canonical definition to state claims against.
-/

/-! ## A257229.P4786532692822251733

`(n-1)^C(27, col(n))`
-/

namespace A257229.P4786532692822251733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ Nat.choose 27 (SequenceMachineLib.triCol n)

end

end A257229.P4786532692822251733

/-!
# A257230: Floor(sqrt(q)-(q-p)), where p and q are consecutive primes.

The programs for A257230, the canonical program `A257230.P9904319779967469348` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257230 has offset 1).

The definition of A257230 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257230.P9904319779967469348

`floor(sqrt(A000040(n+2))-(A000040(n+2)-A000040(n+1)))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A257230

/-- `floor(sqrt(A000040(n+2))-(A000040(n+2)-A000040(n+1)))` -/
def P9904319779967469348.Spec : Prop :=
  ∀ n, P9904319779967469348.a n = A257230 (n + 1)

theorem P9904319779967469348.correct : P9904319779967469348.Spec := by
  intro n
  simp only [A257230, Nat.add_sub_cancel]

end A257230

/-! ## A257230.P3583423737175485271

`A006093(1+n)-A165994(n+2)`
-/

namespace A257230.P3583423737175485271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (1 + n) - A165994 (n + 2)

end

end A257230.P3583423737175485271

namespace A257230

/-- `A006093(1+n)-A165994(n+2)` -/
def P3583423737175485271.Spec : Prop :=
  ∀ n, P3583423737175485271.a n = A257230 (n + 1)

end A257230

/-! ## A257230.P10414957893110658851

`A000040(n+1)-(A165994(n+2)+1)`
-/

namespace A257230.P10414957893110658851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - (A165994 (n + 2) + 1)

end

end A257230.P10414957893110658851

namespace A257230

/-- `A000040(n+1)-(A165994(n+2)+1)` -/
def P10414957893110658851.Spec : Prop :=
  ∀ n, P10414957893110658851.a n = A257230 (n + 1)

end A257230

/-! ## A257230.P11021244228243651147

`A000006(n+2)-A001223(n+1)`
-/

namespace A257230.P11021244228243651147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (n + 2) - A001223 (n + 1)

end

end A257230.P11021244228243651147

namespace A257230

/-- `A000006(n+2)-A001223(n+1)` -/
def P11021244228243651147.Spec : Prop :=
  ∀ n, P11021244228243651147.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11021244228243651147.correct : P11021244228243651147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P11021244228243651147.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P7173402734559991448

`A000040(n+1)-A112045(n+2)`
-/

namespace A257230.P7173402734559991448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A112045 (n + 2)

end

end A257230.P7173402734559991448

namespace A257230

/-- `A000040(n+1)-A112045(n+2)` -/
def P7173402734559991448.Spec : Prop :=
  ∀ n, P7173402734559991448.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7173402734559991448.correct : P7173402734559991448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P7173402734559991448.a, A257230.P9904319779967469348.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A112045, A112045.P4691997246529510817.a, A028391, A028391.P17198271841435315725.a]

end A257230

/-! ## A257230.P13096777527891821589

`A182986(n+2)-A112045(n+2)`
-/

namespace A257230.P13096777527891821589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 2) - A112045 (n + 2)

end

end A257230.P13096777527891821589

namespace A257230

/-- `A182986(n+2)-A112045(n+2)` -/
def P13096777527891821589.Spec : Prop :=
  ∀ n, P13096777527891821589.a n = A257230 (n + 1)

end A257230

/-! ## A257230.P14645500751029840276

`A000006(n+2)-Δ[A000040(n+1)]`
-/

namespace A257230.P14645500751029840276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (n + 2) - (f1 (n + 1) - f1 n)

end

end A257230.P14645500751029840276

namespace A257230

/-- `A000006(n+2)-Δ[A000040(n+1)]` -/
def P14645500751029840276.Spec : Prop :=
  ∀ n, P14645500751029840276.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14645500751029840276.correct : P14645500751029840276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P14645500751029840276.f1, A257230.P14645500751029840276.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P10604727031871247774

`A000040(n+1)+A000006(n+2)-A000040(n+2)`
-/

namespace A257230.P10604727031871247774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A000006 (n + 2) - A000040 (n + 2))

end

end A257230.P10604727031871247774

namespace A257230

/-- `A000040(n+1)+A000006(n+2)-A000040(n+2)` -/
def P10604727031871247774.Spec : Prop :=
  ∀ n, P10604727031871247774.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10604727031871247774.correct : P10604727031871247774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P10604727031871247774.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P2986144984455517068

`A006093(n+1)+A000006(n+2)-A006093(n+2)`
-/

namespace A257230.P2986144984455517068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (A000006 (n + 2) - A006093 (n + 2))

end

end A257230.P2986144984455517068

namespace A257230

/-- `A006093(n+1)+A000006(n+2)-A006093(n+2)` -/
def P2986144984455517068.Spec : Prop :=
  ∀ n, P2986144984455517068.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2986144984455517068.correct : P2986144984455517068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P2986144984455517068.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P10656008259931027426

`A008864(n+1)+A000006(n+2)-A008864(n+2)`
-/

namespace A257230.P10656008259931027426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + (A000006 (n + 2) - A008864 (n + 2))

end

end A257230.P10656008259931027426

namespace A257230

/-- `A008864(n+1)+A000006(n+2)-A008864(n+2)` -/
def P10656008259931027426.Spec : Prop :=
  ∀ n, P10656008259931027426.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10656008259931027426.correct : P10656008259931027426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P10656008259931027426.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P2284411679561623343

`A014689(n+1)+A000006(n+2)-A014692(n+2)`
-/

namespace A257230.P2284411679561623343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1) + (A000006 (n + 2) - A014692 (n + 2))

end

end A257230.P2284411679561623343

namespace A257230

/-- `A014689(n+1)+A000006(n+2)-A014692(n+2)` -/
def P2284411679561623343.Spec : Prop :=
  ∀ n, P2284411679561623343.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2284411679561623343.correct : P2284411679561623343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P2284411679561623343.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a, A014692, A014692.P2004927767556050134.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P15192536265176163787

`A086801(n+1)+A000006(n+2)-A086801(n+2)`
-/

namespace A257230.P15192536265176163787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 1) + (A000006 (n + 2) - A086801 (n + 2))

end

end A257230.P15192536265176163787

namespace A257230

/-- `A086801(n+1)+A000006(n+2)-A086801(n+2)` -/
def P15192536265176163787.Spec : Prop :=
  ∀ n, P15192536265176163787.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15192536265176163787.correct : P15192536265176163787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P15192536265176163787.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A086801, A086801.P17699144881820784956.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P5713134368108145011

`A113935(n+1)+A000006(n+2)-A113935(n+2)`
-/

namespace A257230.P5713134368108145011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) + (A000006 (n + 2) - A113935 (n + 2))

end

end A257230.P5713134368108145011

namespace A257230

/-- `A113935(n+1)+A000006(n+2)-A113935(n+2)` -/
def P5713134368108145011.Spec : Prop :=
  ∀ n, P5713134368108145011.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5713134368108145011.correct : P5713134368108145011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P5713134368108145011.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A113935, A113935.P8490065931569907193.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P11410374268067145247

`A175222(n+1)+A000006(n+2)-A175222(n+2)`
-/

namespace A257230.P11410374268067145247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175222 (n + 1) + (A000006 (n + 2) - A175222 (n + 2))

end

end A257230.P11410374268067145247

namespace A257230

/-- `A175222(n+1)+A000006(n+2)-A175222(n+2)` -/
def P11410374268067145247.Spec : Prop :=
  ∀ n, P11410374268067145247.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11410374268067145247.correct : P11410374268067145247.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P11410374268067145247.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175222, A175222.P10933161600630644520.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P2937379005603139919

`A175224(n+1)+A000006(n+2)-A175224(n+2)`
-/

namespace A257230.P2937379005603139919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175224 (n + 1) + (A000006 (n + 2) - A175224 (n + 2))

end

end A257230.P2937379005603139919

namespace A257230

/-- `A175224(n+1)+A000006(n+2)-A175224(n+2)` -/
def P2937379005603139919.Spec : Prop :=
  ∀ n, P2937379005603139919.a n = A257230 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2937379005603139919.correct : P2937379005603139919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257230] [A257230.P2937379005603139919.a, A257230.P9904319779967469348.a] [A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175224, A175224.P1386793928636688251.a, A000196, A000196.P15434771586934192083.a]

end A257230

/-! ## A257230.P10552579109561915946

`A000006(n+2)+A162177(n+2)-A014689(n+2)`
-/

namespace A257230.P10552579109561915946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (n + 2) + (A162177 (n + 2) - A014689 (n + 2))

end

end A257230.P10552579109561915946

namespace A257230

/-- `A000006(n+2)+A162177(n+2)-A014689(n+2)` -/
def P10552579109561915946.Spec : Prop :=
  ∀ n, P10552579109561915946.a n = A257230 (n + 1)

end A257230

/-! ## A257230.P4031452748113865202

`eq[2, A005127(n+1)]-A165994(n+2)`
-/

namespace A257230.P4031452748113865202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005127 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - A165994 (n + 2)

end

end A257230.P4031452748113865202

namespace A257230

/-- `eq[2, A005127(n+1)]-A165994(n+2)` -/
def P4031452748113865202.Spec : Prop :=
  ∀ n, P4031452748113865202.a n = A257230 (n + 1)

end A257230

/-! ## A257230.P16526387902549201419

`p?[A173517(n)]-A173517(A000040(n+2))`
-/

namespace A257230.P16526387902549201419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173517 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A173517 (A000040 (n + 2)).toNat

end

end A257230.P16526387902549201419

namespace A257230

/-- `p?[A173517(n)]-A173517(A000040(n+2))` -/
def P16526387902549201419.Spec : Prop :=
  ∀ n, P16526387902549201419.a n = A257230 (n + 1)

end A257230

/-!
# A257231: a(n) = n^2 mod p where p is the least prime greater than n.

The programs for A257231, the canonical program `A257231.P13727271294226121657` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257231 has offset 1).

The definition of A257231 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257231.P9360952015152051477

`(n+1)²%A151800(n+1)`
-/

namespace A257231.P9360952015152051477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1) ^ 2 : ℤ) (A151800 (n + 1))

end

end A257231.P9360952015152051477

namespace A257231

/-- `(n+1)²%A151800(n+1)` -/
def P9360952015152051477.Spec : Prop :=
  ∀ n, P9360952015152051477.a n = A257231 (n + 1)

end A257231

/-! ## A257231.P13727271294226121657

`((n+1)*(n+1))%A000040(∑[A010051(n+1)]+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A257231

/-- `((n+1)*(n+1))%A000040(∑[A010051(n+1)]+1)` -/
def P13727271294226121657.Spec : Prop :=
  ∀ n, P13727271294226121657.a n = A257231 (n + 1)

theorem P13727271294226121657.correct : P13727271294226121657.Spec := by
  intro n
  simp only [A257231, Nat.add_sub_cancel]

end A257231

/-! ## A257231.P11643986725264417992

`∑[2*n+1]%A007918(n+2)`
-/

namespace A257231.P11643986725264417992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A007918 (n + 2))

end

end A257231.P11643986725264417992

namespace A257231

/-- `∑[2*n+1]%A007918(n+2)` -/
def P11643986725264417992.Spec : Prop :=
  ∀ n, P11643986725264417992.a n = A257231 (n + 1)

end A257231

/-! ## A257231.P16924388186399632038

`A000290(n+1)%A159477(n+2)`
-/

namespace A257231.P16924388186399632038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 (n + 1)) (A159477 (n + 2))

end

end A257231.P16924388186399632038

namespace A257231

/-- `A000290(n+1)%A159477(n+2)` -/
def P16924388186399632038.Spec : Prop :=
  ∀ n, P16924388186399632038.a n = A257231 (n + 1)

end A257231

/-! ## A257231.P7038379779641540579

`record[A060734(n+1)]%(A151800(n+1)%A358931(n+3))`
-/

namespace A257231.P7038379779641540579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060734 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (Int.tmod (A151800 (n + 1)) (A358931 (n + 3)))

end

end A257231.P7038379779641540579

namespace A257231

/-- `record[A060734(n+1)]%(A151800(n+1)%A358931(n+3))` -/
def P7038379779641540579.Spec : Prop :=
  ∀ n, P7038379779641540579.a n = A257231 (n + 1)

end A257231

/-!
# A257232: Triangle T(n, k) with the natural numbers in columns with nonprime k and the nonnegative numbers in columns with prime k, for 1 <= k <= n.

The programs for A257232, the canonical program `A257232.P2067052085947097727` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257232 has offset 1).

The definition of A257232 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257232.P2067052085947097727

`row(n)+1-col(n)-A010051(col(n)+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A257232

/-- `row(n)+1-col(n)-A010051(col(n)+1)` -/
def P2067052085947097727.Spec : Prop :=
  ∀ n, P2067052085947097727.a n = A257232 (n + 1)

theorem P2067052085947097727.correct : P2067052085947097727.Spec := by
  intro n
  simp only [A257232, Nat.add_sub_cancel]

end A257232

/-! ## A257232.P7695953621216600223

`row(n-∑{p}[A002260(n+1), #])-col(n)+1`
-/

namespace A257232.P7695953621216600223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow ((n : ℤ) - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ)).toNat : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1

end

end A257232.P7695953621216600223

namespace A257232

/-- `row(n-∑{p}[A002260(n+1), #])-col(n)+1` -/
def P7695953621216600223.Spec : Prop :=
  ∀ n, P7695953621216600223.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P9321401841835547107

`A025581(n)+A005171(col(n)+1)`
-/

namespace A257232.P9321401841835547107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + A005171 (SequenceMachineLib.triCol n + 1)

end

end A257232.P9321401841835547107

namespace A257232

/-- `A025581(n)+A005171(col(n)+1)` -/
def P9321401841835547107.Spec : Prop :=
  ∀ n, P9321401841835547107.a n = A257232 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9321401841835547107.correct : P9321401841835547107.Spec := by
  intro n
  simp only [A257232, Nat.add_sub_cancel, A257232.P9321401841835547107.a, A257232.P2067052085947097727.a, A005171, A005171.P15860856746370777121.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A025581, A025581.P16112744757063613497.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A257232

/-! ## A257232.P16386039173933668682

`A004736(n+1)-A143538(n+1)`
-/

namespace A257232.P16386039173933668682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) - A143538 (n + 1)

end

end A257232.P16386039173933668682

namespace A257232

/-- `A004736(n+1)-A143538(n+1)` -/
def P16386039173933668682.Spec : Prop :=
  ∀ n, P16386039173933668682.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P16281104899326607879

`A025581(n)+1-A143538(n+1)`
-/

namespace A257232.P16281104899326607879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + 1 - A143538 (n + 1)

end

end A257232.P16281104899326607879

namespace A257232

/-- `A025581(n)+1-A143538(n+1)` -/
def P16281104899326607879.Spec : Prop :=
  ∀ n, P16281104899326607879.a n = A257232 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16281104899326607879.correct : P16281104899326607879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257232] [A257232.P16281104899326607879.a, A257232.P2067052085947097727.a] [A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A025581, A025581.P16112744757063613497.a, A143538, A143538.P17358070422668101230.a, A002260, A002260.P9170571874073898642.a]

end A257232

/-! ## A257232.P10013433441162970286

`A127739(n+1)-(A143538(n+1)+n)`
-/

namespace A257232.P10013433441162970286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127739 (n + 1) - (A143538 (n + 1) + (n : ℤ))

end

end A257232.P10013433441162970286

namespace A257232

/-- `A127739(n+1)-(A143538(n+1)+n)` -/
def P10013433441162970286.Spec : Prop :=
  ∀ n, P10013433441162970286.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P3333175694716198109

`A005171(A002260(n+1))+row(n)-col(n)`
-/

namespace A257232.P3333175694716198109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A002260 (n + 1)).toNat + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A257232.P3333175694716198109

namespace A257232

/-- `A005171(A002260(n+1))+row(n)-col(n)` -/
def P3333175694716198109.Spec : Prop :=
  ∀ n, P3333175694716198109.a n = A257232 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3333175694716198109.correct : P3333175694716198109.Spec := by
  sequence_tactic Tactics.window7_closers_references [A257232] [A257232.P3333175694716198109.a, A257232.P2067052085947097727.a] [A002260, A002260.P9170571874073898642.a, A005171, A005171.P15860856746370777121.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A257232

/-! ## A257232.P5324640625945458585

`A025581(n)+A005171(A002260(n+1))`
-/

namespace A257232.P5324640625945458585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + A005171 (A002260 (n + 1)).toNat

end

end A257232.P5324640625945458585

namespace A257232

/-- `A025581(n)+A005171(A002260(n+1))` -/
def P5324640625945458585.Spec : Prop :=
  ∀ n, P5324640625945458585.a n = A257232 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5324640625945458585.correct : P5324640625945458585.Spec := by
  sequence_tactic Tactics.window7_closers_references [A257232] [A257232.P5324640625945458585.a, A257232.P2067052085947097727.a] [A002260, A002260.P9170571874073898642.a, A005171, A005171.P15860856746370777121.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A025581, A025581.P16112744757063613497.a]

end A257232

/-! ## A257232.P10681091827080968908

`A001057(A099375(n))-A143538(n+1)`
-/

namespace A257232.P10681091827080968908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A099375 n).toNat - A143538 (n + 1)

end

end A257232.P10681091827080968908

namespace A257232

/-- `A001057(A099375(n))-A143538(n+1)` -/
def P10681091827080968908.Spec : Prop :=
  ∀ n, P10681091827080968908.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P7382735412811075969

`A004736(n+1)-A010051(A002260(n+1))`
-/

namespace A257232.P7382735412811075969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) - A010051 (A002260 (n + 1)).toNat

end

end A257232.P7382735412811075969

namespace A257232

/-- `A004736(n+1)-A010051(A002260(n+1))` -/
def P7382735412811075969.Spec : Prop :=
  ∀ n, P7382735412811075969.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P8141401447642984569

`A002260(A038722(n+1))-A143538(n+1)`
-/

namespace A257232.P8141401447642984569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A038722 (n + 1)).toNat - A143538 (n + 1)

end

end A257232.P8141401447642984569

namespace A257232

/-- `A002260(A038722(n+1))-A143538(n+1)` -/
def P8141401447642984569.Spec : Prop :=
  ∀ n, P8141401447642984569.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P16262734175053070523

`A003057(n+2)-A014683(A002260(n+1))`
-/

namespace A257232.P16262734175053070523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) - A014683 (A002260 (n + 1)).toNat

end

end A257232.P16262734175053070523

namespace A257232

/-- `A003057(n+2)-A014683(A002260(n+1))` -/
def P16262734175053070523.Spec : Prop :=
  ∀ n, P16262734175053070523.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P796526247901041121

`A004736(n+1)-A010051(sqrt(A133819(n+1)))`
-/

namespace A257232.P796526247901041121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) - A010051 (SequenceMachineLib.roundAway (Real.sqrt (A133819 (n + 1) : ℝ))).toNat

end

end A257232.P796526247901041121

namespace A257232

/-- `A004736(n+1)-A010051(sqrt(A133819(n+1)))` -/
def P796526247901041121.Spec : Prop :=
  ∀ n, P796526247901041121.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P6385563104098229238

`A004736(n+1)-A010051(1-A057944(n)+n)`
-/

namespace A257232.P6385563104098229238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) - A010051 (1 - A057944 n + (n : ℤ)).toNat

end

end A257232.P6385563104098229238

namespace A257232

/-- `A004736(n+1)-A010051(1-A057944(n)+n)` -/
def P6385563104098229238.Spec : Prop :=
  ∀ n, P6385563104098229238.a n = A257232 (n + 1)

end A257232

/-! ## A257232.P3399303999916148855

`A002260(A038722(n+1))-A010051(A002260(n+1))`
-/

namespace A257232.P3399303999916148855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A038722 (n + 1)).toNat - A010051 (A002260 (n + 1)).toNat

end

end A257232.P3399303999916148855

namespace A257232

/-- `A002260(A038722(n+1))-A010051(A002260(n+1))` -/
def P3399303999916148855.Spec : Prop :=
  ∀ n, P3399303999916148855.a n = A257232 (n + 1)

end A257232

/-!
# A257233: Multiplicity sequence for the alternating row sums of triangle A257232.

The programs for A257233, there is no canonical definition to state claims against.
-/

/-! ## A257233.P17102526534089451192

`runs[A226982(n+1)]`
-/

namespace A257233.P17102526534089451192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226982 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A257233.P17102526534089451192

/-! ## A257233.P12433489176883089982

`runs[A256885(n+1)%2]`
-/

namespace A257233.P12433489176883089982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A256885 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A257233.P12433489176883089982

/-! ## A257233.P11206311151387581572

`runs[A333996(1+n)%2]`
-/

namespace A257233.P11206311151387581572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A333996 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A257233.P11206311151387581572

/-! ## A257233.P4111170153966971912

`runs[or(1, A072731(n+1))]`
-/

namespace A257233.P4111170153966971912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A072731 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A257233.P4111170153966971912

/-! ## A257233.P5803398012859973545

`Δ[comp[1+A030173(n+1)]]`
-/

namespace A257233.P5803398012859973545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A030173 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A257233.P5803398012859973545

/-! ## A257233.P14035049761883574880

`Δ[comp[A204896(n+1)+1]]`
-/

namespace A257233.P14035049761883574880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204896 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A257233.P14035049761883574880

/-! ## A257233.P4221902796994486259

`Δ[A014092(n+2)]-char[1]`
-/

namespace A257233.P4221902796994486259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014092 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A257233.P4221902796994486259

/-! ## A257233.P4467138449165592379

`runs[ceil(A097454(n+1)/2)]`
-/

namespace A257233.P4467138449165592379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A097454 (n + 1) : ℚ) / 2⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A257233.P4467138449165592379

/-! ## A257233.P3656178667759436316

`runs[A000720(n+1)-floor(n/2)]`
-/

namespace A257233.P3656178667759436316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A257233.P3656178667759436316

/-! ## A257233.P4527845642938859281

`runs[A036234(n+1)-floor(n/2)]`
-/

namespace A257233.P4527845642938859281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (n + 1) - ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A257233.P4527845642938859281

/-!
# A257234: Levels of Narayana tree written as rows of an irregular triangle.

The programs for A257234, there is no canonical definition to state claims against.
-/

/-! ## A257234.P8070962877523184312

`A349373(A194896(n+1))^A000129(n)`
-/

namespace A257234.P8070962877523184312
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349373 (A194896 (n + 1)).toNat : ℚ) ^ (A000129 n : ℤ)

end

end A257234.P8070962877523184312

/-! ## A257234.P15824504226909088545

`A349373(A194896(n+1))^A007088(n)`
-/

namespace A257234.P15824504226909088545
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349373 (A194896 (n + 1)).toNat : ℚ) ^ (A007088 n : ℤ)

end

end A257234.P15824504226909088545

/-! ## A257234.P6097799726195522728

`A349373(A194896(n+1))^A124388(n)`
-/

namespace A257234.P6097799726195522728
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349373 (A194896 (n + 1)).toNat : ℚ) ^ (A124388 n : ℤ)

end

end A257234.P6097799726195522728

/-! ## A257234.P3990641450539050861

`A349373(A194896(n+1))^A126996(n)`
-/

namespace A257234.P3990641450539050861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349373 (A194896 (n + 1)).toNat : ℚ) ^ (A126996 n : ℤ)

end

end A257234.P3990641450539050861

/-! ## A257234.P13034158901483006458

`A349373(A194896(n+1))^A052046(n+1)`
-/

namespace A257234.P13034158901483006458
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349373 (A194896 (n + 1)).toNat : ℚ) ^ (A052046 (n + 1) : ℤ)

end

end A257234.P13034158901483006458

/-!
# A257238: Triangle T(n, k) = n^3 - k^3, 0 <= k < = n.

The programs for A257238, the canonical program `A257238.P12851898187849016022` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257238 has offset 0).

The definition of A257238 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `row(n)^3-col(n)^3` (program `A257238.P12851898187849016022`, by `A257238.P12851898187849016022.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257238.P12851898187849016022

`row(n)^3-col(n)^3`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257238

/-- `row(n)^3-col(n)^3` -/
def P12851898187849016022.Spec : Prop :=
  ∀ n, P12851898187849016022.a n = A257238 n

theorem P12851898187849016022.correct : P12851898187849016022.Spec := by
  intro n
  simp only [A257238]

end A257238

/-! ## A257238.P17465956755360131281

`(row(n)-col(n))*A132111(n)`
-/

namespace A257238.P17465956755360131281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * A132111 n

end

end A257238.P17465956755360131281

namespace A257238

/-- `(row(n)-col(n))*A132111(n)` -/
def P17465956755360131281.Spec : Prop :=
  ∀ n, P17465956755360131281.a n = A257238 n

/-- Found by the tactic `unfold_references`. -/
theorem P17465956755360131281.correct : P17465956755360131281.Spec := by
  intro n
  simp only [A257238, Nat.add_sub_cancel, A257238.P17465956755360131281.a, A257238.P12851898187849016022.a, A132111, A132111.P14495534047387877315.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257238

/-! ## A257238.P15274372253405163810

`A025581(n)*A132111(n)`
-/

namespace A257238.P15274372253405163810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A132111 n

end

end A257238.P15274372253405163810

namespace A257238

/-- `A025581(n)*A132111(n)` -/
def P15274372253405163810.Spec : Prop :=
  ∀ n, P15274372253405163810.a n = A257238 n

/-- Found by the tactic `unfold_references`. -/
theorem P15274372253405163810.correct : P15274372253405163810.Spec := by
  intro n
  simp only [A257238, Nat.add_sub_cancel, A257238.P15274372253405163810.a, A257238.P12851898187849016022.a, A025581, A025581.P16112744757063613497.a, A132111, A132111.P14495534047387877315.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257238

/-! ## A257238.P2339831526355532099

`(A004736(n+1)-1)*A132111(n)`
-/

namespace A257238.P2339831526355532099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) - 1) * A132111 n

end

end A257238.P2339831526355532099

namespace A257238

/-- `(A004736(n+1)-1)*A132111(n)` -/
def P2339831526355532099.Spec : Prop :=
  ∀ n, P2339831526355532099.a n = A257238 n

end A257238

/-! ## A257238.P13841993048729129979

`(A079904(n)+A069011(n))*A025581(n)`
-/

namespace A257238.P13841993048729129979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A079904 n + A069011 n) * A025581 n

end

end A257238.P13841993048729129979

namespace A257238

/-- `(A079904(n)+A069011(n))*A025581(n)` -/
def P13841993048729129979.Spec : Prop :=
  ∀ n, P13841993048729129979.a n = A257238 n

/-- Found by the tactic `unfold_references`. -/
theorem P13841993048729129979.correct : P13841993048729129979.Spec := by
  intro n
  simp only [A257238, Nat.add_sub_cancel, A257238.P13841993048729129979.a, A257238.P12851898187849016022.a, A025581, A025581.P16112744757063613497.a, A069011, A069011.P12730965949212328677.a, A079904, A079904.P681072687927778273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257238

/-! ## A257238.P2283674579029529153

`(A051162(n)²-A079904(n))*A025581(n)`
-/

namespace A257238.P2283674579029529153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051162 n ^ 2 - A079904 n) * A025581 n

end

end A257238.P2283674579029529153

namespace A257238

/-- `(A051162(n)²-A079904(n))*A025581(n)` -/
def P2283674579029529153.Spec : Prop :=
  ∀ n, P2283674579029529153.a n = A257238 n

/-- Found by the tactic `unfold_references`. -/
theorem P2283674579029529153.correct : P2283674579029529153.Spec := by
  intro n
  simp only [A257238, Nat.add_sub_cancel, A257238.P2283674579029529153.a, A257238.P12851898187849016022.a, A025581, A025581.P16112744757063613497.a, A051162, A051162.P4484969187050632534.a, A079904, A079904.P681072687927778273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257238

/-! ## A257238.P14796973367448886781

`A000578(A003056(n))-A000578(A002262(n))`
-/

namespace A257238.P14796973367448886781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A003056 n).toNat - A000578 (A002262 n).toNat

end

end A257238.P14796973367448886781

namespace A257238

/-- `A000578(A003056(n))-A000578(A002262(n))` -/
def P14796973367448886781.Spec : Prop :=
  ∀ n, P14796973367448886781.a n = A257238 n

end A257238

/-! ## A257238.P12259698047362120783

`A000578(A003056(n))-A000578(A002260(n+1)-1)`
-/

namespace A257238.P12259698047362120783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A003056 n).toNat - A000578 (A002260 (n + 1) - 1).toNat

end

end A257238.P12259698047362120783

namespace A257238

/-- `A000578(A003056(n))-A000578(A002260(n+1)-1)` -/
def P12259698047362120783.Spec : Prop :=
  ∀ n, P12259698047362120783.a n = A257238 n

end A257238

/-! ## A257238.P7680295971849404870

`A025581(n)*A073254(A245300(n))`
-/

namespace A257238.P7680295971849404870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A073254 (A245300 n).toNat

end

end A257238.P7680295971849404870

namespace A257238

/-- `A025581(n)*A073254(A245300(n))` -/
def P7680295971849404870.Spec : Prop :=
  ∀ n, P7680295971849404870.a n = A257238 n

end A257238

/-! ## A257238.P11164353662250417588

`A002262(A061579(n))*A073254(A245300(n))`
-/

namespace A257238.P11164353662250417588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A061579 n).toNat * A073254 (A245300 n).toNat

end

end A257238.P11164353662250417588

namespace A257238

/-- `A002262(A061579(n))*A073254(A245300(n))` -/
def P11164353662250417588.Spec : Prop :=
  ∀ n, P11164353662250417588.a n = A257238 n

end A257238

/-! ## A257238.P3533746081249281921

`A059252(A163359(n))*A073254(A245300(n))`
-/

namespace A257238.P3533746081249281921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059252 (A163359 n).toNat * A073254 (A245300 n).toNat

end

end A257238.P3533746081249281921

namespace A257238

/-- `A059252(A163359(n))*A073254(A245300(n))` -/
def P3533746081249281921.Spec : Prop :=
  ∀ n, P3533746081249281921.a n = A257238 n

end A257238

/-!
# A257241: Irregular triangle read by rows: Stifel's version of the arithmetical triangle.

The programs for A257241, the canonical program `A257241.P17121399944086540020` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257241 has offset 1).

The definition of A257241 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5700 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257241.P17121399944086540020

`C(A000267(n), A055087(n)+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A257241

/-- `C(A000267(n), A055087(n)+1)` -/
def P17121399944086540020.Spec : Prop :=
  ∀ n, (P17121399944086540020.a n : ℤ) = A257241 (n + 1)

theorem P17121399944086540020.correct : P17121399944086540020.Spec := by
  intro n
  simp only [A257241, Nat.add_sub_cancel]

end A257241

/-! ## A257241.P4085833956083757986

`A213343(n+1)/A207538(n+1)`
-/

namespace A257241.P4085833956083757986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213343 (n + 1) : ℚ) / (A207538 (n + 1) : ℚ)

end

end A257241.P4085833956083757986

namespace A257241

/-- `A213343(n+1)/A207538(n+1)` -/
def P4085833956083757986.Spec : Prop :=
  ∀ n, P4085833956083757986.a n = (A257241 (n + 1) : ℚ)

end A257241

/-! ## A257241.P2608899745054576455

`A014463(n+1)-(A014462(A000037(n+1))+A014462(n+1))`
-/

namespace A257241.P2608899745054576455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014463 (n + 1) - (A014462 (A000037 (n + 1)).toNat + A014462 (n + 1))

end

end A257241.P2608899745054576455

namespace A257241

/-- `A014463(n+1)-(A014462(A000037(n+1))+A014462(n+1))` -/
def P2608899745054576455.Spec : Prop :=
  ∀ n, P2608899745054576455.a n = A257241 (n + 1)

end A257241

/-! ## A257241.P7714146064164694537

`A007318(lt[1, T(n-1,k)+T(n-2,k-1)])` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A257241.P7714146064164694537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2] fun n f2 =>
  SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUp2Left f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A257241.P7714146064164694537

namespace A257241

/-- `A007318(lt[1, T(n-1,k)+T(n-2,k-1)])` -/
def P7714146064164694537.Spec : Prop :=
  ∀ n, P7714146064164694537.a n = A257241 (n + 1)

end A257241

/-! ## A257241.P14202238132614807523

`A165257(A056536(n+1))`
-/

namespace A257241.P14202238132614807523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165257 (A056536 (n + 1)).toNat

end

end A257241.P14202238132614807523

namespace A257241

/-- `A165257(A056536(n+1))` -/
def P14202238132614807523.Spec : Prop :=
  ∀ n, P14202238132614807523.a n = A257241 (n + 1)

end A257241

/-! ## A257241.P1838897857331674190

`A074909(A274427(n+1))`
-/

namespace A257241.P1838897857331674190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A274427 (n + 1)).toNat

end

end A257241.P1838897857331674190

namespace A257241

/-- `A074909(A274427(n+1))` -/
def P1838897857331674190.Spec : Prop :=
  ∀ n, P1838897857331674190.a n = A257241 (n + 1)

end A257241

/-! ## A257241.P1439222911363532943

`A178244(A181666(n+1))`
-/

namespace A257241.P1439222911363532943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178244 (A181666 (n + 1)).toNat

end

end A257241.P1439222911363532943

namespace A257241

/-- `A178244(A181666(n+1))` -/
def P1439222911363532943.Spec : Prop :=
  ∀ n, P1439222911363532943.a n = A257241 (n + 1)

end A257241

/-!
# A257242: Random Fibonacci tree defined with the pair(1,1).

The programs for A257242, there is no canonical definition to state claims against.
-/

/-! ## A257242.P8973633913562297582

`A050370(∑[record[A335915(n+1)]])`
-/

namespace A257242.P8973633913562297582
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335915 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050370 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A257242.P8973633913562297582

/-!
# A257243: Tree R defined as the subtree of A257242 tree made of all shortest walks.

The programs for A257243, there is no canonical definition to state claims against.
-/

/-! ## A257243.P3958004405540362588

`A257242(A280873(n)+1)`
-/

namespace A257243.P3958004405540362588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257242 (A280873 n + 1).toNat

end

end A257243.P3958004405540362588

/-!
# A257244: First differences of A256393: a(n) = A256393(n+1) - A256393(n).

The programs for A257244, there is no canonical definition to state claims against.
-/

/-! ## A257244.P13411496522169945288

`A256393(n+2)-A256393(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257244.P13411496522169945288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256393 (n + 2) - A256393 (n + 1)

end

end A257244.P13411496522169945288

/-! ## A257244.P4585374830575371817

`gcd(A256393(n+2), A256393(n+1))`
-/

namespace A257244.P4585374830575371817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A256393 (n + 2)) (A256393 (n + 1))

end

end A257244.P4585374830575371817

/-! ## A257244.P10507312167577653596

`Δ[A256393(1+n)]`
-/

namespace A257244.P10507312167577653596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256393 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257244.P10507312167577653596

/-! ## A257244.P14122188994695633648

`Δ[record[A256393(A291769(n))]]`
-/

namespace A257244.P14122188994695633648
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256393 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257244.P14122188994695633648

/-! ## A257244.P12800743790712195940

`p?[Δ[A256393(A028310(n))]]`
-/

namespace A257244.P12800743790712195940
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256393 (A028310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A257244.P12800743790712195940

/-! ## A257244.P15424378245710399330

`Δ[record[A256393(A134478(n))]]`
-/

namespace A257244.P15424378245710399330
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256393 (A134478 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257244.P15424378245710399330

/-! ## A257244.P6774018250255782918

`Δ[A276269(a(n-1))]` with `a(0)=2`
-/

namespace A257244.P6774018250255782918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A276269 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257244.P6774018250255782918

/-!
# A257245: Odd bisection of A257244: a(n) = A257244(2n - 1).

The programs for A257245, there is no canonical definition to state claims against.
-/

/-! ## A257245.P16709023110222925177

`A257244(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257245.P16709023110222925177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257244 (2 * n + 1)

end

end A257245.P16709023110222925177

/-! ## A257245.P16377899801215980768

`A257244(2*(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257245.P16377899801215980768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257244 (2 * (n + 1) - 1)

end

end A257245.P16377899801215980768

/-! ## A257245.P7978990142060840833

`A006530(A256393(2*(n+1)-1))`
-/

namespace A257245.P7978990142060840833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A256393 (2 * (n + 1) - 1)).toNat

end

end A257245.P7978990142060840833

/-! ## A257245.P3982947530154309224

`A256393(2*(n+1))-A256393(2*n+1)`
-/

namespace A257245.P3982947530154309224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256393 (2 * (n + 1)) - A256393 (2 * n + 1)

end

end A257245.P3982947530154309224

/-! ## A257245.P16226840774130322044

`gcd(A256393(2*n+1), A256393(2*n+2))`
-/

namespace A257245.P16226840774130322044
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A256393 (2 * n + 1)) (A256393 (2 * n + 2))

end

end A257245.P16226840774130322044

/-!
# A257246: Even bisection of A257244: a(n) = A257244(2n).

The programs for A257246, there is no canonical definition to state claims against.
-/

/-! ## A257246.P8615207744363314277

`A257244(2*(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257246.P8615207744363314277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257244 (2 * (n + 1))

end

end A257246.P8615207744363314277

/-! ## A257246.P10605549987486445352

`A020639(A256393(2*(n+1)))`
-/

namespace A257246.P10605549987486445352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A256393 (2 * (n + 1))).toNat

end

end A257246.P10605549987486445352

/-! ## A257246.P7945021853156845117

`A256393(2*n+3)-A256393(2*(n+1))`
-/

namespace A257246.P7945021853156845117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256393 (2 * n + 3) - A256393 (2 * (n + 1))

end

end A257246.P7945021853156845117

/-!
# A257247: Numbers n such that A257245(n) = A257246(n), or equally, where A257244(2n) = A257244(2n-1).

The programs for A257247, there is no canonical definition to state claims against.
-/

/-! ## A257247.P4481289230912346313

`eq[A257245(n+1), A257246(n+1)]+1`
-/

namespace A257247.P4481289230912346313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257245 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257246 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A257247.P4481289230912346313

/-! ## A257247.P13747932176786105768

`eq[A257244(2*(n+1)), A257245(n+1)]+1`
-/

namespace A257247.P13747932176786105768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257244 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257245 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A257247.P13747932176786105768

/-! ## A257247.P3879286152524303602

`eq[A257244(2*n+1), A257244(2*(n+1))]+1`
-/

namespace A257247.P3879286152524303602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257244 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257244 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A257247.P3879286152524303602

/-! ## A257247.P1162637166137491281

`eq[A256393(2*n+3)-A256393(2*(n+1)), A257245(n+1)]+1`
-/

namespace A257247.P1162637166137491281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256393 (2 * n + 3) - A256393 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257245 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A257247.P1162637166137491281

/-! ## A257247.P2547749081643889403

`eq[A136548(A257244(n+2+n)+1), A257245(n+1)]+1`
-/

namespace A257247.P2547749081643889403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136548 (A257244 (n + 2 + n) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257245 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A257247.P2547749081643889403

/-! ## A257247.P7263306060395358620

`eq[A020639(A256393(2*(n+1))), A257245(n+1)]+1`
-/

namespace A257247.P7263306060395358620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A256393 (2 * (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257245 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A257247.P7263306060395358620

/-!
# A257248: a(1) = 0; and for n > 1, if A079559(n) = 1, then a(n) = 1 + a(A213714(n)-1), otherwise a(n) = a(A234017(n)).

The programs for A257248, there is no canonical definition to state claims against.
-/

/-! ## A257248.P14674899454837463983

`A256478(n+1)-1`
-/

namespace A257248.P14674899454837463983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256478 (n + 1) - 1

end

end A257248.P14674899454837463983

/-! ## A257248.P4445035422894429733

`A080791(A233275(n+1))`
-/

namespace A257248.P4445035422894429733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (A233275 (n + 1)).toNat

end

end A257248.P4445035422894429733

/-! ## A257248.P2095545939197092256

`A000120(A233277(n+1))-1`
-/

namespace A257248.P2095545939197092256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A233277 (n + 1)).toNat - 1

end

end A257248.P2095545939197092256

/-! ## A257248.P11464367717560730685

`A070939(n+1)-A257249(n+1)`
-/

namespace A257248.P11464367717560730685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - A257249 (n + 1)

end

end A257248.P11464367717560730685

/-! ## A257248.P6513731606510186695

`floor(log2(n+1))-A256479(n+1)`
-/

namespace A257248.P6513731606510186695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.log 2 (n + 1) : ℤ) - A256479 (n + 1)

end

end A257248.P6513731606510186695

/-! ## A257248.P308087326417320704

`A023416(A233275(n+1))`
-/

namespace A257248.P308087326417320704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A233275 (n + 1)).toNat

end

end A257248.P308087326417320704

/-! ## A257248.P12880360748965585175

`A267109(A276344(n+1))`
-/

namespace A257248.P12880360748965585175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267109 (A276344 (n + 1)).toNat

end

end A257248.P12880360748965585175

/-! ## A257248.P8760030334265643693

`A267108(A276346(n+1))-1`
-/

namespace A257248.P8760030334265643693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267108 (A276346 (n + 1)).toNat - 1

end

end A257248.P8760030334265643693

/-! ## A257248.P1596415401718911182

`A070941(n+1)-(A257249(n+1)+1)`
-/

namespace A257248.P1596415401718911182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070941 (n + 1) - (A257249 (n + 1) + 1)

end

end A257248.P1596415401718911182

/-! ## A257248.P6741171753468064541

`A256479(A233276(A233277(n+1)))`
-/

namespace A257248.P6741171753468064541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256479 (A233276 (A233277 (n + 1)).toNat).toNat

end

end A257248.P6741171753468064541

/-! ## A257248.P6992876914715421347

`A070939(n+1)-A000120(A233275(n+1))`
-/

namespace A257248.P6992876914715421347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - A000120 (A233275 (n + 1)).toNat

end

end A257248.P6992876914715421347

/-! ## A257248.P4520986774654754937

`A256991(A005187(A256478(A233277(A233278(n+1)))))`
-/

namespace A257248.P4520986774654754937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256991 (A005187 (A256478 (A233277 (A233278 (n + 1)).toNat).toNat).toNat).toNat

end

end A257248.P4520986774654754937

/-!
# A257249: a(0) = 1, and for n >= 1, if A079559(n) = 0, then a(n) = 1 + a(A234017(n)), otherwise a(n) = a(A213714(n)-1).

The programs for A257249, there is no canonical definition to state claims against.
-/

/-! ## A257249.P14381627172210617751

`1+A080791(A233277(n))`
-/

namespace A257249.P14381627172210617751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A080791 (A233277 n).toNat

end

end A257249.P14381627172210617751

/-! ## A257249.P4486652199538150204

`A256479(A028310(n))+1`
-/

namespace A257249.P4486652199538150204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256479 (A028310 n).toNat + 1

end

end A257249.P4486652199538150204

/-! ## A257249.P8958536733376064536

`A070941(n)-A256478(n)`
-/

namespace A257249.P8958536733376064536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070941 n - A256478 n

end

end A257249.P8958536733376064536

/-! ## A257249.P11809683316627312793

`A256479(A005187(n+1))+1`
-/

namespace A257249.P11809683316627312793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256479 (A005187 (n + 1)).toNat + 1

end

end A257249.P11809683316627312793

/-! ## A257249.P16564285998085812288

`A256479(∑[A001511(n+1)])+1`
-/

namespace A257249.P16564285998085812288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256479 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A257249.P16564285998085812288

/-! ## A257249.P10842406428330570177

`A070939(n)-A080791(A233275(n))`
-/

namespace A257249.P10842406428330570177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n - A080791 (A233275 n).toNat

end

end A257249.P10842406428330570177

/-! ## A257249.P5360467727675197802

`A070939(A000325(A000120(A233275(n))))`
-/

namespace A257249.P5360467727675197802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A000325 (A000120 (A233275 n).toNat).toNat).toNat

end

end A257249.P5360467727675197802

/-! ## A257249.P6327995027895061525

`A000120(A233275(A046699(A005187(n)+1)))`
-/

namespace A257249.P6327995027895061525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A233275 (A046699 (A005187 n + 1).toNat).toNat).toNat

end

end A257249.P6327995027895061525

/-! ## A257249.P1220133983603800596

`A070939(A005187(n+1))-A256478(n)`
-/

namespace A257249.P1220133983603800596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A005187 (n + 1)).toNat - A256478 n

end

end A257249.P1220133983603800596

/-! ## A257249.P12931573844329530168

`A070939(2*n)-A256478(n)`
-/

namespace A257249.P12931573844329530168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (2 * n) - A256478 n

end

end A257249.P12931573844329530168

/-! ## A257249.P13643923537958015222

`A070939(2*n)-A000120(A233277(n))`
-/

namespace A257249.P13643923537958015222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (2 * n) - A000120 (A233277 n).toNat

end

end A257249.P13643923537958015222

/-! ## A257249.P16141257301971817449

`A001222(lcm(2, A286580(n)))`
-/

namespace A257249.P16141257301971817449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.lcm 2 (A286580 n))

end

end A257249.P16141257301971817449

/-! ## A257249.P12568835878163672958

`A023416(2*A233277(n))`
-/

namespace A257249.P12568835878163672958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (2 * A233277 n).toNat

end

end A257249.P12568835878163672958

/-! ## A257249.P558948386581577647

`A000120(A233275(A005187(n+1)))`
-/

namespace A257249.P558948386581577647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A233275 (A005187 (n + 1)).toNat).toNat

end

end A257249.P558948386581577647

/-! ## A257249.P18080205145517873116

`A256479(A055938(∑[A001511(n+1)]))`
-/

namespace A257249.P18080205145517873116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256479 (A055938 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A257249.P18080205145517873116

/-! ## A257249.P2723124333284704141

`A086436(A286580(n))`
-/

namespace A257249.P2723124333284704141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086436 (A286580 n).toNat

end

end A257249.P2723124333284704141

/-!
# A257250: Numbers n for which A256999(n) = n; numbers that cannot be made any larger by rotating (by one or more steps) the non-msb bits of their binary representation (with A080541 or A080542).

The programs for A257250, there is no canonical definition to state claims against.
-/

/-! ## A257250.P8002185278858294025

`eq[n, A256999(n)]`
-/

namespace A257250.P8002185278858294025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256999 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257250.P8002185278858294025

/-! ## A257250.P15563056872544582179

`comp[A257739(1+n)]`
-/

namespace A257250.P15563056872544582179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257739 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A257250.P15563056872544582179

/-! ## A257250.P6750737774032499272

`lt[0, char[A331857(n)]]`
-/

namespace A257250.P6750737774032499272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331857 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257250.P6750737774032499272

/-! ## A257250.P13449151455318438203

`eq[n, or(n, A257697(n))]`
-/

namespace A257250.P13449151455318438203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A257697 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257250.P13449151455318438203

/-! ## A257250.P1773542999900964506

`lt[A256999(n), A000027(n+1)]`
-/

namespace A257250.P1773542999900964506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256999 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257250.P1773542999900964506

/-! ## A257250.P7212477146386218666

`A256999(lt[A256999(n), n+1])`
-/

namespace A257250.P7212477146386218666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256999 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256999 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A257250.P7212477146386218666

/-! ## A257250.P5815952700242401284

`lt[A256999(n)-1, A028310(n)]`
-/

namespace A257250.P5815952700242401284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256999 n - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257250.P5815952700242401284

/-! ## A257250.P6649671970139358885

`eq[n, A257697(n)+A053644(n)]`
-/

namespace A257250.P6649671970139358885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257697 n + A053644 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257250.P6649671970139358885

/-! ## A257250.P1919568296265162127

`record[A256999(n)%A080541(n+1)]`
-/

namespace A257250.P1919568296265162127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A256999 n) (A080541 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257250.P1919568296265162127

/-! ## A257250.P5518989813921660649

`record[gcd(n, A257697(n-A257697(n)))]`
-/

namespace A257250.P5518989813921660649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A257697 ((n : ℤ) - A257697 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257250.P5518989813921660649

/-! ## A257250.P4595877849686437927

`record[n-A257697(xor(n, A257697(n)))]`
-/

namespace A257250.P4595877849686437927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A257697 (Int.xor (n : ℤ) (A257697 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257250.P4595877849686437927

/-! ## A257250.P8506005960172242801

`eq[A072376(n-A257697(n)), A072376(n)]`
-/

namespace A257250.P8506005960172242801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072376 ((n : ℤ) - A257697 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072376 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257250.P8506005960172242801

/-! ## A257250.P16095543259294955039

`eq[n, A257697(n)+A072376(2*n)]`
-/

namespace A257250.P16095543259294955039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257697 n + A072376 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257250.P16095543259294955039

/-!
# A257251: Square array A(row,col) = A083221(row,col+1) - A083221(row,col): the first differences of each row of array constructed from the sieve of Eratosthenes.

The programs for A257251, there is no canonical definition to state claims against.
-/

/-! ## A257251.P844894869352477646

`2*A257253(1+n)`
-/

namespace A257251.P844894869352477646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257253 (1 + n)

end

end A257251.P844894869352477646

/-! ## A257251.P8239442279561229234

`A257252(∑[char[∑[n]]]²-n)`
-/

namespace A257251.P8239442279561229234
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257252 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A257251.P8239442279561229234

/-! ## A257251.P15349699179713726017

`2*A257254(A038722(1+n))`
-/

namespace A257251.P15349699179713726017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257254 (A038722 (1 + n)).toNat

end

end A257251.P15349699179713726017

/-! ## A257251.P12833025166267856002

`2*A257254(A061579(n)+1)`
-/

namespace A257251.P12833025166267856002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257254 (A061579 n + 1).toNat

end

end A257251.P12833025166267856002

/-! ## A257251.P8734547375634012482

`A257253(n+1)+A257253(n+1)`
-/

namespace A257251.P8734547375634012482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257253 (n + 1) + A257253 (n + 1)

end

end A257251.P8734547375634012482

/-! ## A257251.P6121564544930421227

`A083221(A003056(n)+3+n)-A083221(n+2)`
-/

namespace A257251.P6121564544930421227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083221 (A003056 n + 3 + (n : ℤ)).toNat - A083221 (n + 2)

end

end A257251.P6121564544930421227

/-! ## A257251.P11763615662073465477

`A004277(A257253(n+1))`
-/

namespace A257251.P11763615662073465477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A257253 (n + 1)).toNat

end

end A257251.P11763615662073465477

/-! ## A257251.P4348923452059390576

`A004273(A257253(n+1)+1)-1`
-/

namespace A257251.P4348923452059390576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A257253 (n + 1) + 1).toNat - 1

end

end A257251.P4348923452059390576

/-! ## A257251.P16503999143151671789

`A174857(A083221(n+2))`
-/

namespace A257251.P16503999143151671789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174857 (A083221 (n + 2)).toNat

end

end A257251.P16503999143151671789

/-!
# A257252: Transpose of square array A257251.

The programs for A257252, there is no canonical definition to state claims against.
-/

/-! ## A257252.P12916940385604824724

`2*A257254(1+n)`
-/

namespace A257252.P12916940385604824724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257254 (1 + n)

end

end A257252.P12916940385604824724

/-! ## A257252.P15028382103454431417

`A257251(∑[char[∑[n]]]²-n)`
-/

namespace A257252.P15028382103454431417
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257251 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A257252.P15028382103454431417

/-! ## A257252.P9102248441283579736

`2*A257253(∑[char[∑[n]]]²-n)`
-/

namespace A257252.P9102248441283579736
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257253 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A257252.P9102248441283579736

/-! ## A257252.P1438600426633310347

`A257254(n+1)+A257254(n+1)`
-/

namespace A257252.P1438600426633310347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257254 (n + 1) + A257254 (n + 1)

end

end A257252.P1438600426633310347

/-! ## A257252.P16611381254254819574

`A004277(A257254(n+1))`
-/

namespace A257252.P16611381254254819574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A257254 (n + 1)).toNat

end

end A257252.P16611381254254819574

/-! ## A257252.P3338320848342599240

`A174857(A083140(n+2))`
-/

namespace A257252.P3338320848342599240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174857 (A083140 (n + 2)).toNat

end

end A257252.P3338320848342599240

/-!
# A257253: Square array A(row,col) = (1/2) * (A083221(row,col+1) - A083221(row,col)): half of the first differences of each row of array constructed from the sieve of Eratosthenes.

The programs for A257253, there is no canonical definition to state claims against.
-/

/-! ## A257253.P2110619764783822610

`A257251(1+n)/2`
-/

namespace A257253.P2110619764783822610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257251 (1 + n) : ℚ) / 2

end

end A257253.P2110619764783822610

/-! ## A257253.P16464266633452303068

`A257254(A038722(n+1))`
-/

namespace A257253.P16464266633452303068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257254 (A038722 (n + 1)).toNat

end

end A257253.P16464266633452303068

/-! ## A257253.P8765372419646042625

`A257252(A061579(n)+1)/2`
-/

namespace A257253.P8765372419646042625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257252 (A061579 n + 1).toNat : ℚ) / 2

end

end A257253.P8765372419646042625

/-! ## A257253.P12081059294579923785

`A174857(A083221(n+2))/2`
-/

namespace A257253.P12081059294579923785
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174857 (A083221 (n + 2)).toNat : ℚ) / 2

end

end A257253.P12081059294579923785

/-! ## A257253.P15126897456993751950

`A001281(A257251(n+1))`
-/

namespace A257253.P15126897456993751950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A257251 (n + 1)).toNat

end

end A257253.P15126897456993751950

/-! ## A257253.P8391287358479470948

`A028242(A257251(n+1)+1)`
-/

namespace A257253.P8391287358479470948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A257251 (n + 1) + 1).toNat

end

end A257253.P8391287358479470948

/-! ## A257253.P14808552888692966584

`A003602(A257251(n+1)-1)`
-/

namespace A257253.P14808552888692966584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A257251 (n + 1) - 1).toNat

end

end A257253.P14808552888692966584

/-!
# A257254: Transpose of square array A257253.

The programs for A257254, there is no canonical definition to state claims against.
-/

/-! ## A257254.P5507586704863881771

`A257252(1+n)/2`
-/

namespace A257254.P5507586704863881771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257252 (1 + n) : ℚ) / 2

end

end A257254.P5507586704863881771

/-! ## A257254.P10021985599602491673

`A257253(∑[char[∑[n]]]²-n)`
-/

namespace A257254.P10021985599602491673
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257253 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A257254.P10021985599602491673

/-! ## A257254.P8427231899215811205

`A257251(∑[char[∑[n]]]²-n)/2`
-/

namespace A257254.P8427231899215811205
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257251 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n) : ℚ) / 2

end

end A257254.P8427231899215811205

/-! ## A257254.P1828022345564862329

`A174857(A083140(n+2))/2`
-/

namespace A257254.P1828022345564862329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174857 (A083140 (n + 2)).toNat : ℚ) / 2

end

end A257254.P1828022345564862329

/-! ## A257254.P643580769381410168

`A001281(A257252(n+1))`
-/

namespace A257254.P643580769381410168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A257252 (n + 1)).toNat

end

end A257254.P643580769381410168

/-! ## A257254.P1049134153704010428

`A004526(A257252(n+1)+1)`
-/

namespace A257254.P1049134153704010428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A257252 (n + 1) + 1).toNat

end

end A257254.P1049134153704010428

/-! ## A257254.P16013712912240051220

`A008619(A257252(n+1)-1)`
-/

namespace A257254.P16013712912240051220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A257252 (n + 1) - 1).toNat

end

end A257254.P16013712912240051220

/-! ## A257254.P13814542101890687254

`A145051(A257252(n+1)-1)`
-/

namespace A257254.P13814542101890687254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145051 (A257252 (n + 1) - 1).toNat

end

end A257254.P13814542101890687254

/-! ## A257254.P16190064728445299519

`A241838(A257252(n+1)-1)`
-/

namespace A257254.P16190064728445299519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241838 (A257252 (n + 1) - 1).toNat

end

end A257254.P16190064728445299519

/-!
# A257255: Square array A(row,col) = A255545(row,col+1) - A255545(row,col): the first differences of each row of Lucky-Unlucky array.

The programs for A257255, there is no canonical definition to state claims against.
-/

/-! ## A257255.P5540971091203429478

`A255543(n+1)-A255545(n+1)`
-/

namespace A257255.P5540971091203429478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255543 (n + 1) - A255545 (n + 1)

end

end A257255.P5540971091203429478

/-! ## A257255.P11208774314953380772

`A255545(comp[∑[n]])-A255545(n+1)`
-/

namespace A257255.P11208774314953380772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255545 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - A255545 (n + 1)

end

end A257255.P11208774314953380772

/-! ## A257255.P17716816215576920533

`A255544(A038722(n+1))-A255545(n+1)`
-/

namespace A257255.P17716816215576920533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255544 (A038722 (n + 1)).toNat - A255545 (n + 1)

end

end A257255.P17716816215576920533

/-! ## A257255.P7666835125214099835

`A255543(n+1)-A255547(A038722(n+1))`
-/

namespace A257255.P7666835125214099835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255543 (n + 1) - A255547 (A038722 (n + 1)).toNat

end

end A257255.P7666835125214099835

/-! ## A257255.P1458204756335927445

`A255543(n+1)-A255547(A061579(n)+1)`
-/

namespace A257255.P1458204756335927445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255543 (n + 1) - A255547 (A061579 n + 1).toNat

end

end A257255.P1458204756335927445

/-! ## A257255.P6888896474207348541

`A255544(A038722(n+1))-A255547(A061579(n)+1)`
-/

namespace A257255.P6888896474207348541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255544 (A038722 (n + 1)).toNat - A255547 (A061579 n + 1).toNat

end

end A257255.P6888896474207348541

/-! ## A257255.P16863672725350124531

`A255543(n+1)-(A278505(n+1)+A255551(n+2)-A278511(n+1))`
-/

namespace A257255.P16863672725350124531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255543 (n + 1) - (A278505 (n + 1) + (A255551 (n + 2) - A278511 (n + 1)))

end

end A257255.P16863672725350124531

/-!
# A257256: Difference between {the first unlucky number removed at the n-th stage of Lucky sieve} and {the n-th Lucky number}: a(n) = A219178(n) - A000959(n).

The programs for A257256, there is no canonical definition to state claims against.
-/

/-! ## A257256.P17066328415418682878

`A219178(n+1)-A000959(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257256.P17066328415418682878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) - A000959 (n + 1)

end

end A257256.P17066328415418682878

/-! ## A257256.P269493946788465085

`A254100(n+1)-(A256487(n+1)+A000959(n+1))`
-/

namespace A257256.P269493946788465085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254100 (n + 1) - (A256487 (n + 1) + A000959 (n + 1))

end

end A257256.P269493946788465085

/-! ## A257256.P5455034104937413481

`A219178(n+1)-(eq[1, A260429(n+1)]+1)`
-/

namespace A257256.P5455034104937413481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℤ)

end

end A257256.P5455034104937413481

/-! ## A257256.P10238374379672724902

`A219178(n+1)-(lt[A260437(n+1), 1]+1)`
-/

namespace A257256.P10238374379672724902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260437 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) - (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1 : ℤ)

end

end A257256.P10238374379672724902

/-! ## A257256.P9765526921032038166

`A219178(n+1)-lt[A264940(abs(1-n)+1), 1]`
-/

namespace A257256.P9765526921032038166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264940 (|1 - (n : ℤ)| + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) - (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ)

end

end A257256.P9765526921032038166

/-! ## A257256.P13986319766586398414

`A219178(n+1)-(eq[1, A264940(n+1)+1]+1)`
-/

namespace A257256.P13986319766586398414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264940 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℤ)

end

end A257256.P13986319766586398414

/-! ## A257256.P14677080958078700230

`A219178(n+1)-A000720(A032605(n+1))`
-/

namespace A257256.P14677080958078700230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) - A000720 (A032605 (n + 1)).toNat

end

end A257256.P14677080958078700230

/-! ## A257256.P16414833899300804492

`A219178(n+1)-A004273(A049781(n+1))`
-/

namespace A257256.P16414833899300804492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) - A004273 (A049781 (n + 1)).toNat

end

end A257256.P16414833899300804492

/-! ## A257256.P14799599423814937890

`A219178(n+1)-(A032600(n+1)+A000040(n+1))`
-/

namespace A257256.P14799599423814937890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) - (A032600 (n + 1) + A000040 (n + 1))

end

end A257256.P14799599423814937890

/-! ## A257256.P746201833215045161

`A219178(n+1)+A256486(n+1)-A003309(n+1)`
-/

namespace A257256.P746201833215045161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219178 (n + 1) + (A256486 (n + 1) - A003309 (n + 1))

end

end A257256.P746201833215045161

/-! ## A257256.P11248651692194537568

`A257255(∑[n+1])`
-/

namespace A257256.P11248651692194537568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257255 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A257256.P11248651692194537568

/-! ## A257256.P1237750281893191447

`record[A257255(A056534(n+1))]`
-/

namespace A257256.P1237750281893191447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257255 (A056534 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257256.P1237750281893191447

/-!
# A257257: Square array A(row,col) = A255127(row,col+1) - A255127(row,col): the first differences of each row of Ludic array.

The programs for A257257, there is no canonical definition to state claims against.
-/

/-! ## A257257.P5046095892204380843

`2*A257258(1+n)`
-/

namespace A257257.P5046095892204380843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257258 (1 + n)

end

end A257257.P5046095892204380843

/-! ## A257257.P4564722184755454927

`A004277(A257258(n+1))`
-/

namespace A257257.P4564722184755454927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A257258 (n + 1)).toNat

end

end A257257.P4564722184755454927

/-! ## A257257.P9005665128631645075

`A004275(A257258(1+n)+1)`
-/

namespace A257257.P9005665128631645075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A257258 (1 + n) + 1).toNat

end

end A257257.P9005665128631645075

/-! ## A257257.P5999064278618675259

`A257258(A000027(n+1))+A257258(n+1)`
-/

namespace A257257.P5999064278618675259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257258 (A000027 (n + 1)).toNat + A257258 (n + 1)

end

end A257257.P5999064278618675259

/-! ## A257257.P7019449788374269471

`A257258(n+1)+A257258(n+1)%A054785(n+1)`
-/

namespace A257257.P7019449788374269471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257258 (n + 1) + Int.tmod (A257258 (n + 1)) (A054785 (n + 1))

end

end A257257.P7019449788374269471

/-!
# A257258: Square array A(row,col) = (1/2) * (A255127(row,col+1) - A255127(row,col)): half of the first differences of each row of Ludic array.

The programs for A257258, there is no canonical definition to state claims against.
-/

/-! ## A257258.P9914192155346282166

`A257257(1+n)/2`
-/

namespace A257258.P9914192155346282166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257257 (1 + n) : ℚ) / 2

end

end A257258.P9914192155346282166

/-! ## A257258.P10686192883387340036

`A014682(A257257(1+n))`
-/

namespace A257258.P10686192883387340036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A257257 (1 + n)).toNat

end

end A257258.P10686192883387340036

/-! ## A257258.P13627499262164601363

`A260739(A257257(n+1))`
-/

namespace A257258.P13627499262164601363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260739 (A257257 (n + 1)).toNat

end

end A257258.P13627499262164601363

/-! ## A257258.P9019760559544146584

`A001281(A257257(1+n))`
-/

namespace A257258.P9019760559544146584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A257257 (1 + n)).toNat

end

end A257258.P9019760559544146584

/-! ## A257258.P10378652795285851468

`A004526(A257257(n+1)+1)`
-/

namespace A257258.P10378652795285851468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A257257 (n + 1) + 1).toNat

end

end A257258.P10378652795285851468

/-! ## A257258.P1245429904905304238

`A071281(A257257(n+1)+1)`
-/

namespace A257258.P1245429904905304238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071281 (A257257 (n + 1) + 1).toNat

end

end A257258.P1245429904905304238

/-! ## A257258.P2920629578688877837

`A123108(A257257(n+1)+1)`
-/

namespace A257258.P2920629578688877837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A257257 (n + 1) + 1).toNat

end

end A257258.P2920629578688877837

/-! ## A257258.P14968748928533319512

`A003602(A257257(n+1)-1)`
-/

namespace A257258.P14968748928533319512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A257257 (n + 1) - 1).toNat

end

end A257258.P14968748928533319512

/-! ## A257258.P12881001104672854333

`A065423(A257257(n+1)+2)`
-/

namespace A257258.P12881001104672854333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065423 (A257257 (n + 1) + 2).toNat

end

end A257258.P12881001104672854333

/-! ## A257258.P16765608815508219454

`A025480(A257257(-xor(n, -1)))`
-/

namespace A257258.P16765608815508219454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A257257 (-Int.xor (n : ℤ) (-1)).toNat).toNat

end

end A257258.P16765608815508219454

/-! ## A257258.P17722483212946957887

`gcd(A051925(3*A257257(n+1)), A257257(n+1))`
-/

namespace A257258.P17722483212946957887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051925 (3 * A257257 (n + 1)).toNat) (A257257 (n + 1))

end

end A257258.P17722483212946957887

/-!
# A257259: a(n) = A218542(n) - A218543(n).

The programs for A257259, there is no canonical definition to state claims against.
-/

/-! ## A257259.P15937982205762120175

`A218542(n)-A218543(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257259.P15937982205762120175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218542 n - A218543 n

end

end A257259.P15937982205762120175

/-! ## A257259.P10523832887782378755

`Δ[A257805(abs(1-n))]`
-/

namespace A257259.P10523832887782378755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257805 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257259.P10523832887782378755

/-! ## A257259.P8930027182605325222

`2*A218542(n)-A213709(n)`
-/

namespace A257259.P8930027182605325222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A218542 n - A213709 n

end

end A257259.P8930027182605325222

/-! ## A257259.P10458446621855979613

`A213709(n)-2*A218543(n)`
-/

namespace A257259.P10458446621855979613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213709 n - 2 * A218543 n

end

end A257259.P10458446621855979613

/-! ## A257259.P6611697425633029103

`A257805(n)-A257805(abs(1-n))`
-/

namespace A257259.P6611697425633029103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257805 n - A257805 |1 - (n : ℤ)|.toNat

end

end A257259.P6611697425633029103

/-!
# A257260: One-based position of the rightmost zero in the factorial base representation of n (A007623), 0 if no nonleading zeros present.

The programs for A257260, there is no canonical definition to state claims against.
-/

/-! ## A257260.P15934039521468217328

`A055396(gcd(A024450(n+4), A348716(n+1)))`
-/

namespace A257260.P15934039521468217328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (Int.gcd (A024450 (n + 4)) (A348716 (n + 1)))

end

end A257260.P15934039521468217328

/-! ## A257260.P10484598060108169432

`A087116(A107286(5*n+3)²²)`
-/

namespace A257260.P10484598060108169432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 ((A107286 (5 * n + 3) ^ 2) ^ 2).toNat

end

end A257260.P10484598060108169432

/-! ## A257260.P3982473374793616210

`A225767(A225765(3*n+2))%A085099(5*n+2)`
-/

namespace A257260.P3982473374793616210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A225767 (A225765 (3 * n + 2)).toNat) (A085099 (5 * n + 2))

end

end A257260.P3982473374793616210

/-! ## A257260.P14126112121169908984

`A046978(lcm(6, ∑[a(n-1)+6]+2))+1` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A257260.P14126112121169908984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n f1 =>
  f1 (n - 1) + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046978 (Nat.lcm 6 (∑ j ∈ Finset.range (n + 1), f1 j + 2)) + 1

end

end A257260.P14126112121169908984

/-! ## A257260.P16292241662743744931

`A287940(n+1)%A089145(n)`
-/

namespace A257260.P16292241662743744931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287940 (n + 1)) (A089145 n)

end

end A257260.P16292241662743744931

/-!
# A257261: One-based position of the rightmost one in the factorial base representation (A007623) of n, 0 if no one is present.

The programs for A257261, the canonical program `A257261.P14558960730602558058` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257261 has offset 0).

The definition of A257261 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257261.P14558960730602558058

`val(A008458(A275736(n)), 2)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A257261

/-- `val(A008458(A275736(n)), 2)` -/
def P14558960730602558058.Spec : Prop :=
  ∀ n, (P14558960730602558058.a n : ℤ) = A257261 n

theorem P14558960730602558058.correct : P14558960730602558058.Spec := by
  intro n
  simp only [A257261]

end A257261

/-! ## A257261.P12103845669429796421

`∑{d}[A275736(n), A209229(#)]`
-/

namespace A257261.P12103845669429796421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275736 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A209229 d

end

end A257261.P12103845669429796421

namespace A257261

/-- `∑{d}[A275736(n), A209229(#)]` -/
def P12103845669429796421.Spec : Prop :=
  ∀ n, P12103845669429796421.a n = A257261 n

end A257261

/-! ## A257261.P7311084808378395128

`A055396(A275732(n))`
-/

namespace A257261.P7311084808378395128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A275732 n).toNat

end

end A257261.P7311084808378395128

namespace A257261

/-- `A055396(A275732(n))` -/
def P7311084808378395128.Spec : Prop :=
  ∀ n, P7311084808378395128.a n = A257261 n

end A257261

/-! ## A257261.P10142493323962686405

`A286471(2*A275732(n))`
-/

namespace A257261.P10142493323962686405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286471 (2 * A275732 n).toNat

end

end A257261.P10142493323962686405

namespace A257261

/-- `A286471(2*A275732(n))` -/
def P10142493323962686405.Spec : Prop :=
  ∀ n, P10142493323962686405.a n = A257261 n

end A257261

/-! ## A257261.P14575651989075859088

`A277707(4*A275732(n))`
-/

namespace A257261.P14575651989075859088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277707 (4 * A275732 n).toNat

end

end A257261.P14575651989075859088

namespace A257261

/-- `A277707(4*A275732(n))` -/
def P14575651989075859088.Spec : Prop :=
  ∀ n, P14575651989075859088.a n = A257261 n

end A257261

/-! ## A257261.P753809504531086913

`A001221(A020639(A275732(n))!)`
-/

namespace A257261.P753809504531086913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.factorial (A020639 (A275732 n).toNat).toNat)

end

end A257261.P753809504531086913

namespace A257261

/-- `A001221(A020639(A275732(n))!)` -/
def P753809504531086913.Spec : Prop :=
  ∀ n, P753809504531086913.a n = A257261 n

end A257261

/-!
# A257262: Numbers such that the least missing nonzero digit (A257079) in their factorial base representation is 2.

The programs for A257262, the canonical program `A257262.P13702919120747868636` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257262 has offset 1).

The definition of A257262 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9361 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257262.P13702919120747868636

`eq[2, gcd(6, A275735(n))]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A257262

/-- `eq[2, gcd(6, A275735(n))]` -/
def P13702919120747868636.Spec : Prop :=
  ∀ n, (P13702919120747868636.a n : ℤ) = A257262 (n + 1)

theorem P13702919120747868636.correct : P13702919120747868636.Spec := by
  intro n
  simp only [A257262, Nat.add_sub_cancel]

end A257262

/-! ## A257262.P13145318970393070016

`eq[2, A257079(n)]`
-/

namespace A257262.P13145318970393070016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257079 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257262.P13145318970393070016

namespace A257262

/-- `eq[2, A257079(n)]` -/
def P13145318970393070016.Spec : Prop :=
  ∀ n, (P13145318970393070016.a n : ℤ) = A257262 (n + 1)

end A257262

/-! ## A257262.P7003885479389096682

`eq[1, floor(A257080(n)/(n+1))]`
-/

namespace A257262.P7003885479389096682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A257080 n : ℚ) / (n + 1 : ℚ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257262.P7003885479389096682

namespace A257262

/-- `eq[1, floor(A257080(n)/(n+1))]` -/
def P7003885479389096682.Spec : Prop :=
  ∀ n, (P7003885479389096682.a n : ℤ) = A257262 (n + 1)

end A257262

/-! ## A257262.P4326844548031570703

`eq[2*(n+1), A257080(n+1)]+1`
-/

namespace A257262.P4326844548031570703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A257262.P4326844548031570703

namespace A257262

/-- `eq[2*(n+1), A257080(n+1)]+1` -/
def P4326844548031570703.Spec : Prop :=
  ∀ n, (P4326844548031570703.a n : ℤ) = A257262 (n + 1)

end A257262

/-! ## A257262.P8044444868848550848

`lt[A257680(A257684(n)), A257680(n)]`
-/

namespace A257262.P8044444868848550848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257680 (A257684 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257680 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A257262.P8044444868848550848

namespace A257262

/-- `lt[A257680(A257684(n)), A257680(n)]` -/
def P8044444868848550848.Spec : Prop :=
  ∀ n, (P8044444868848550848.a n : ℤ) = A257262 (n + 1)

end A257262

/-! ## A257262.P4441489033873494201

`eq[A004277(n), A257080(n)]`
-/

namespace A257262.P4441489033873494201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257262.P4441489033873494201

namespace A257262

/-- `eq[A004277(n), A257080(n)]` -/
def P4441489033873494201.Spec : Prop :=
  ∀ n, (P4441489033873494201.a n : ℤ) = A257262 (n + 1)

end A257262

/-! ## A257262.P1990280213825331821

`eq[A257080(n)+n, A008486(n)]`
-/

namespace A257262.P1990280213825331821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 n + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257262.P1990280213825331821

namespace A257262

/-- `eq[A257080(n)+n, A008486(n)]` -/
def P1990280213825331821.Spec : Prop :=
  ∀ n, (P1990280213825331821.a n : ℤ) = A257262 (n + 1)

end A257262

/-! ## A257262.P16708393270443850988

`eq[n, A257080(A065033(n))]/2`
-/

namespace A257262.P16708393270443850988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 (A065033 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A257262.P16708393270443850988

namespace A257262

/-- `eq[n, A257080(A065033(n))]/2` -/
def P16708393270443850988.Spec : Prop :=
  ∀ n, P16708393270443850988.a n = (A257262 (n + 1) : ℚ)

end A257262

/-! ## A257262.P12872492803942841241

`eq[2, A257993(A275735(n))]`
-/

namespace A257262.P12872492803942841241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A275735 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257262.P12872492803942841241

namespace A257262

/-- `eq[2, A257993(A275735(n))]` -/
def P12872492803942841241.Spec : Prop :=
  ∀ n, (P12872492803942841241.a n : ℤ) = A257262 (n + 1)

end A257262

/-! ## A257262.P15792415100582095808

`eq[A004396(A008486(n)), A257080(n)]`
-/

namespace A257262.P15792415100582095808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A008486 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257262.P15792415100582095808

namespace A257262

/-- `eq[A004396(A008486(n)), A257080(n)]` -/
def P15792415100582095808.Spec : Prop :=
  ∀ n, (P15792415100582095808.a n : ℤ) = A257262 (n + 1)

end A257262

/-! ## A257262.P12250601713629486061

`eq[2*A008458(n), A008458(A257080(n))]`
-/

namespace A257262.P12250601713629486061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008458 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A257080 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257262.P12250601713629486061

namespace A257262

/-- `eq[2*A008458(n), A008458(A257080(n))]` -/
def P12250601713629486061.Spec : Prop :=
  ∀ n, (P12250601713629486061.a n : ℤ) = A257262 (n + 1)

end A257262

/-!
# A257263: Numbers such that the least missing nonzero digit (A257079) in their factorial base representation is 3.

The programs for A257263, the canonical program `A257263.P12764111855714298420` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257263 has offset 1).

The definition of A257263 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257263.P12764111855714298420

`eq[3, A257079(n)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A257263

/-- `eq[3, A257079(n)]` -/
def P12764111855714298420.Spec : Prop :=
  ∀ n, (P12764111855714298420.a n : ℤ) = A257263 (n + 1)

theorem P12764111855714298420.correct : P12764111855714298420.Spec := by
  intro n
  simp only [A257263, Nat.add_sub_cancel]

end A257263

/-! ## A257263.P15045641387614900891

`eq[2, floor(A257080(n)/(n+1))]`
-/

namespace A257263.P15045641387614900891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A257080 n : ℚ) / (n + 1 : ℚ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257263.P15045641387614900891

namespace A257263

/-- `eq[2, floor(A257080(n)/(n+1))]` -/
def P15045641387614900891.Spec : Prop :=
  ∀ n, (P15045641387614900891.a n : ℤ) = A257263 (n + 1)

end A257263

/-! ## A257263.P7548876980394693670

`eq[3*(n+1), A257080(n+1)]+1`
-/

namespace A257263.P7548876980394693670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A257263.P7548876980394693670

namespace A257263

/-- `eq[3*(n+1), A257080(n+1)]+1` -/
def P7548876980394693670.Spec : Prop :=
  ∀ n, (P7548876980394693670.a n : ℤ) = A257263 (n + 1)

end A257263

/-! ## A257263.P3063585589754600123

`eq[A008486(n), A257080(n)]`
-/

namespace A257263.P3063585589754600123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257263.P3063585589754600123

namespace A257263

/-- `eq[A008486(n), A257080(n)]` -/
def P3063585589754600123.Spec : Prop :=
  ∀ n, (P3063585589754600123.a n : ℤ) = A257263 (n + 1)

end A257263

/-! ## A257263.P2170466730502685324

`eq[A004277(n)+n, A257080(n)]`
-/

namespace A257263.P2170466730502685324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257263.P2170466730502685324

namespace A257263

/-- `eq[A004277(n)+n, A257080(n)]` -/
def P2170466730502685324.Spec : Prop :=
  ∀ n, (P2170466730502685324.a n : ℤ) = A257263 (n + 1)

end A257263

/-! ## A257263.P5347067559271780121

`eq[2*A257080(n), A008458(n)]`
-/

namespace A257263.P5347067559271780121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257080 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257263.P5347067559271780121

namespace A257263

/-- `eq[2*A257080(n), A008458(n)]` -/
def P5347067559271780121.Spec : Prop :=
  ∀ n, (P5347067559271780121.a n : ℤ) = A257263 (n + 1)

end A257263

/-! ## A257263.P5881388543539751372

`eq[1, A257993(A275735(n))-2]`
-/

namespace A257263.P5881388543539751372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A275735 n).toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257263.P5881388543539751372

namespace A257263

/-- `eq[1, A257993(A275735(n))-2]` -/
def P5881388543539751372.Spec : Prop :=
  ∀ n, (P5881388543539751372.a n : ℤ) = A257263 (n + 1)

end A257263

/-! ## A257263.P8087952295395188483

`eq[5, A111076(A275735(n))]`
-/

namespace A257263.P8087952295395188483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111076 (A275735 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A257263.P8087952295395188483

namespace A257263

/-- `eq[5, A111076(A275735(n))]` -/
def P8087952295395188483.Spec : Prop :=
  ∀ n, (P8087952295395188483.a n : ℤ) = A257263 (n + 1)

end A257263

/-! ## A257263.P10975791568259361136

`eq[A026741(A008458(n)), A257080(n)]`
-/

namespace A257263.P10975791568259361136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A008458 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257080 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A257263.P10975791568259361136

namespace A257263

/-- `eq[A026741(A008458(n)), A257080(n)]` -/
def P10975791568259361136.Spec : Prop :=
  ∀ n, (P10975791568259361136.a n : ℤ) = A257263 (n + 1)

end A257263

/-!
# A257265: Distance to n from a leaf nearest to n in the binary beanstalk.

The programs for A257265, there is no canonical definition to state claims against.
-/

/-! ## A257265.P13478113298091629833

`A079559(n)+char[A257509(n+1)]`
-/

namespace A257265.P13478113298091629833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257509 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A257265.P13478113298091629833

/-! ## A257265.P16732277554095245081

`char[A257509(n+1)]+char[A005187(n)]`
-/

namespace A257265.P16732277554095245081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257509 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A257265.P16732277554095245081

/-! ## A257265.P8655514398002298520

`char[A257509(n+1)]+char[A004134(n)-n]`
-/

namespace A257265.P8655514398002298520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257509 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004134 n - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A257265.P8655514398002298520

/-! ## A257265.P1609243518820798831

`char[A257509(n+1)]+Δ[A046699(n+1)]^n`
-/

namespace A257265.P1609243518820798831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257509 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046699 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n) ^ n

end

end A257265.P1609243518820798831

/-! ## A257265.P16385932741608401730

`A079559(n)+char[∑[A256489(n+1)]-A256489(n+1)]`
-/

namespace A257265.P16385932741608401730
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256489 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A256489 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A257265.P16385932741608401730

/-!
# A257266: Number of (n+2)X(1+2) 0..2 arrays with no 3x3 subblock diagonal sum less than the antidiagonal sum or central row sum equal to the central column sum.

The programs for A257266, there is no canonical definition to state claims against.
-/

/-! ## A257266.P320440325725133110

`A257270(∑[n]+1)`
-/

namespace A257266.P320440325725133110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A257266.P320440325725133110

/-! ## A257266.P7235337517741259502

`record[A257270(A065579(n+1))]`
-/

namespace A257266.P7235337517741259502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (A065579 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257266.P7235337517741259502

/-! ## A257266.P2903633815471852538

`record[A257270(A254052(n+1))]`
-/

namespace A257266.P2903633815471852538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (A254052 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257266.P2903633815471852538

/-! ## A257266.P8285290440875624631

`record[A257270(A257504(n+1))]`
-/

namespace A257266.P8285290440875624631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (A257504 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257266.P8285290440875624631

/-!
# A257267: Number of (n+2)X(2+2) 0..2 arrays with no 3x3 subblock diagonal sum less than the antidiagonal sum or central row sum equal to the central column sum.

The programs for A257267, there is no canonical definition to state claims against.
-/

/-! ## A257267.P7264357516028255758

`A257270(∑[n+1]+2)`
-/

namespace A257267.P7264357516028255758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A257267.P7264357516028255758

/-! ## A257267.P15426594569093864374

`record[A257270(A065579(n+1)+1)]`
-/

namespace A257267.P15426594569093864374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (A065579 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257267.P15426594569093864374

/-! ## A257267.P1462473308888699652

`record[A257270(A257504(n+1)+1)]`
-/

namespace A257267.P1462473308888699652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (A257504 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257267.P1462473308888699652

/-! ## A257267.P9584525918115460812

`record[A010054(n)*A257270(n+2)]`
-/

namespace A257267.P9584525918115460812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A257270 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257267.P9584525918115460812

/-! ## A257267.P14651266375485695261

`record[gcd(A025581(n), A257270(n+3))]`
-/

namespace A257267.P14651266375485695261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A257270 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257267.P14651266375485695261

/-!
# A257268: Number of (n+2)X(3+2) 0..2 arrays with no 3x3 subblock diagonal sum less than the antidiagonal sum or central row sum equal to the central column sum.

The programs for A257268, there is no canonical definition to state claims against.
-/

/-! ## A257268.P9602472349732623587

`A257270(∑[n+2]+4)`
-/

namespace A257268.P9602472349732623587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A257268.P9602472349732623587

/-! ## A257268.P11001003603379470828

`record[gcd(A257238(n), A257270(n+4))]`
-/

namespace A257268.P11001003603379470828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A257238 n) (A257270 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257268.P11001003603379470828

/-!
# A257269: Number of (n+2)X(4+2) 0..2 arrays with no 3x3 subblock diagonal sum less than the antidiagonal sum or central row sum equal to the central column sum.

The programs for A257269, there is no canonical definition to state claims against.
-/

/-! ## A257269.P9432221300332918347

`A257270(∑[n+3]+7)`
-/

namespace A257269.P9432221300332918347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257270 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A257269.P9432221300332918347

/-!
# A257271: Inverse of the permutation A257470.

The programs for A257271, there is no canonical definition to state claims against.
-/

/-! ## A257271.P10145407765484007026

`fo[A257470(n)]`
-/

namespace A257271.P10145407765484007026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257470 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A257271.P10145407765484007026

/-!
# A257272: a(n) = 2^(n-1)*(2^n+7).

The programs for A257272, the canonical program `A257272.P16493853454340920750` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257272 has offset 0).

The definition of A257272 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n-1)*(2^n+7)` (program `A257272.P13663214575237314891`, by `A257272.P13663214575237314891.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257272.P8133283919621691006

`ogf((4-15x)/(1-6x+8x^2))`
-/

namespace A257272.P8133283919621691006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -15] [1, -6, 8] n

end

end A257272.P8133283919621691006

namespace A257272

/-- `ogf((4-15x)/(1-6x+8x^2))` -/
def P8133283919621691006.Spec : Prop :=
  ∀ n, P8133283919621691006.a n = A257272 n

/-- Found by the tactic `generating_function`. -/
theorem P8133283919621691006.correct : P8133283919621691006.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257272, Nat.add_sub_cancel, A257272.P8133283919621691006.a, A257272.P16493853454340920750.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A257272

/-! ## A257272.P13663214575237314891

`2^(n-1)*(2^n+7)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257272.P13663214575237314891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (2 ^ n + 7 : ℚ)

end

end A257272.P13663214575237314891

namespace A257272

/-- `2^(n-1)*(2^n+7)` -/
def P13663214575237314891.Spec : Prop :=
  ∀ n, P13663214575237314891.a n = (A257272 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P13663214575237314891.correct : P13663214575237314891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A257272, Nat.add_sub_cancel, A257272.P13663214575237314891.a, A257272.P16493853454340920750.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A257272, Nat.add_sub_cancel, A257272.P13663214575237314891.a, A257272.P16493853454340920750.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A257272

/-! ## A257272.P13597090239758818135

`4^(n-1)+a(n-1)+a(n-1)` with `a(0)=4`
-/

namespace A257272.P13597090239758818135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + a (n - 1) + a (n - 1)

end

end A257272.P13597090239758818135

namespace A257272

/-- `4^(n-1)+a(n-1)+a(n-1)` -/
def P13597090239758818135.Spec : Prop :=
  ∀ n, P13597090239758818135.a n = (A257272 n : ℚ)

end A257272

/-! ## A257272.P5565411249870223677

`record[a(xor(1, n-2))+3*a(n-2)]` with `a(0)=4, a(1)=-3`
-/

namespace A257272.P5565411249870223677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, -3] fun n f1 =>
  f1 (Int.xor 1 ((n : ℤ) - 2)).toNat + 3 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257272.P5565411249870223677

namespace A257272

/-- `record[a(xor(1, n-2))+3*a(n-2)]` -/
def P5565411249870223677.Spec : Prop :=
  ∀ n, P5565411249870223677.a n = A257272 n

end A257272

/-! ## A257272.P1959061199234154235

`abs(2*(3*a(n-1)-4*a(n-2)))` with `a(0)=4, a(1)=9`
-/

namespace A257272.P1959061199234154235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n a =>
  |2 * (3 * a (n - 1) - 4 * a (n - 2))|

end

end A257272.P1959061199234154235

namespace A257272

/-- `abs(2*(3*a(n-1)-4*a(n-2)))` -/
def P1959061199234154235.Spec : Prop :=
  ∀ n, P1959061199234154235.a n = A257272 n

end A257272

/-! ## A257272.P8148281843494857212

`floor(2*(3*a(n-1)-4*a(n-2)))` with `a(0)=4, a(1)=9`

`floor` is left out, it is the identity on integers.
-/

namespace A257272.P8148281843494857212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n a =>
  2 * (3 * a (n - 1) - 4 * a (n - 2))

end

end A257272.P8148281843494857212

namespace A257272

/-- `floor(2*(3*a(n-1)-4*a(n-2)))` -/
def P8148281843494857212.Spec : Prop :=
  ∀ n, P8148281843494857212.a n = A257272 n

/-- Found by the tactic `unfold`. -/
theorem P8148281843494857212.correct : P8148281843494857212.Spec := by
  intro n
  simp only [A257272, Nat.add_sub_cancel, A257272.P8148281843494857212.a, A257272.P16493853454340920750.a, SequenceMachineLib.memo_apply]

end A257272

/-! ## A257272.P16493853454340920750

`ceil(2*(3*a(n-1)-4*a(n-2)))` with `a(0)=4, a(1)=9`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257272

/-- `ceil(2*(3*a(n-1)-4*a(n-2)))` -/
def P16493853454340920750.Spec : Prop :=
  ∀ n, P16493853454340920750.a n = A257272 n

theorem P16493853454340920750.correct : P16493853454340920750.Spec := by
  intro n
  simp only [A257272]

end A257272

/-! ## A257272.P8723839230051982704

`∑[2*(3*a(n-1)-4*a(n-2))]` with `a(0)=4, a(1)=5, a(2)=13`
-/

namespace A257272.P8723839230051982704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 5, 13] fun n f1 =>
  2 * (3 * f1 (n - 1) - 4 * f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257272.P8723839230051982704

namespace A257272

/-- `∑[2*(3*a(n-1)-4*a(n-2))]` -/
def P8723839230051982704.Spec : Prop :=
  ∀ n, P8723839230051982704.a n = A257272 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8723839230051982704.correct : P8723839230051982704.Spec := by
  sequence_tactic Tactics.keepers_merged [A257272] [A257272.P8723839230051982704.f1, A257272.P8723839230051982704.a, A257272.P16493853454340920750.a] []

end A257272

/-! ## A257272.P15772790572676378282

`A256873(n)+2^n`
-/

namespace A257272.P15772790572676378282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256873 n + (2 ^ n : ℤ)

end

end A257272.P15772790572676378282

namespace A257272

/-- `A256873(n)+2^n` -/
def P15772790572676378282.Spec : Prop :=
  ∀ n, P15772790572676378282.a n = A257272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15772790572676378282.correct : P15772790572676378282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257272] [A257272.P15772790572676378282.a, A257272.P16493853454340920750.a] [A256873, A256873.P17064703439970435902.a]

end A257272

/-! ## A257272.P1868902703824751875

`A257273(n)+2^(n+1)`
-/

namespace A257272.P1868902703824751875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257273 n + (2 ^ (n + 1) : ℤ)

end

end A257272.P1868902703824751875

namespace A257272

/-- `A257273(n)+2^(n+1)` -/
def P1868902703824751875.Spec : Prop :=
  ∀ n, P1868902703824751875.a n = A257272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1868902703824751875.correct : P1868902703824751875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257272] [A257272.P1868902703824751875.a, A257272.P16493853454340920750.a] [A257273, A257273.P18251651217494615650.a]

end A257272

/-! ## A257272.P6947038898746200673

`A006516(n)+2^(n+2)`
-/

namespace A257272.P6947038898746200673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006516 n + (2 ^ (n + 2) : ℤ)

end

end A257272.P6947038898746200673

namespace A257272

/-- `A006516(n)+2^(n+2)` -/
def P6947038898746200673.Spec : Prop :=
  ∀ n, P6947038898746200673.a n = A257272 n

end A257272

/-! ## A257272.P13461599901204026854

`A256871(n)-2^(n+1)`
-/

namespace A257272.P13461599901204026854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256871 n - (2 ^ (n + 1) : ℤ)

end

end A257272.P13461599901204026854

namespace A257272

/-- `A256871(n)-2^(n+1)` -/
def P13461599901204026854.Spec : Prop :=
  ∀ n, P13461599901204026854.a n = A257272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13461599901204026854.correct : P13461599901204026854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257272] [A257272.P13461599901204026854.a, A257272.P16493853454340920750.a] [A256871, A256871.P17432401676680563634.a]

end A257272

/-! ## A257272.P9805440375510208840

`A131577(n)²+2*a(n-1)` with `a(0)=4`
-/

namespace A257272.P9805440375510208840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A131577 n ^ 2 + 2 * a (n - 1)

end

end A257272.P9805440375510208840

namespace A257272

/-- `A131577(n)²+2*a(n-1)` -/
def P9805440375510208840.Spec : Prop :=
  ∀ n, P9805440375510208840.a n = A257272 n

end A257272

/-! ## A257272.P17148818241374178724

`4*a(n-1)-2^(n-1)-A007283(n)` with `a(0)=4`
-/

namespace A257272.P17148818241374178724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  4 * a (n - 1) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (A007283 n : ℚ)

end

end A257272.P17148818241374178724

namespace A257272

/-- `4*a(n-1)-2^(n-1)-A007283(n)` -/
def P17148818241374178724.Spec : Prop :=
  ∀ n, P17148818241374178724.a n = (A257272 n : ℚ)

end A257272

/-! ## A257272.P11720732127111060077

`A007582(n)+A007283(n)`
-/

namespace A257272.P11720732127111060077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n + A007283 n

end

end A257272.P11720732127111060077

namespace A257272

/-- `A007582(n)+A007283(n)` -/
def P11720732127111060077.Spec : Prop :=
  ∀ n, P11720732127111060077.a n = A257272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11720732127111060077.correct : P11720732127111060077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257272] [A257272.P11720732127111060077.a, A257272.P16493853454340920750.a] [A007283, A007283.P7218590649391847614.a, A007582, A007582.P14418958717774849752.a]

end A257272

/-! ## A257272.P13350234962140444289

`A020707(n)+A006516(n)`
-/

namespace A257272.P13350234962140444289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020707 n + A006516 n

end

end A257272.P13350234962140444289

namespace A257272

/-- `A020707(n)+A006516(n)` -/
def P13350234962140444289.Spec : Prop :=
  ∀ n, P13350234962140444289.a n = A257272 n

end A257272

/-! ## A257272.P2283012149034700764

`A134165(n)+A001550(n)`
-/

namespace A257272.P2283012149034700764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134165 n + A001550 n

end

end A257272.P2283012149034700764

namespace A257272

/-- `A134165(n)+A001550(n)` -/
def P2283012149034700764.Spec : Prop :=
  ∀ n, P2283012149034700764.a n = A257272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2283012149034700764.correct : P2283012149034700764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257272] [A257272.P2283012149034700764.a, A257272.P16493853454340920750.a] [A001550, A001550.P5500954164040164324.a, A134165, A134165.P18082301119509088741.a]

end A257272

/-! ## A257272.P15219285972937751531

`A134045(n)+A067771(n)`
-/

namespace A257272.P15219285972937751531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134045 n + A067771 n

end

end A257272.P15219285972937751531

namespace A257272

/-- `A134045(n)+A067771(n)` -/
def P15219285972937751531.Spec : Prop :=
  ∀ n, P15219285972937751531.a n = A257272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15219285972937751531.correct : P15219285972937751531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257272] [A257272.P15219285972937751531.a, A257272.P16493853454340920750.a] [A067771, A067771.P15536293959813524838.a, A134045, A134045.P3229224252761631840.a]

end A257272

/-! ## A257272.P8271779792768759963

`A153894(n)+A134057(n)`
-/

namespace A257272.P8271779792768759963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153894 n + A134057 n

end

end A257272.P8271779792768759963

namespace A257272

/-- `A153894(n)+A134057(n)` -/
def P8271779792768759963.Spec : Prop :=
  ∀ n, P8271779792768759963.a n = A257272 n

end A257272

/-! ## A257272.P18208462621883174122

`A281481(n)+A153893(n)`
-/

namespace A257272.P18208462621883174122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281481 n + A153893 n

end

end A257272.P18208462621883174122

namespace A257272

/-- `A281481(n)+A153893(n)` -/
def P18208462621883174122.Spec : Prop :=
  ∀ n, P18208462621883174122.a n = A257272 n

end A257272

/-!
# A257273: a(n) = 2^(n-1)*(2^n+3).

The programs for A257273, the canonical program `A257273.P18251651217494615650` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257273 has offset 0).

The definition of A257273 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n-1)*(2^n+3)` (program `A257273.P12791137116942564133`, by `A257273.P12791137116942564133.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257273.P3008717126830034292

`ogf((2-7x)/(1-6x+8x^2))`
-/

namespace A257273.P3008717126830034292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -7] [1, -6, 8] n

end

end A257273.P3008717126830034292

namespace A257273

/-- `ogf((2-7x)/(1-6x+8x^2))` -/
def P3008717126830034292.Spec : Prop :=
  ∀ n, P3008717126830034292.a n = A257273 n

/-- Found by the tactic `generating_function`. -/
theorem P3008717126830034292.correct : P3008717126830034292.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257273, Nat.add_sub_cancel, A257273.P3008717126830034292.a, A257273.P18251651217494615650.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A257273

/-! ## A257273.P12791137116942564133

`2^(n-1)*(2^n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A257273.P12791137116942564133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (2 ^ n + 3 : ℚ)

end

end A257273.P12791137116942564133

namespace A257273

/-- `2^(n-1)*(2^n+3)` -/
def P12791137116942564133.Spec : Prop :=
  ∀ n, P12791137116942564133.a n = (A257273 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12791137116942564133.correct : P12791137116942564133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A257273, Nat.add_sub_cancel, A257273.P12791137116942564133.a, A257273.P18251651217494615650.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A257273, Nat.add_sub_cancel, A257273.P12791137116942564133.a, A257273.P18251651217494615650.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A257273

/-! ## A257273.P18251651217494615650

`6*a(n-1)-8*a(n-2)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257273

/-- `6*a(n-1)-8*a(n-2)` -/
def P18251651217494615650.Spec : Prop :=
  ∀ n, P18251651217494615650.a n = A257273 n

theorem P18251651217494615650.correct : P18251651217494615650.Spec := by
  intro n
  simp only [A257273]

end A257273

/-! ## A257273.P6366231708182937150

`a(n-1)+a(n-1)+4^(n-1)` with `a(0)=2`
-/

namespace A257273.P6366231708182937150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (a (n - 1) + (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A257273.P6366231708182937150

namespace A257273

/-- `a(n-1)+a(n-1)+4^(n-1)` -/
def P6366231708182937150.Spec : Prop :=
  ∀ n, P6366231708182937150.a n = (A257273 n : ℚ)

end A257273

/-! ## A257273.P9881885566320550320

`A028401(n+2)-1`
-/

namespace A257273.P9881885566320550320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028401 (n + 2) - 1

end

end A257273.P9881885566320550320

namespace A257273

/-- `A028401(n+2)-1` -/
def P9881885566320550320.Spec : Prop :=
  ∀ n, P9881885566320550320.a n = A257273 n

end A257273

/-! ## A257273.P3170749684545823831

`3*A007581(n)-1`
-/

namespace A257273.P3170749684545823831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A007581 n - 1

end

end A257273.P3170749684545823831

namespace A257273

/-- `3*A007581(n)-1` -/
def P3170749684545823831.Spec : Prop :=
  ∀ n, P3170749684545823831.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3170749684545823831.correct : P3170749684545823831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P3170749684545823831.a, A257273.P18251651217494615650.a] [A007581, A007581.P15232168184730947590.a]

end A257273

/-! ## A257273.P3500850435009664111

`3*A076024(n)+2`
-/

namespace A257273.P3500850435009664111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A076024 n + 2

end

end A257273.P3500850435009664111

namespace A257273

/-- `3*A076024(n)+2` -/
def P3500850435009664111.Spec : Prop :=
  ∀ n, P3500850435009664111.a n = A257273 n

end A257273

/-! ## A257273.P7174010328050770511

`A290075(2*n+3)`
-/

namespace A257273.P7174010328050770511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290075 (2 * n + 3)

end

end A257273.P7174010328050770511

namespace A257273

/-- `A290075(2*n+3)` -/
def P7174010328050770511.Spec : Prop :=
  ∀ n, P7174010328050770511.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7174010328050770511.correct : P7174010328050770511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P7174010328050770511.a, A257273.P18251651217494615650.a] [A290075, A290075.P3657318124371409779.a]

end A257273

/-! ## A257273.P12050328724700560817

`(A239679(n)-3)/2`
-/

namespace A257273.P12050328724700560817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239679 n - 3 : ℚ) / 2

end

end A257273.P12050328724700560817

namespace A257273

/-- `(A239679(n)-3)/2` -/
def P12050328724700560817.Spec : Prop :=
  ∀ n, P12050328724700560817.a n = (A257273 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12050328724700560817.correct : P12050328724700560817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P12050328724700560817.a, A257273.P18251651217494615650.a] [A239679, A239679.P8427469795085687671.a]

end A257273

/-! ## A257273.P7524134106584031241

`A007582(n)+2^n`
-/

namespace A257273.P7524134106584031241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n + (2 ^ n : ℤ)

end

end A257273.P7524134106584031241

namespace A257273

/-- `A007582(n)+2^n` -/
def P7524134106584031241.Spec : Prop :=
  ∀ n, P7524134106584031241.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7524134106584031241.correct : P7524134106584031241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P7524134106584031241.a, A257273.P18251651217494615650.a] [A007582, A007582.P14418958717774849752.a]

end A257273

/-! ## A257273.P9710712134186563001

`A084869(n)+3^n`
-/

namespace A257273.P9710712134186563001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084869 n + (3 ^ n : ℤ)

end

end A257273.P9710712134186563001

namespace A257273

/-- `A084869(n)+3^n` -/
def P9710712134186563001.Spec : Prop :=
  ∀ n, P9710712134186563001.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9710712134186563001.correct : P9710712134186563001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P9710712134186563001.a, A257273.P18251651217494615650.a] [A084869, A084869.P2000160284757334576.a]

end A257273

/-! ## A257273.P9458196794797180864

`A256873(n)-2^n`
-/

namespace A257273.P9458196794797180864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256873 n - (2 ^ n : ℤ)

end

end A257273.P9458196794797180864

namespace A257273

/-- `A256873(n)-2^n` -/
def P9458196794797180864.Spec : Prop :=
  ∀ n, P9458196794797180864.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9458196794797180864.correct : P9458196794797180864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P9458196794797180864.a, A257273.P18251651217494615650.a] [A256873, A256873.P17064703439970435902.a]

end A257273

/-! ## A257273.P11535090035469272735

`3*A124303(n+1)-1`
-/

namespace A257273.P11535090035469272735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A124303 (n + 1) - 1

end

end A257273.P11535090035469272735

namespace A257273

/-- `3*A124303(n+1)-1` -/
def P11535090035469272735.Spec : Prop :=
  ∀ n, P11535090035469272735.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11535090035469272735.correct : P11535090035469272735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P11535090035469272735.a, A257273.P18251651217494615650.a] [A124303, A124303.P8489952751879569892.a]

end A257273

/-! ## A257273.P2183220336450073251

`A006516(n)+2^(n+1)`
-/

namespace A257273.P2183220336450073251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006516 n + (2 ^ (n + 1) : ℤ)

end

end A257273.P2183220336450073251

namespace A257273

/-- `A006516(n)+2^(n+1)` -/
def P2183220336450073251.Spec : Prop :=
  ∀ n, P2183220336450073251.a n = A257273 n

end A257273

/-! ## A257273.P14368042893044438061

`A257272(n)-2^(n+1)`
-/

namespace A257273.P14368042893044438061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257272 n - (2 ^ (n + 1) : ℤ)

end

end A257273.P14368042893044438061

namespace A257273

/-- `A257272(n)-2^(n+1)` -/
def P14368042893044438061.Spec : Prop :=
  ∀ n, P14368042893044438061.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14368042893044438061.correct : P14368042893044438061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P14368042893044438061.a, A257273.P18251651217494615650.a] [A257272, A257272.P16493853454340920750.a]

end A257273

/-! ## A257273.P15163432115018189534

`A256871(n)-2^(n+2)`
-/

namespace A257273.P15163432115018189534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256871 n - (2 ^ (n + 2) : ℤ)

end

end A257273.P15163432115018189534

namespace A257273

/-- `A256871(n)-2^(n+2)` -/
def P15163432115018189534.Spec : Prop :=
  ∀ n, P15163432115018189534.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15163432115018189534.correct : P15163432115018189534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P15163432115018189534.a, A257273.P18251651217494615650.a] [A256871, A256871.P17432401676680563634.a]

end A257273

/-! ## A257273.P8120406966023443048

`A032125(n)+a(n-1)` with `a(0)=2`
-/

namespace A257273.P8120406966023443048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A032125 n + a (n - 1)

end

end A257273.P8120406966023443048

namespace A257273

/-- `A032125(n)+a(n-1)` -/
def P8120406966023443048.Spec : Prop :=
  ∀ n, P8120406966023443048.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8120406966023443048.correct : P8120406966023443048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P8120406966023443048.a, A257273.P18251651217494615650.a] [A032125, A032125.P17237799082748427411.a]

end A257273

/-! ## A257273.P7859067919757663587

`∑{#}[n, C(n, #)*A115098(#)]`
-/

namespace A257273.P7859067919757663587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A115098 k

end

end A257273.P7859067919757663587

namespace A257273

/-- `∑{#}[n, C(n, #)*A115098(#)]` -/
def P7859067919757663587.Spec : Prop :=
  ∀ n, P7859067919757663587.a n = A257273 n

end A257273

/-! ## A257273.P12962975329588214039

`A056450(n)+A003665(n)`
-/

namespace A257273.P12962975329588214039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056450 n + A003665 n

end

end A257273.P12962975329588214039

namespace A257273

/-- `A056450(n)+A003665(n)` -/
def P12962975329588214039.Spec : Prop :=
  ∀ n, P12962975329588214039.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12962975329588214039.correct : P12962975329588214039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P12962975329588214039.a, A257273.P18251651217494615650.a] [A003665, A003665.P2110433556491732309.a, A056450, A056450.P16702208862633793880.a]

end A257273

/-! ## A257273.P9543732327456952300

`A081294(n)+A003945(n)`
-/

namespace A257273.P9543732327456952300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081294 n + A003945 n

end

end A257273.P9543732327456952300

namespace A257273

/-- `A081294(n)+A003945(n)` -/
def P9543732327456952300.Spec : Prop :=
  ∀ n, P9543732327456952300.a n = A257273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9543732327456952300.correct : P9543732327456952300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257273] [A257273.P9543732327456952300.a, A257273.P18251651217494615650.a] [A003945, A003945.P12788170286662564492.a, A081294, A081294.P14054507065107062197.a]

end A257273

/-!
# A257275: Numbers equal to some partial product of the sequence of their digits, repeated over and over again.

The programs for A257275, there is no canonical definition to state claims against.
-/

/-! ## A257275.P5641731940838590435

`A128606(A132722(n+1)%A346530(n+1))`
-/

namespace A257275.P5641731940838590435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128606 (Int.tmod (A132722 (n + 1)) (A346530 (n + 1))).toNat

end

end A257275.P5641731940838590435

/-! ## A257275.P4326915515879744562

`A007602(A083114(A052382(A083115(A007602(n+1)))))`
-/

namespace A257275.P4326915515879744562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007602 (A083114 (A052382 (A083115 (A007602 (n + 1)).toNat).toNat).toNat).toNat

end

end A257275.P4326915515879744562

/-! ## A257275.P9199571718324003615

`A257554(A052382(A052382(A167620(A052382(n+1)))))`
-/

namespace A257275.P9199571718324003615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257554 (A052382 (A052382 (A167620 (A052382 (n + 1)).toNat).toNat).toNat).toNat

end

end A257275.P9199571718324003615

/-! ## A257275.P10263999823976401827

`A270393(comp[10*n])`
-/

namespace A257275.P10263999823976401827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270393 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A257275.P10263999823976401827

/-! ## A257275.P17276093449389754134

`or(n+1, A124107(n+1))`
-/

namespace A257275.P17276093449389754134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (A124107 (n + 1))

end

end A257275.P17276093449389754134

/-!
# A257276: Inverse permutation of A257277 (least unused number having a digit that divides the previous term).

The programs for A257276, there is no canonical definition to state claims against.
-/

/-! ## A257276.P3123349227193983257

`fo[A257277(n)]`
-/

namespace A257276.P3123349227193983257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257277 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A257276.P3123349227193983257

/-!
# A257277: a(n+1) has a digit that divides a(n) and is the least positive integer not appearing earlier with this property.

The programs for A257277, there is no canonical definition to state claims against.
-/

/-! ## A257277.P7683335070656664458

`fo[A257276(n)]`
-/

namespace A257277.P7683335070656664458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257276 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A257277.P7683335070656664458

/-! ## A257277.P16258570910428391391

`∑{e}[2^n, A323821(#)]`
-/

namespace A257277.P16258570910428391391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A323821 (Nat.factorization (f1 n) p)

end

end A257277.P16258570910428391391

/-! ## A257277.P11039678018306670564

`∑{e}[2^n, A351840(#)]`
-/

namespace A257277.P11039678018306670564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A351840 (Nat.factorization (f1 n) p)

end

end A257277.P11039678018306670564

/-! ## A257277.P3214147215247773160

`A323821(A151838(n)+n)-A151838(n)`
-/

namespace A257277.P3214147215247773160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323821 (A151838 n + (n : ℤ)).toNat - A151838 n

end

end A257277.P3214147215247773160

/-! ## A257277.P5999043302960663118

`A351840(A151838(n)+n)-A151838(n)`
-/

namespace A257277.P5999043302960663118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351840 (A151838 n + (n : ℤ)).toNat - A151838 n

end

end A257277.P5999043302960663118

/-!
# A257278: Prime powers p^m with p <= m.

The programs for A257278, there is no canonical definition to state claims against.
-/

/-! ## A257278.P12984764558640808486

`A257572(n+1)^A257573(n+1)`
-/

namespace A257278.P12984764558640808486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257572 (n + 1) : ℚ) ^ (A257573 (n + 1) : ℤ)

end

end A257278.P12984764558640808486

/-! ## A257278.P14647361800857876356

`∪[A192135(1+n), A368107(n+1)]`
-/

namespace A257278.P14647361800857876356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192135 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368107 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P14647361800857876356

/-! ## A257278.P11241597564876818129

`∩[A054744(n+1), A100391(n+1)]`
-/

namespace A257278.P11241597564876818129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054744 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100391 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P11241597564876818129

/-! ## A257278.P3111733496937882102

`∩[A100391(n+1), A122494(n+1)]`
-/

namespace A257278.P3111733496937882102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100391 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P3111733496937882102

/-! ## A257278.P16947211818369985633

`∩[A100391(n+1), A380731(n+1)]`
-/

namespace A257278.P16947211818369985633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100391 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P16947211818369985633

/-! ## A257278.P9132554165043084632

`∩[A068936(n+1), A100391(n+1)]`
-/

namespace A257278.P9132554165043084632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100391 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P9132554165043084632

/-! ## A257278.P3162207184785610883

`∩[A025475(n+1), A122494(n+1)]`
-/

namespace A257278.P3162207184785610883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P3162207184785610883

/-! ## A257278.P962019707711055064

`∩[A073540(n+1), A122494(n+1)]`
-/

namespace A257278.P962019707711055064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P962019707711055064

/-! ## A257278.P3356208648720941516

`∩[A054744(n+1), A246067(n+1)]`
-/

namespace A257278.P3356208648720941516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054744 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246067 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P3356208648720941516

/-! ## A257278.P3554029316434569371

`∩[A054744(n+1), A246547(n+1)]`
-/

namespace A257278.P3554029316434569371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054744 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257278.P3554029316434569371

/-!
# A257279: Zeroless prime powers p^m with p <= m.

The programs for A257279, there is no canonical definition to state claims against.
-/

/-! ## A257279.P5995223762060399363

`∩[A122494(n+1), A195942(n+1)]`
-/

namespace A257279.P5995223762060399363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195942 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257279.P5995223762060399363

/-! ## A257279.P16811559251845648535

`∩[A195942(n+1), A257278(n+1)]`
-/

namespace A257279.P16811559251845648535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257278 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257279.P16811559251845648535

/-! ## A257279.P7499728159011546181

`∩[A195942(n+1), A380731(n+1)]`
-/

namespace A257279.P7499728159011546181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257279.P7499728159011546181

/-! ## A257279.P16419506659978757702

`∩[A068306(n+1), A195942(n+1)]`
-/

namespace A257279.P16419506659978757702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068306 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195942 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257279.P16419506659978757702

/-! ## A257279.P3917355945800325204

`∩[A113645(n+1), A195942(n+1)]`
-/

namespace A257279.P3917355945800325204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195942 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257279.P3917355945800325204

/-!
# A257280: Inverse permutation of A139080 (a(n+1) = least unused m such that floor(max(m,a(n))/min(m,a(n))) = 2).

The programs for A257280, there is no canonical definition to state claims against.
-/

/-! ## A257280.P7769814883589396905

`fo[A139080(n+1)-1]+1`
-/

namespace A257280.P7769814883589396905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139080 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A257280.P7769814883589396905

/-!
# A257281: Chocolate square numbers.

The programs for A257281, there is no canonical definition to state claims against.
-/

/-! ## A257281.P14374487081256657798

`A261964(C(2*n, 2)-n+1)`
-/

namespace A257281.P14374487081256657798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261964 ((Nat.choose (2 * n) 2 : ℤ) - (n : ℤ) + 1).toNat

end

end A257281.P14374487081256657798

/-!
# A257282: Numbers whose square is not the sum of two consecutive nonsquares.

The programs for A257282, the canonical program `A257282.P3133761122508046710` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257282 has offset 1).

The definition of A257282 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257282.P8410500447545054761

`sqrt(A256944(1+n))`
-/

namespace A257282.P8410500447545054761
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A256944 (1 + n) : ℝ)

end

end A257282.P8410500447545054761

namespace A257282

/-- `sqrt(A256944(1+n))` -/
def P8410500447545054761.Spec : Prop :=
  ∀ n, P8410500447545054761.a n = (A257282 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8410500447545054761.correct : P8410500447545054761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257282] [A257282.P8410500447545054761.a, A257282.P3133761122508046710.f1, A257282.P3133761122508046710.a] [A256944, A256944.P11403239477205446670.a, A257292, A257292.P7420582518654477351.f2, A257292.P7420582518654477351.f1, A257292.P7420582518654477351.a, A000129, A000129.P3563729298025900801.a]

end A257282

/-! ## A257282.P3133761122508046710

`comp[A257292(n+1)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A257282

/-- `comp[A257292(n+1)]` -/
def P3133761122508046710.Spec : Prop :=
  ∀ n, (P3133761122508046710.a n : ℤ) = A257282 (n + 1)

theorem P3133761122508046710.correct : P3133761122508046710.Spec := by
  intro n
  simp only [A257282, Nat.add_sub_cancel]

end A257282

/-! ## A257282.P1226971077985370467

`∪[2*n, A078057(n)]`
-/

namespace A257282.P1226971077985370467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257282.P1226971077985370467

namespace A257282

/-- `∪[2*n, A078057(n)]` -/
def P1226971077985370467.Spec : Prop :=
  ∀ n, (P1226971077985370467.a n : ℤ) = A257282 (n + 1)

end A257282

/-! ## A257282.P7785725133521090178

`∪[2*n, A001333(n+1)]`
-/

namespace A257282.P7785725133521090178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257282.P7785725133521090178

namespace A257282

/-- `∪[2*n, A001333(n+1)]` -/
def P7785725133521090178.Spec : Prop :=
  ∀ n, (P7785725133521090178.a n : ℤ) = A257282 (n + 1)

end A257282

/-! ## A257282.P10553771904313325933

`∪[2*n, A119016(n+1)]`
-/

namespace A257282.P10553771904313325933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257282.P10553771904313325933

namespace A257282

/-- `∪[2*n, A119016(n+1)]` -/
def P10553771904313325933.Spec : Prop :=
  ∀ n, (P10553771904313325933.a n : ℤ) = A257282 (n + 1)

end A257282

/-! ## A257282.P418296439062850464

`∪[2*n, A143607(n+1)]`
-/

namespace A257282.P418296439062850464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143607 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257282.P418296439062850464

namespace A257282

/-- `∪[2*n, A143607(n+1)]` -/
def P418296439062850464.Spec : Prop :=
  ∀ n, (P418296439062850464.a n : ℤ) = A257282 (n + 1)

end A257282

/-! ## A257282.P6327217391991169470

`∪[2*n, A331115(n+1)]`
-/

namespace A257282.P6327217391991169470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257282.P6327217391991169470

namespace A257282

/-- `∪[2*n, A331115(n+1)]` -/
def P6327217391991169470.Spec : Prop :=
  ∀ n, (P6327217391991169470.a n : ℤ) = A257282 (n + 1)

end A257282

/-! ## A257282.P15193510349210001950

`∪[2*n, A082766(n+2)]`
-/

namespace A257282.P15193510349210001950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082766 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257282.P15193510349210001950

namespace A257282

/-- `∪[2*n, A082766(n+2)]` -/
def P15193510349210001950.Spec : Prop :=
  ∀ n, (P15193510349210001950.a n : ℤ) = A257282 (n + 1)

end A257282

/-! ## A257282.P7872386583437566354

`∪[2*n, A065375(2*n+1)]`
-/

namespace A257282.P7872386583437566354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065375 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A257282.P7872386583437566354

namespace A257282

/-- `∪[2*n, A065375(2*n+1)]` -/
def P7872386583437566354.Spec : Prop :=
  ∀ n, (P7872386583437566354.a n : ℤ) = A257282 (n + 1)

end A257282

/-! ## A257282.P8595607057284652137

`comp[record[(2*n+5)%A288215(n+2)]]`
-/

namespace A257282.P8595607057284652137
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * n + 5 : ℤ) (A288215 (n + 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A257282.P8595607057284652137

namespace A257282

/-- `comp[record[(2*n+5)%A288215(n+2)]]` -/
def P8595607057284652137.Spec : Prop :=
  ∀ n, (P8595607057284652137.a n : ℤ) = A257282 (n + 1)

end A257282

/-! ## A257282.P566934102987779305

`record[A074840(n+1)/A152271(A265744(n))]`
-/

namespace A257282.P566934102987779305
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074840 (n + 1) : ℚ) / (A152271 (A265744 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257282.P566934102987779305

namespace A257282

/-- `record[A074840(n+1)/A152271(A265744(n))]` -/
def P566934102987779305.Spec : Prop :=
  ∀ n, P566934102987779305.a n = (A257282 (n + 1) : ℚ)

end A257282

/-! ## A257282.P15877593261492453229

`A056926(A256944(n+1))`
-/

namespace A257282.P15877593261492453229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A256944 (n + 1)).toNat

end

end A257282.P15877593261492453229

namespace A257282

/-- `A056926(A256944(n+1))` -/
def P15877593261492453229.Spec : Prop :=
  ∀ n, P15877593261492453229.a n = A257282 (n + 1)

end A257282

/-! ## A257282.P8981139482624314639

`A262689(A256944(n+1)%A027789(n+1))`
-/

namespace A257282.P8981139482624314639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (Int.tmod (A256944 (n + 1)) (A027789 (n + 1))).toNat

end

end A257282.P8981139482624314639

namespace A257282

/-- `A262689(A256944(n+1)%A027789(n+1))` -/
def P8981139482624314639.Spec : Prop :=
  ∀ n, P8981139482624314639.a n = A257282 (n + 1)

end A257282

/-! ## A257282.P6644553498668910767

`A262689(A256944(n+1)+A262689(n)²)`
-/

namespace A257282.P6644553498668910767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A256944 (n + 1) + A262689 n ^ 2).toNat

end

end A257282.P6644553498668910767

namespace A257282

/-- `A262689(A256944(n+1)+A262689(n)²)` -/
def P6644553498668910767.Spec : Prop :=
  ∀ n, P6644553498668910767.a n = A257282 (n + 1)

end A257282

/-!
# A257283: Numbers n not divisible by 3 such that n^2 written in base 3 has no digit > 1.

The programs for A257283, there is no canonical definition to state claims against.
-/

/-! ## A257283.P7618649553435955527

`∩[A001651(n+1), A176189(n+1)]`
-/

namespace A257283.P7618649553435955527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176189 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A257283.P7618649553435955527

/-! ## A257283.P14539557340185005852

`record[A038502(A176189(n+1))]`
-/

namespace A257283.P14539557340185005852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038502 (A176189 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257283.P14539557340185005852

/-! ## A257283.P15624996486500475404

`filter[A176189(n+1), A011655(#)]`
-/

namespace A257283.P15624996486500475404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176189 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011655 (f1 j).toNat = 1) n)

end

end A257283.P15624996486500475404

/-! ## A257283.P4297405983463636162

`filter[A176189(n+1), A267208(#)]`
-/

namespace A257283.P4297405983463636162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176189 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267208 (f1 j).toNat = 1) n)

end

end A257283.P4297405983463636162

/-! ## A257283.P2591143539378195768

`record[A091684(A176189(n-log2(1/2)))]`
-/

namespace A257283.P2591143539378195768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091684 (A176189 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257283.P2591143539378195768

/-!
# A257284: Numbers n not divisible by 2 such that n^2 written in base 4 has no digit > 1.

The programs for A257284, there is no canonical definition to state claims against.
-/

/-! ## A257284.P17552580226828686318

`filter[A114400(n+1), A374134(#)]`
-/

namespace A257284.P17552580226828686318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A257284.P17552580226828686318

/-! ## A257284.P6127089268091340353

`filter[A114400(n+1), A374136(#)]`
-/

namespace A257284.P6127089268091340353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374136 (f1 j).toNat = 1) n)

end

end A257284.P6127089268091340353

/-! ## A257284.P610803791818881690

`filter[A114400(n+1), A356172(#)]`
-/

namespace A257284.P610803791818881690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356172 (f1 j).toNat = 1) n)

end

end A257284.P610803791818881690

/-! ## A257284.P13309002968550960547

`record[A093178(A114400(n))]`
-/

namespace A257284.P13309002968550960547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A114400 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257284.P13309002968550960547

/-! ## A257284.P17505306878621266993

`sqrt(∩[n², A098871(n)])`
-/

namespace A257284.P17505306878621266993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098871 n

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n : ℝ)

end

end A257284.P17505306878621266993

/-!
# A257285: a(n) = 4*5^n - 3*4^n.

The programs for A257285, the canonical program `A257285.P2550582451569983230` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257285 has offset 0).

The definition of A257285 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*5^n-3*4^n` (program `A257285.P2550582451569983230`, by `A257285.P2550582451569983230.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257285.P7208947674107327266

`ogf((1-x)/(1-9x+20x^2))`
-/

namespace A257285.P7208947674107327266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -9, 20] n

end

end A257285.P7208947674107327266

namespace A257285

/-- `ogf((1-x)/(1-9x+20x^2))` -/
def P7208947674107327266.Spec : Prop :=
  ∀ n, P7208947674107327266.a n = A257285 n

/-- Found by the tactic `generating_function`. -/
theorem P7208947674107327266.correct : P7208947674107327266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257285, Nat.add_sub_cancel, A257285.P7208947674107327266.a, A257285.P2550582451569983230.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A257285

/-! ## A257285.P2550582451569983230

`4*5^n-3*4^n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257285

/-- `4*5^n-3*4^n` -/
def P2550582451569983230.Spec : Prop :=
  ∀ n, P2550582451569983230.a n = A257285 n

theorem P2550582451569983230.correct : P2550582451569983230.Spec := by
  intro n
  simp only [A257285]

end A257285

/-! ## A257285.P11966579607741334914

`9*a(n-1)-20*a(n-2)` with `a(0)=1, a(1)=8`
-/

namespace A257285.P11966579607741334914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  9 * a (n - 1) - 20 * a (n - 2)

end

end A257285.P11966579607741334914

namespace A257285

/-- `9*a(n-1)-20*a(n-2)` -/
def P11966579607741334914.Spec : Prop :=
  ∀ n, P11966579607741334914.a n = A257285 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11966579607741334914.correct : P11966579607741334914.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A257285, Nat.add_sub_cancel, A257285.P11966579607741334914.a, A257285.P2550582451569983230.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A257285, Nat.add_sub_cancel, A257285.P11966579607741334914.a, A257285.P2550582451569983230.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A257285

/-! ## A257285.P567646123062361222

`Δ[5^gcd(n, n)-4^n]`
-/

namespace A257285.P567646123062361222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ Nat.gcd n n : ℤ) - (4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257285.P567646123062361222

namespace A257285

/-- `Δ[5^gcd(n, n)-4^n]` -/
def P567646123062361222.Spec : Prop :=
  ∀ n, P567646123062361222.a n = A257285 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P567646123062361222.correct : P567646123062361222.Spec := by
  intro n
  simp only [A257285, Nat.add_sub_cancel, A257285.P567646123062361222.f1, A257285.P567646123062361222.a, A257285.P2550582451569983230.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A257285

/-! ## A257285.P86560819719834649

`Δ[(5+C(2, n+2))^n-4^n]`
-/

namespace A257285.P86560819719834649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((5 + Nat.choose 2 (n + 2)) ^ n : ℤ) - (4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257285.P86560819719834649

namespace A257285

/-- `Δ[(5+C(2, n+2))^n-4^n]` -/
def P86560819719834649.Spec : Prop :=
  ∀ n, P86560819719834649.a n = A257285 n

end A257285

/-! ## A257285.P18325822468453310266

`Δ[abs(or(1, -n)%2-(5^n-4^n))]`
-/

namespace A257285.P18325822468453310266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (Int.lor 1 (-(n : ℤ))) 2 - ((5 ^ n : ℤ) - (4 ^ n : ℤ))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257285.P18325822468453310266

namespace A257285

/-- `Δ[abs(or(1, -n)%2-(5^n-4^n))]` -/
def P18325822468453310266.Spec : Prop :=
  ∀ n, P18325822468453310266.a n = A257285 n

end A257285

/-! ## A257285.P14773668733072925751

`Δ[A005060(n)]`
-/

namespace A257285.P14773668733072925751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257285.P14773668733072925751

namespace A257285

/-- `Δ[A005060(n)]` -/
def P14773668733072925751.Spec : Prop :=
  ∀ n, P14773668733072925751.a n = A257285 n

/-- Found by the tactic `unfold_references`. -/
theorem P14773668733072925751.correct : P14773668733072925751.Spec := by
  intro n
  simp only [A257285, Nat.add_sub_cancel, A257285.P14773668733072925751.f1, A257285.P14773668733072925751.a, A257285.P2550582451569983230.a, A005060, A005060.P7488201636543484447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257285

/-! ## A257285.P5257726094437712459

`Δ[A155626(n)]`
-/

namespace A257285.P5257726094437712459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155626 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257285.P5257726094437712459

namespace A257285

/-- `Δ[A155626(n)]` -/
def P5257726094437712459.Spec : Prop :=
  ∀ n, P5257726094437712459.a n = A257285 n

/-- Found by the tactic `unfold_references`. -/
theorem P5257726094437712459.correct : P5257726094437712459.Spec := by
  intro n
  simp only [A257285, Nat.add_sub_cancel, A257285.P5257726094437712459.f1, A257285.P5257726094437712459.a, A257285.P2550582451569983230.a, A155626, A155626.P15662545217251213159.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257285

/-! ## A257285.P13306281536041802445

`Δ[A000351(n)-4^n]`
-/

namespace A257285.P13306281536041802445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n - (4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257285.P13306281536041802445

namespace A257285

/-- `Δ[A000351(n)-4^n]` -/
def P13306281536041802445.Spec : Prop :=
  ∀ n, P13306281536041802445.a n = A257285 n

/-- Found by the tactic `unfold_references`. -/
theorem P13306281536041802445.correct : P13306281536041802445.Spec := by
  intro n
  simp only [A257285, Nat.add_sub_cancel, A257285.P13306281536041802445.f1, A257285.P13306281536041802445.a, A257285.P2550582451569983230.a, A000351, A000351.P3157381177678935815.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257285

/-! ## A257285.P9011430581953341957

`∑{#}[n+1, C(n+1, #)*A099621(#)]`
-/

namespace A257285.P9011430581953341957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A099621 k

end

end A257285.P9011430581953341957

namespace A257285

/-- `∑{#}[n+1, C(n+1, #)*A099621(#)]` -/
def P9011430581953341957.Spec : Prop :=
  ∀ n, P9011430581953341957.a n = A257285 n

end A257285

/-! ## A257285.P15906861126867957515

`∑[A055842(n+1)-A055841(n+1)]`
-/

namespace A257285.P15906861126867957515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055842 (n + 1) - A055841 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A257285.P15906861126867957515

namespace A257285

/-- `∑[A055842(n+1)-A055841(n+1)]` -/
def P15906861126867957515.Spec : Prop :=
  ∀ n, P15906861126867957515.a n = A257285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15906861126867957515.correct : P15906861126867957515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257285] [A257285.P15906861126867957515.f1, A257285.P15906861126867957515.a, A257285.P2550582451569983230.a] [A055841, A055841.P13781602304579062682.a, A055842, A055842.P7979007620525639741.a]

end A257285

/-!
# A257286: a(n) = 5*6^n - 4*5^n.

The programs for A257286, the canonical program `A257286.P16793242784399166819` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257286 has offset 0).

The definition of A257286 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*6^n-4*5^n` (program `A257286.P16793242784399166819`, by `A257286.P16793242784399166819.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257286.P1127037052458411377

`ogf((1-x)/(1-11x+30x^2))`
-/

namespace A257286.P1127037052458411377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -11, 30] n

end

end A257286.P1127037052458411377

namespace A257286

/-- `ogf((1-x)/(1-11x+30x^2))` -/
def P1127037052458411377.Spec : Prop :=
  ∀ n, P1127037052458411377.a n = A257286 n

/-- Found by the tactic `generating_function`. -/
theorem P1127037052458411377.correct : P1127037052458411377.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257286, Nat.add_sub_cancel, A257286.P1127037052458411377.a, A257286.P16793242784399166819.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A257286

/-! ## A257286.P16793242784399166819

`5*6^n-4*5^n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257286

/-- `5*6^n-4*5^n` -/
def P16793242784399166819.Spec : Prop :=
  ∀ n, P16793242784399166819.a n = A257286 n

theorem P16793242784399166819.correct : P16793242784399166819.Spec := by
  intro n
  simp only [A257286]

end A257286

/-! ## A257286.P11421855286086877254

`11*a(n-1)-30*a(n-2)` with `a(0)=1, a(1)=10`
-/

namespace A257286.P11421855286086877254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  11 * a (n - 1) - 30 * a (n - 2)

end

end A257286.P11421855286086877254

namespace A257286

/-- `11*a(n-1)-30*a(n-2)` -/
def P11421855286086877254.Spec : Prop :=
  ∀ n, P11421855286086877254.a n = A257286 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11421855286086877254.correct : P11421855286086877254.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A257286, Nat.add_sub_cancel, A257286.P11421855286086877254.a, A257286.P16793242784399166819.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A257286, Nat.add_sub_cancel, A257286.P11421855286086877254.a, A257286.P16793242784399166819.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A257286

/-! ## A257286.P8576976466625792365

`lcm(5, a(n-1)+6^(n-1))` with `a(0)=1`
-/

namespace A257286.P8576976466625792365
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm 5 (SequenceMachineLib.roundAway ((a (n - 1) : ℚ) + (6 : ℚ) ^ ((n : ℤ) - 1 : ℤ)))

end

end A257286.P8576976466625792365

namespace A257286

/-- `lcm(5, a(n-1)+6^(n-1))` -/
def P8576976466625792365.Spec : Prop :=
  ∀ n, (P8576976466625792365.a n : ℤ) = A257286 n

end A257286

/-! ## A257286.P14376431257611576265

`Δ[A005062(n)]`
-/

namespace A257286.P14376431257611576265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257286.P14376431257611576265

namespace A257286

/-- `Δ[A005062(n)]` -/
def P14376431257611576265.Spec : Prop :=
  ∀ n, P14376431257611576265.a n = A257286 n

/-- Found by the tactic `unfold_references`. -/
theorem P14376431257611576265.correct : P14376431257611576265.Spec := by
  intro n
  simp only [A257286, Nat.add_sub_cancel, A257286.P14376431257611576265.f1, A257286.P14376431257611576265.a, A257286.P16793242784399166819.a, A005062, A005062.P7032567066321491039.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257286

/-! ## A257286.P192368860603690456

`Δ[A155639(n)]`
-/

namespace A257286.P192368860603690456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155639 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257286.P192368860603690456

namespace A257286

/-- `Δ[A155639(n)]` -/
def P192368860603690456.Spec : Prop :=
  ∀ n, P192368860603690456.a n = A257286 n

/-- Found by the tactic `unfold_references`. -/
theorem P192368860603690456.correct : P192368860603690456.Spec := by
  intro n
  simp only [A257286, Nat.add_sub_cancel, A257286.P192368860603690456.f1, A257286.P192368860603690456.a, A257286.P16793242784399166819.a, A155639, A155639.P2274321945435798070.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257286

/-! ## A257286.P8305067272650421090

`∑{#}[n+1, C(n+1, #)*A099622(#)]`
-/

namespace A257286.P8305067272650421090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A099622 k

end

end A257286.P8305067272650421090

namespace A257286

/-- `∑{#}[n+1, C(n+1, #)*A099622(#)]` -/
def P8305067272650421090.Spec : Prop :=
  ∀ n, P8305067272650421090.a n = A257286 n

end A257286

/-!
# A257287: a(n) = 6*7^n - 5*6^n.

The programs for A257287, the canonical program `A257287.P7437260890676283282` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257287 has offset 0).

The definition of A257287 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*7^n-5*6^n` (program `A257287.P7437260890676283282`, by `A257287.P7437260890676283282.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257287.P16654693793505138916

`ogf((1-x)/(1-13x+42x^2))`
-/

namespace A257287.P16654693793505138916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -13, 42] n

end

end A257287.P16654693793505138916

namespace A257287

/-- `ogf((1-x)/(1-13x+42x^2))` -/
def P16654693793505138916.Spec : Prop :=
  ∀ n, P16654693793505138916.a n = A257287 n

/-- Found by the tactic `generating_function`. -/
theorem P16654693793505138916.correct : P16654693793505138916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257287, Nat.add_sub_cancel, A257287.P16654693793505138916.a, A257287.P7437260890676283282.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A257287

/-! ## A257287.P7437260890676283282

`6*7^n-5*6^n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257287

/-- `6*7^n-5*6^n` -/
def P7437260890676283282.Spec : Prop :=
  ∀ n, P7437260890676283282.a n = A257287 n

theorem P7437260890676283282.correct : P7437260890676283282.Spec := by
  intro n
  simp only [A257287]

end A257287

/-! ## A257287.P2726436989804168945

`13*a(n-1)-42*a(n-2)` with `a(0)=1, a(1)=12`
-/

namespace A257287.P2726436989804168945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  13 * a (n - 1) - 42 * a (n - 2)

end

end A257287.P2726436989804168945

namespace A257287

/-- `13*a(n-1)-42*a(n-2)` -/
def P2726436989804168945.Spec : Prop :=
  ∀ n, P2726436989804168945.a n = A257287 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2726436989804168945.correct : P2726436989804168945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A257287, Nat.add_sub_cancel, A257287.P2726436989804168945.a, A257287.P7437260890676283282.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A257287, Nat.add_sub_cancel, A257287.P2726436989804168945.a, A257287.P7437260890676283282.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A257287

/-! ## A257287.P8647809848437479643

`Δ[A016169(n)]`
-/

namespace A257287.P8647809848437479643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257287.P8647809848437479643

namespace A257287

/-- `Δ[A016169(n)]` -/
def P8647809848437479643.Spec : Prop :=
  ∀ n, P8647809848437479643.a n = A257287 n

/-- Found by the tactic `unfold_references`. -/
theorem P8647809848437479643.correct : P8647809848437479643.Spec := by
  intro n
  simp only [A257287, Nat.add_sub_cancel, A257287.P8647809848437479643.f1, A257287.P8647809848437479643.a, A257287.P7437260890676283282.a, A016169, A016169.P17767092086917867481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257287

/-! ## A257287.P1776609858933945308

`Δ[A155650(n)]`
-/

namespace A257287.P1776609858933945308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155650 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257287.P1776609858933945308

namespace A257287

/-- `Δ[A155650(n)]` -/
def P1776609858933945308.Spec : Prop :=
  ∀ n, P1776609858933945308.a n = A257287 n

/-- Found by the tactic `unfold_references`. -/
theorem P1776609858933945308.correct : P1776609858933945308.Spec := by
  intro n
  simp only [A257287, Nat.add_sub_cancel, A257287.P1776609858933945308.f1, A257287.P1776609858933945308.a, A257287.P7437260890676283282.a, A155650, A155650.P2684719601656214270.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257287

/-! ## A257287.P13406928396337480382

`Δ[abs(6^n-A034491(n))]`
-/

namespace A257287.P13406928396337480382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(6 ^ n : ℤ) - A034491 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257287.P13406928396337480382

namespace A257287

/-- `Δ[abs(6^n-A034491(n))]` -/
def P13406928396337480382.Spec : Prop :=
  ∀ n, P13406928396337480382.a n = A257287 n

end A257287

/-! ## A257287.P2218914273563174137

`Δ[A000420(n)-A000400(n)]`
-/

namespace A257287.P2218914273563174137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n - A000400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257287.P2218914273563174137

namespace A257287

/-- `Δ[A000420(n)-A000400(n)]` -/
def P2218914273563174137.Spec : Prop :=
  ∀ n, P2218914273563174137.a n = A257287 n

/-- Found by the tactic `unfold_references`. -/
theorem P2218914273563174137.correct : P2218914273563174137.Spec := by
  intro n
  simp only [A257287, Nat.add_sub_cancel, A257287.P2218914273563174137.f1, A257287.P2218914273563174137.a, A257287.P7437260890676283282.a, A000400, A000400.P10889281521385558416.a, A000420, A000420.P3695589171832359676.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257287

/-! ## A257287.P13074350056651450936

`Δ[A024076(n)-A024063(n)]`
-/

namespace A257287.P13074350056651450936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024076 n - A024063 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257287.P13074350056651450936

namespace A257287

/-- `Δ[A024076(n)-A024063(n)]` -/
def P13074350056651450936.Spec : Prop :=
  ∀ n, P13074350056651450936.a n = A257287 n

/-- Found by the tactic `unfold_references`. -/
theorem P13074350056651450936.correct : P13074350056651450936.Spec := by
  intro n
  simp only [A257287, Nat.add_sub_cancel, A257287.P13074350056651450936.f1, A257287.P13074350056651450936.a, A257287.P7437260890676283282.a, A024063, A024063.P17550921909940400575.a, A024076, A024076.P9801853497852515405.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257287

/-! ## A257287.P1871986651426607202

`-Δ[A074533(n)-A074534(n)]`
-/

namespace A257287.P1871986651426607202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074533 n - A074534 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A257287.P1871986651426607202

namespace A257287

/-- `-Δ[A074533(n)-A074534(n)]` -/
def P1871986651426607202.Spec : Prop :=
  ∀ n, P1871986651426607202.a n = A257287 n

/-- Found by the tactic `unfold_references`. -/
theorem P1871986651426607202.correct : P1871986651426607202.Spec := by
  intro n
  simp only [A257287, Nat.add_sub_cancel, A257287.P1871986651426607202.f1, A257287.P1871986651426607202.a, A257287.P7437260890676283282.a, A074533, A074533.P12871218139762461628.a, A074534, A074534.P902535221530212066.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257287

/-!
# A257288: a(n) = 7*8^n-6*7^n.

The programs for A257288, the canonical program `A257288.P3201783179135902891` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257288 has offset 0).

The definition of A257288 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*8^n-6*7^n` (program `A257288.P3201783179135902891`, by `A257288.P3201783179135902891.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257288.P14526032223760703013

`ogf((1-x)/(1-15x+56x^2))`
-/

namespace A257288.P14526032223760703013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -15, 56] n

end

end A257288.P14526032223760703013

namespace A257288

/-- `ogf((1-x)/(1-15x+56x^2))` -/
def P14526032223760703013.Spec : Prop :=
  ∀ n, P14526032223760703013.a n = A257288 n

/-- Found by the tactic `generating_function`. -/
theorem P14526032223760703013.correct : P14526032223760703013.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257288, Nat.add_sub_cancel, A257288.P14526032223760703013.a, A257288.P3201783179135902891.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A257288

/-! ## A257288.P3201783179135902891

`7*8^n-6*7^n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257288

/-- `7*8^n-6*7^n` -/
def P3201783179135902891.Spec : Prop :=
  ∀ n, P3201783179135902891.a n = A257288 n

theorem P3201783179135902891.correct : P3201783179135902891.Spec := by
  intro n
  simp only [A257288]

end A257288

/-! ## A257288.P4533313560015386157

`15*a(n-1)-56*a(n-2)` with `a(0)=1, a(1)=14`
-/

namespace A257288.P4533313560015386157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  15 * a (n - 1) - 56 * a (n - 2)

end

end A257288.P4533313560015386157

namespace A257288

/-- `15*a(n-1)-56*a(n-2)` -/
def P4533313560015386157.Spec : Prop :=
  ∀ n, P4533313560015386157.a n = A257288 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4533313560015386157.correct : P4533313560015386157.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A257288, Nat.add_sub_cancel, A257288.P4533313560015386157.a, A257288.P3201783179135902891.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A257288, Nat.add_sub_cancel, A257288.P4533313560015386157.a, A257288.P3201783179135902891.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A257288

/-! ## A257288.P11934836587690471000

`Δ[A016177(n)]`
-/

namespace A257288.P11934836587690471000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016177 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257288.P11934836587690471000

namespace A257288

/-- `Δ[A016177(n)]` -/
def P11934836587690471000.Spec : Prop :=
  ∀ n, P11934836587690471000.a n = A257288 n

/-- Found by the tactic `unfold_references`. -/
theorem P11934836587690471000.correct : P11934836587690471000.Spec := by
  intro n
  simp only [A257288, Nat.add_sub_cancel, A257288.P11934836587690471000.f1, A257288.P11934836587690471000.a, A257288.P3201783179135902891.a, A016177, A016177.P16704984265590064916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257288

/-! ## A257288.P5825113792701586558

`Δ[A155659(n)]`
-/

namespace A257288.P5825113792701586558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155659 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257288.P5825113792701586558

namespace A257288

/-- `Δ[A155659(n)]` -/
def P5825113792701586558.Spec : Prop :=
  ∀ n, P5825113792701586558.a n = A257288 n

/-- Found by the tactic `unfold_references`. -/
theorem P5825113792701586558.correct : P5825113792701586558.Spec := by
  intro n
  simp only [A257288, Nat.add_sub_cancel, A257288.P5825113792701586558.f1, A257288.P5825113792701586558.a, A257288.P3201783179135902891.a, A155659, A155659.P13069452461184344197.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257288

/-! ## A257288.P251463329945445005

`Δ[8^n-A034491(n)]`
-/

namespace A257288.P251463329945445005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ n : ℤ) - A034491 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257288.P251463329945445005

namespace A257288

/-- `Δ[8^n-A034491(n)]` -/
def P251463329945445005.Spec : Prop :=
  ∀ n, P251463329945445005.a n = A257288 n

/-- Found by the tactic `unfold_references`. -/
theorem P251463329945445005.correct : P251463329945445005.Spec := by
  intro n
  simp only [A257288, Nat.add_sub_cancel, A257288.P251463329945445005.f1, A257288.P251463329945445005.a, A257288.P3201783179135902891.a, A034491, A034491.P8360530145105108237.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257288

/-! ## A257288.P3677525677660946316

`Δ[A000079(3*n)-7^n]`
-/

namespace A257288.P3677525677660946316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (3 * n) - (7 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257288.P3677525677660946316

namespace A257288

/-- `Δ[A000079(3*n)-7^n]` -/
def P3677525677660946316.Spec : Prop :=
  ∀ n, P3677525677660946316.a n = A257288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3677525677660946316.correct : P3677525677660946316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257288] [A257288.P3677525677660946316.f1, A257288.P3677525677660946316.a, A257288.P3201783179135902891.a] [A000079, A000079.P10855139691139572931.a]

end A257288

/-! ## A257288.P5667288822130158765

`Δ[A024092(n)-A024079(n)]`
-/

namespace A257288.P5667288822130158765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024092 n - A024079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257288.P5667288822130158765

namespace A257288

/-- `Δ[A024092(n)-A024079(n)]` -/
def P5667288822130158765.Spec : Prop :=
  ∀ n, P5667288822130158765.a n = A257288 n

/-- Found by the tactic `unfold_references`. -/
theorem P5667288822130158765.correct : P5667288822130158765.Spec := by
  intro n
  simp only [A257288, Nat.add_sub_cancel, A257288.P5667288822130158765.f1, A257288.P5667288822130158765.a, A257288.P3201783179135902891.a, A024079, A024079.P4363615963173718157.a, A024092, A024092.P450069344864279862.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257288

/-! ## A257288.P2913987362638634522

`Δ[A074535(n)-A074534(n)]`
-/

namespace A257288.P2913987362638634522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074535 n - A074534 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257288.P2913987362638634522

namespace A257288

/-- `Δ[A074535(n)-A074534(n)]` -/
def P2913987362638634522.Spec : Prop :=
  ∀ n, P2913987362638634522.a n = A257288 n

/-- Found by the tactic `unfold_references`. -/
theorem P2913987362638634522.correct : P2913987362638634522.Spec := by
  intro n
  simp only [A257288, Nat.add_sub_cancel, A257288.P2913987362638634522.f1, A257288.P2913987362638634522.a, A257288.P3201783179135902891.a, A074534, A074534.P902535221530212066.a, A074535, A074535.P639029963041919896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257288

/-! ## A257288.P7866088201811880764

`Δ[A155592(n)-A155590(n)]`
-/

namespace A257288.P7866088201811880764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155592 n - A155590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257288.P7866088201811880764

namespace A257288

/-- `Δ[A155592(n)-A155590(n)]` -/
def P7866088201811880764.Spec : Prop :=
  ∀ n, P7866088201811880764.a n = A257288 n

/-- Found by the tactic `unfold_references`. -/
theorem P7866088201811880764.correct : P7866088201811880764.Spec := by
  intro n
  simp only [A257288, Nat.add_sub_cancel, A257288.P7866088201811880764.f1, A257288.P7866088201811880764.a, A257288.P3201783179135902891.a, A155590, A155590.P9114205197239892315.a, A155592, A155592.P5195456742387795530.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257288

/-!
# A257289: a(n) = 8*9^n - 7*8^n.

The programs for A257289, the canonical program `A257289.P2212882097148905810` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257289 has offset 0).

The definition of A257289 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*9^n-7*8^n` (program `A257289.P2212882097148905810`, by `A257289.P2212882097148905810.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A257289.P4788325722018981585

`ogf((1-x)/(1-17x+72x^2))`
-/

namespace A257289.P4788325722018981585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -17, 72] n

end

end A257289.P4788325722018981585

namespace A257289

/-- `ogf((1-x)/(1-17x+72x^2))` -/
def P4788325722018981585.Spec : Prop :=
  ∀ n, P4788325722018981585.a n = A257289 n

/-- Found by the tactic `generating_function`. -/
theorem P4788325722018981585.correct : P4788325722018981585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A257289, Nat.add_sub_cancel, A257289.P4788325722018981585.a, A257289.P2212882097148905810.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A257289

/-! ## A257289.P2212882097148905810

`8*9^n-7*8^n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257289

/-- `8*9^n-7*8^n` -/
def P2212882097148905810.Spec : Prop :=
  ∀ n, P2212882097148905810.a n = A257289 n

theorem P2212882097148905810.correct : P2212882097148905810.Spec := by
  intro n
  simp only [A257289]

end A257289

/-! ## A257289.P1604448503929318456

`17*a(n-1)-72*a(n-2)` with `a(0)=1, a(1)=16`
-/

namespace A257289.P1604448503929318456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  17 * a (n - 1) - 72 * a (n - 2)

end

end A257289.P1604448503929318456

namespace A257289

/-- `17*a(n-1)-72*a(n-2)` -/
def P1604448503929318456.Spec : Prop :=
  ∀ n, P1604448503929318456.a n = A257289 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1604448503929318456.correct : P1604448503929318456.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A257289, Nat.add_sub_cancel, A257289.P1604448503929318456.a, A257289.P2212882097148905810.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A257289, Nat.add_sub_cancel, A257289.P1604448503929318456.a, A257289.P2212882097148905810.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A257289

/-! ## A257289.P18168417345992335193

`Δ[A016185(n)]`
-/

namespace A257289.P18168417345992335193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257289.P18168417345992335193

namespace A257289

/-- `Δ[A016185(n)]` -/
def P18168417345992335193.Spec : Prop :=
  ∀ n, P18168417345992335193.a n = A257289 n

/-- Found by the tactic `unfold_references`. -/
theorem P18168417345992335193.correct : P18168417345992335193.Spec := by
  intro n
  simp only [A257289, Nat.add_sub_cancel, A257289.P18168417345992335193.f1, A257289.P18168417345992335193.a, A257289.P2212882097148905810.a, A016185, A016185.P15454333231645791196.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257289

/-! ## A257289.P7691010330530532011

`Δ[A155666(n)]`
-/

namespace A257289.P7691010330530532011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155666 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257289.P7691010330530532011

namespace A257289

/-- `Δ[A155666(n)]` -/
def P7691010330530532011.Spec : Prop :=
  ∀ n, P7691010330530532011.a n = A257289 n

/-- Found by the tactic `unfold_references`. -/
theorem P7691010330530532011.correct : P7691010330530532011.Spec := by
  intro n
  simp only [A257289, Nat.add_sub_cancel, A257289.P7691010330530532011.f1, A257289.P7691010330530532011.a, A257289.P2212882097148905810.a, A155666, A155666.P11820455710438439102.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257289

/-! ## A257289.P29519629442501316

`Δ[9^n-A000079(3*n)]`
-/

namespace A257289.P29519629442501316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 ^ n : ℤ) - A000079 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257289.P29519629442501316

namespace A257289

/-- `Δ[9^n-A000079(3*n)]` -/
def P29519629442501316.Spec : Prop :=
  ∀ n, P29519629442501316.a n = A257289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P29519629442501316.correct : P29519629442501316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257289] [A257289.P29519629442501316.f1, A257289.P29519629442501316.a, A257289.P2212882097148905810.a] [A000079, A000079.P10855139691139572931.a]

end A257289

/-! ## A257289.P4764234313198928631

`Δ[9^n-A000225(3*n)]`
-/

namespace A257289.P4764234313198928631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 ^ n : ℤ) - A000225 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257289.P4764234313198928631

namespace A257289

/-- `Δ[9^n-A000225(3*n)]` -/
def P4764234313198928631.Spec : Prop :=
  ∀ n, P4764234313198928631.a n = A257289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4764234313198928631.correct : P4764234313198928631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257289] [A257289.P4764234313198928631.f1, A257289.P4764234313198928631.a, A257289.P2212882097148905810.a] [A000225, A000225.P6535533121115206393.a]

end A257289

/-! ## A257289.P8838266648036618979

`Δ[A074505(n)-A074504(n)]`
-/

namespace A257289.P8838266648036618979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074505 n - A074504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257289.P8838266648036618979

namespace A257289

/-- `Δ[A074505(n)-A074504(n)]` -/
def P8838266648036618979.Spec : Prop :=
  ∀ n, P8838266648036618979.a n = A257289 n

/-- Found by the tactic `unfold_references`. -/
theorem P8838266648036618979.correct : P8838266648036618979.Spec := by
  intro n
  simp only [A257289, Nat.add_sub_cancel, A257289.P8838266648036618979.f1, A257289.P8838266648036618979.a, A257289.P2212882097148905810.a, A074504, A074504.P13616172850196297059.a, A074505, A074505.P17127150442839759814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257289

/-! ## A257289.P10284712217136817045

`abs(Δ[A155655(n)-A155656(n)])`
-/

namespace A257289.P10284712217136817045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155655 n - A155656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A257289.P10284712217136817045

namespace A257289

/-- `abs(Δ[A155655(n)-A155656(n)])` -/
def P10284712217136817045.Spec : Prop :=
  ∀ n, P10284712217136817045.a n = A257289 n

end A257289

/-! ## A257289.P3973708201840556094

`Δ[A062396(n)-A011782(3*n+1)]`
-/

namespace A257289.P3973708201840556094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062396 n - A011782 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A257289.P3973708201840556094

namespace A257289

/-- `Δ[A062396(n)-A011782(3*n+1)]` -/
def P3973708201840556094.Spec : Prop :=
  ∀ n, P3973708201840556094.a n = A257289 n

end A257289

/-!
# A257290: Number of 3-Motzkin paths of length n with no level steps at even level.

The programs for A257290, there is no canonical definition to state claims against.
-/

/-! ## A257290.P2910544334499362230

`A257178(n)%A257178(abs(1-n))`
-/

namespace A257290.P2910544334499362230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257178 n) (A257178 |1 - (n : ℤ)|.toNat)

end

end A257290.P2910544334499362230

/-! ## A257290.P1288161376109616394

`A148360(n)-A351870(A171874(n+2))`
-/

namespace A257290.P1288161376109616394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148360 n - A351870 (A171874 (n + 2)).toNat

end

end A257290.P1288161376109616394

/-! ## A257290.P12857800118646464364

`ceil(sqrt(A323587(n²)))-A000045(n)`
-/

namespace A257290.P12857800118646464364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A323587 (n ^ 2) : ℝ)⌉ - A000045 n

end

end A257290.P12857800118646464364

/-!
# A257291: Number of states in minimal DFA accepting base-2 representation of first n prime numbers.

The programs for A257291, there is no canonical definition to state claims against.
-/

/-! ## A257291.P14586351132710931029

`A056811(A082806(n+1))+4`
-/

namespace A257291.P14586351132710931029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056811 (A082806 (n + 1)).toNat + 4

end

end A257291.P14586351132710931029

/-! ## A257291.P3365358636006668449

`A056811(A157868(n+1))+4`
-/

namespace A257291.P3365358636006668449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056811 (A157868 (n + 1)).toNat + 4

end

end A257291.P3365358636006668449

/-! ## A257291.P4776084562666435217

`A130259(A001970(n))+A130239(n+4)`
-/

namespace A257291.P4776084562666435217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130259 (A001970 n).toNat + A130239 (n + 4)

end

end A257291.P4776084562666435217

/-! ## A257291.P300541054061270845

`A029837(or(A145127(n), A243112(n+3)))`
-/

namespace A257291.P300541054061270845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (Int.lor (A145127 n) (A243112 (n + 3))).toNat

end

end A257291.P300541054061270845

/-!
# A257292: Numbers whose square can be written as the sum of two consecutive nonsquares.

The programs for A257292, the canonical program `A257292.P7420582518654477351` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257292 has offset 1).

The definition of A257292 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257292.P7420582518654477351

`2*comp[∑[A000129(n)]]+1`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A257292

/-- `2*comp[∑[A000129(n)]]+1` -/
def P7420582518654477351.Spec : Prop :=
  ∀ n, (P7420582518654477351.a n : ℤ) = A257292 (n + 1)

theorem P7420582518654477351.correct : P7420582518654477351.Spec := by
  intro n
  simp only [A257292, Nat.add_sub_cancel]

end A257292

/-! ## A257292.P15825462296027623036

`2*(comp[A048739(n)-1]+1)+1`
-/

namespace A257292.P15825462296027623036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048739 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) + 1

end

end A257292.P15825462296027623036

namespace A257292

/-- `2*(comp[A048739(n)-1]+1)+1` -/
def P15825462296027623036.Spec : Prop :=
  ∀ n, (P15825462296027623036.a n : ℤ) = A257292 (n + 1)

end A257292

/-! ## A257292.P12408708523918207027

`record[(2*n+5)%A288215(n+2)]`
-/

namespace A257292.P12408708523918207027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * n + 5 : ℤ) (A288215 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257292.P12408708523918207027

namespace A257292

/-- `record[(2*n+5)%A288215(n+2)]` -/
def P12408708523918207027.Spec : Prop :=
  ∀ n, P12408708523918207027.a n = A257292 (n + 1)

end A257292

/-! ## A257292.P10859729107949569086

`A005408(comp[∑[A000129(n)]])`
-/

namespace A257292.P10859729107949569086
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A257292.P10859729107949569086

namespace A257292

/-- `A005408(comp[∑[A000129(n)]])` -/
def P10859729107949569086.Spec : Prop :=
  ∀ n, P10859729107949569086.a n = A257292 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10859729107949569086.correct : P10859729107949569086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257292] [A257292.P10859729107949569086.f2, A257292.P10859729107949569086.f1, A257292.P10859729107949569086.a, A257292.P7420582518654477351.f2, A257292.P7420582518654477351.f1, A257292.P7420582518654477351.a] [A000129, A000129.P3563729298025900801.a, A005408, A005408.P17437947328870227736.a]

end A257292

/-! ## A257292.P14525750155137505687

`A005843(comp[∑[A000129(n)]])+1`
-/

namespace A257292.P14525750155137505687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) + 1

end

end A257292.P14525750155137505687

namespace A257292

/-- `A005843(comp[∑[A000129(n)]])+1` -/
def P14525750155137505687.Spec : Prop :=
  ∀ n, P14525750155137505687.a n = A257292 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14525750155137505687.correct : P14525750155137505687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A257292] [A257292.P14525750155137505687.f2, A257292.P14525750155137505687.f1, A257292.P14525750155137505687.a, A257292.P7420582518654477351.f2, A257292.P7420582518654477351.f1, A257292.P7420582518654477351.a] [A000129, A000129.P3563729298025900801.a, A005843, A005843.P3167286115683555970.a]

end A257292

/-! ## A257292.P16299653084173509626

`comp[A257282(n+1)]`
-/

namespace A257292.P16299653084173509626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257282 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A257292.P16299653084173509626

namespace A257292

/-- `comp[A257282(n+1)]` -/
def P16299653084173509626.Spec : Prop :=
  ∀ n, (P16299653084173509626.a n : ℤ) = A257292 (n + 1)

end A257292

/-! ## A257292.P14916123599486995376

`A257282(eq[2, Δ[A257282(n+1)]]+1)+1`
-/

namespace A257292.P14916123599486995376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257282 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257282 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) + 1

end

end A257292.P14916123599486995376

namespace A257292

/-- `A257282(eq[2, Δ[A257282(n+1)]]+1)+1` -/
def P14916123599486995376.Spec : Prop :=
  ∀ n, P14916123599486995376.a n = A257292 (n + 1)

end A257292

/-! ## A257292.P15387090218795270408

`A328399(4*comp[∑[A000129(n)]])`
-/

namespace A257292.P15387090218795270408
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (4 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A257292.P15387090218795270408

namespace A257292

/-- `A328399(4*comp[∑[A000129(n)]])` -/
def P15387090218795270408.Spec : Prop :=
  ∀ n, P15387090218795270408.a n = A257292 (n + 1)

end A257292

/-! ## A257292.P7577442737581940852

`A109613(2*comp[∑[A000129(n)]])`
-/

namespace A257292.P7577442737581940852
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A257292.P7577442737581940852

namespace A257292

/-- `A109613(2*comp[∑[A000129(n)]])` -/
def P7577442737581940852.Spec : Prop :=
  ∀ n, P7577442737581940852.a n = A257292 (n + 1)

end A257292

/-! ## A257292.P15132475238299661043

`eq[char[A001333(n)], A226782(n+5)]`
-/

namespace A257292.P15132475238299661043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226782 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A257292.P15132475238299661043

namespace A257292

/-- `eq[char[A001333(n)], A226782(n+5)]` -/
def P15132475238299661043.Spec : Prop :=
  ∀ n, (P15132475238299661043.a n : ℤ) = A257292 (n + 1)

end A257292

/-! ## A257292.P5263425658271607241

`A008611(3*2*comp[∑[A000129(n)]])`
-/

namespace A257292.P5263425658271607241
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n))

end

end A257292.P5263425658271607241

namespace A257292

/-- `A008611(3*2*comp[∑[A000129(n)]])` -/
def P5263425658271607241.Spec : Prop :=
  ∀ n, P5263425658271607241.a n = A257292 (n + 1)

end A257292

/-! ## A257292.P5974769587789626534

`record[A272679(∑[n+2]+1)]`
-/

namespace A257292.P5974769587789626534
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272679 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A257292.P5974769587789626534

namespace A257292

/-- `record[A272679(∑[n+2]+1)]` -/
def P5974769587789626534.Spec : Prop :=
  ∀ n, P5974769587789626534.a n = A257292 (n + 1)

end A257292

/-!
# A257293: Numbers n such that T(n) + T(n+1) + ... + T(n+12) is a square, where T = A000217 (triangular numbers).

The programs for A257293, the canonical program `A257293.P1105148073281513800` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257293 has offset 1).

The definition of A257293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257293.P1105148073281513800

`ogf((3+26x+46x^2+357x^3+260x^4-26x^5-6x^6-7x^7-3x^8)/(1-x-102x^4+102x^5+x^8-x^9))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A257293

/-- `ogf((3+26x+46x^2+357x^3+260x^4-26x^5-6x^6-7x^7-3x^8)/(1-x-102x^4+102x^5+x^8-x^9))` -/
def P1105148073281513800.Spec : Prop :=
  ∀ n, P1105148073281513800.a n = A257293 (n + 1)

theorem P1105148073281513800.correct : P1105148073281513800.Spec := by
  intro n
  simp only [A257293, Nat.add_sub_cancel]

end A257293

/-!
# A257294: The first d decimal digits of the geometric mean of the digits of n, where d is the number of digits of n, without leading zeros.

The programs for A257294, the canonical program `A257294.P9500194499461381062` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257294 has offset 0).

The definition of A257294 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007954, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A257294.P9500194499461381062

`floor(A007954(n)^(1/A055642(n))*10^(A055642(n)-1))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A257294

/-- `floor(A007954(n)^(1/A055642(n))*10^(A055642(n)-1))` -/
def P9500194499461381062.Spec : Prop :=
  ∀ n, P9500194499461381062.a n = A257294 n

theorem P9500194499461381062.correct : P9500194499461381062.Spec := by
  intro n
  simp only [A257294]

end A257294

/-!
# A257295: Arithmetic mean of the digits of n, rounded to the nearest integer.

The programs for A257295, the canonical program `A257295.P17273272147279927714` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257295 has offset 0).

The definition of A257295 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257295.P17273272147279927714

`round(A007953(n)/A055642(n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A257295

/-- `round(A007953(n)/A055642(n))` -/
def P17273272147279927714.Spec : Prop :=
  ∀ n, P17273272147279927714.a n = A257295 n

theorem P17273272147279927714.correct : P17273272147279927714.Spec := by
  intro n
  simp only [A257295]

end A257295

/-! ## A257295.P916244809891553977

`round(∑{digits}[n, #]/dr(∑{digits}[n, 10^#]))`
-/

namespace A257295.P916244809891553977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℚ) / (SequenceMachineLib.digitalRoot ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => 10 ^ x).sum : ℕ) : ℤ) : ℚ))

end

end A257295.P916244809891553977

namespace A257295

/-- `round(∑{digits}[n, #]/dr(∑{digits}[n, 10^#]))` -/
def P916244809891553977.Spec : Prop :=
  ∀ n, P916244809891553977.a n = A257295 n

end A257295

/-! ## A257295.P3934415495524479709

`round(∑{digits}[n, #]/∑{digits}[n, 10^#]%9)`
-/

namespace A257295.P3934415495524479709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℚ) / ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => 10 ^ x).sum % 9 : ℕ) : ℚ))

end

end A257295.P3934415495524479709

namespace A257295

/-- `round(∑{digits}[n, #]/∑{digits}[n, 10^#]%9)` -/
def P3934415495524479709.Spec : Prop :=
  ∀ n, P3934415495524479709.a n = A257295 n

end A257295

/-! ## A257295.P15567071375183487666

`round(A007953(n)/dr(∑{digits}[n, 10^#]))`
-/

namespace A257295.P15567071375183487666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A007953 n : ℚ) / (SequenceMachineLib.digitalRoot ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 10 ^ x).sum : ℕ) : ℤ) : ℚ))

end

end A257295.P15567071375183487666

namespace A257295

/-- `round(A007953(n)/dr(∑{digits}[n, 10^#]))` -/
def P15567071375183487666.Spec : Prop :=
  ∀ n, P15567071375183487666.a n = A257295 n

end A257295

/-! ## A257295.P3601956304058592345

`round(A371383(n)/A371384(n))`
-/

namespace A257295.P3601956304058592345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A371383 n : ℚ) / (A371384 n : ℚ))

end

end A257295.P3601956304058592345

namespace A257295

/-- `round(A371383(n)/A371384(n))` -/
def P3601956304058592345.Spec : Prop :=
  ∀ n, P3601956304058592345.a n = A257295 n

end A257295

/-! ## A257295.P12216330572925732564

`round(log2(A329562(n))/A055642(n))`
-/

namespace A257295.P12216330572925732564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A329562 n : ℝ) / (A055642 n : ℝ))

end

end A257295.P12216330572925732564

namespace A257295

/-- `round(log2(A329562(n))/A055642(n))` -/
def P12216330572925732564.Spec : Prop :=
  ∀ n, P12216330572925732564.a n = A257295 n

end A257295

/-! ## A257295.P14095640023264608971

`round(A007953(n)/dr(A348783(n)))`
-/

namespace A257295.P14095640023264608971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A007953 n : ℚ) / (SequenceMachineLib.digitalRoot (A348783 n) : ℚ))

end

end A257295.P14095640023264608971

namespace A257295

/-- `round(A007953(n)/dr(A348783(n)))` -/
def P14095640023264608971.Spec : Prop :=
  ∀ n, P14095640023264608971.a n = A257295 n

end A257295

/-! ## A257295.P1294171083134033010

`round(A007953(n)/(A337843(n)-n))`
-/

namespace A257295.P1294171083134033010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A007953 n : ℚ) / (A337843 n - (n : ℤ) : ℚ))

end

end A257295.P1294171083134033010

namespace A257295

/-- `round(A007953(n)/(A337843(n)-n))` -/
def P1294171083134033010.Spec : Prop :=
  ∀ n, P1294171083134033010.a n = A257295 n

/-- Found by the tactic `unfold_references`. -/
theorem P1294171083134033010.correct : P1294171083134033010.Spec := by
  intro n
  simp only [A257295, Nat.add_sub_cancel, A257295.P1294171083134033010.a, A257295.P17273272147279927714.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A055642, A055642.P2478179801723442865.a, A337843, A337843.P8962796639510321882.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257295

/-!
# A257296: Arithmetic mean of the digits of n, multiplied by 10^(d-1) and rounded down, where d is the number of digits of n.

The programs for A257296, the canonical program `A257296.P8153982668821683699` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257296 has offset 0).

The definition of A257296 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A257296.P8153982668821683699

`floor(A007953(n)/A055642(n)*10^(A055642(n)-1))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A257296

/-- `floor(A007953(n)/A055642(n)*10^(A055642(n)-1))` -/
def P8153982668821683699.Spec : Prop :=
  ∀ n, P8153982668821683699.a n = A257296 n

theorem P8153982668821683699.correct : P8153982668821683699.Spec := by
  intro n
  simp only [A257296]

end A257296

/-! ## A257296.P10963478067214644531

`A007953(n)*A038566(A260529(n))`
-/

namespace A257296.P10963478067214644531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n * A038566 (A260529 n).toNat

end

end A257296.P10963478067214644531

namespace A257296

/-- `A007953(n)*A038566(A260529(n))` -/
def P10963478067214644531.Spec : Prop :=
  ∀ n, P10963478067214644531.a n = A257296 n

end A257296

/-!
# A257297: a(n) = (initial digit of n) * (n with initial digit removed).

The programs for A257297, the canonical program `A257297.P15634346352009710397` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A257297 has offset 0).

The definition of A257297 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A257297.P15634346352009710397

`A000030(n)*A217657(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A257297

/-- `A000030(n)*A217657(n)` -/
def P15634346352009710397.Spec : Prop :=
  ∀ n, P15634346352009710397.a n = A257297 n

theorem P15634346352009710397.correct : P15634346352009710397.Spec := by
  intro n
  simp only [A257297]

end A257297

/-! ## A257297.P11765711233841410341

`val(A061509(n), 2)*A217657(n)`
-/

namespace A257297.P11765711233841410341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A061509 n).toNat 2 : ℤ) * A217657 n

end

end A257297.P11765711233841410341

namespace A257297

/-- `val(A061509(n), 2)*A217657(n)` -/
def P11765711233841410341.Spec : Prop :=
  ∀ n, P11765711233841410341.a n = A257297 n

end A257297

/-! ## A257297.P6957084103378823274

`A004086(n)%10*A217657(n)`
-/

namespace A257297.P6957084103378823274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004086 n) 10 * A217657 n

end

end A257297.P6957084103378823274

namespace A257297

/-- `A004086(n)%10*A217657(n)` -/
def P6957084103378823274.Spec : Prop :=
  ∀ n, P6957084103378823274.a n = A257297 n

end A257297

/-! ## A257297.P13994740525071311992

`A032762(n)%10*A217657(n)`
-/

namespace A257297.P13994740525071311992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032762 n) 10 * A217657 n

end

end A257297.P13994740525071311992

namespace A257297

/-- `A032762(n)%10*A217657(n)` -/
def P13994740525071311992.Spec : Prop :=
  ∀ n, P13994740525071311992.a n = A257297 n

end A257297

/-! ## A257297.P3211132783190918542

`A056142(n)%10*A217657(n)`
-/

namespace A257297.P3211132783190918542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056142 n) 10 * A217657 n

end

end A257297.P3211132783190918542

namespace A257297

/-- `A056142(n)%10*A217657(n)` -/
def P3211132783190918542.Spec : Prop :=
  ∀ n, P3211132783190918542.a n = A257297 n

end A257297

/-! ## A257297.P12458851354748314435

`A262037(n)%10*A217657(n)`
-/

namespace A257297.P12458851354748314435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A262037 n) 10 * A217657 n

end

end A257297.P12458851354748314435

namespace A257297

/-- `A262037(n)%10*A217657(n)` -/
def P12458851354748314435.Spec : Prop :=
  ∀ n, P12458851354748314435.a n = A257297 n

end A257297

/-! ## A257297.P14941917018225988870

`(A182324(n)-n)*A217657(n)`
-/

namespace A257297.P14941917018225988870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A182324 n - (n : ℤ)) * A217657 n

end

end A257297.P14941917018225988870

namespace A257297

/-- `(A182324(n)-n)*A217657(n)` -/
def P14941917018225988870.Spec : Prop :=
  ∀ n, P14941917018225988870.a n = A257297 n

/-- Found by the tactic `unfold_references`. -/
theorem P14941917018225988870.correct : P14941917018225988870.Spec := by
  intro n
  simp only [A257297, Nat.add_sub_cancel, A257297.P14941917018225988870.a, A257297.P15634346352009710397.a, A000030, A000030.P4990867543733972260.a, A182324, A182324.P68523715600839783.a, A217657, A217657.P11625310080371651420.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A257297

/-! ## A257297.P5341046125660003185

`A010879(A004086(n))*A217657(n)`
-/

namespace A257297.P5341046125660003185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A004086 n).toNat * A217657 n

end

end A257297.P5341046125660003185

namespace A257297

/-- `A010879(A004086(n))*A217657(n)` -/
def P5341046125660003185.Spec : Prop :=
  ∀ n, P5341046125660003185.a n = A257297 n

end A257297

/-! ## A257297.P13586870642123434579

`A007376(A229186(n))*A217657(n)`
-/

namespace A257297.P13586870642123434579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (A229186 n).toNat * A217657 n

end

end A257297.P13586870642123434579

namespace A257297

/-- `A007376(A229186(n))*A217657(n)` -/
def P13586870642123434579.Spec : Prop :=
  ∀ n, P13586870642123434579.a n = A257297 n

end A257297

/-! ## A257297.P9917200121339369810

`A010879(A262037(n))*A217657(n)`
-/

namespace A257297.P9917200121339369810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A262037 n).toNat * A217657 n

end

end A257297.P9917200121339369810

namespace A257297

/-- `A010879(A262037(n))*A217657(n)` -/
def P9917200121339369810.Spec : Prop :=
  ∀ n, P9917200121339369810.a n = A257297 n

end A257297

/-! ## A257297.P13025576226153525927

`A007376(A086044(n)-1)*A217657(n)`
-/

namespace A257297.P13025576226153525927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (A086044 n - 1).toNat * A217657 n

end

end A257297.P13025576226153525927

namespace A257297

/-- `A007376(A086044(n)-1)*A217657(n)` -/
def P13025576226153525927.Spec : Prop :=
  ∀ n, P13025576226153525927.a n = A257297 n

end A257297

/-! ## A257297.P16570854791920885370

`A010879(n-A056965(n))*A217657(n)`
-/

namespace A257297.P16570854791920885370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 ((n : ℤ) - A056965 n).toNat * A217657 n

end

end A257297.P16570854791920885370

namespace A257297

/-- `A010879(n-A056965(n))*A217657(n)` -/
def P16570854791920885370.Spec : Prop :=
  ∀ n, P16570854791920885370.a n = A257297 n

end A257297

/-! ## A257297.P1669914777081987851

`A111707(n%A229890(n))`
-/

namespace A257297.P1669914777081987851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111707 (Int.tmod (n : ℤ) (A229890 n)).toNat

end

end A257297.P1669914777081987851

namespace A257297

/-- `A111707(n%A229890(n))` -/
def P1669914777081987851.Spec : Prop :=
  ∀ n, P1669914777081987851.a n = A257297 n

end A257297

/-! ## A257297.P8521088560985758050

`A169669(n)%A229890(n)`
-/

namespace A257297.P8521088560985758050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A169669 n) (A229890 n)

end

end A257297.P8521088560985758050

namespace A257297

/-- `A169669(n)%A229890(n)` -/
def P8521088560985758050.Spec : Prop :=
  ∀ n, P8521088560985758050.a n = A257297 n

end A257297

/-! ## A257297.P11903672056824274331

`A111707(n)%A271341(n)`
-/

namespace A257297.P11903672056824274331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A111707 n) (A271341 n)

end

end A257297.P11903672056824274331

namespace A257297

/-- `A111707(n)%A271341(n)` -/
def P11903672056824274331.Spec : Prop :=
  ∀ n, P11903672056824274331.a n = A257297 n

end A257297

/-! ## A257297.P3151317703851380222

`A111707(n)%A229889(n)`
-/

namespace A257297.P3151317703851380222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A111707 n) (A229889 n)

end

end A257297.P3151317703851380222

namespace A257297

/-- `A111707(n)%A229889(n)` -/
def P3151317703851380222.Spec : Prop :=
  ∀ n, P3151317703851380222.a n = A257297 n

end A257297

/-! ## A257297.P16297418651864055943

`A169669(n)%A229889(n)`
-/

namespace A257297.P16297418651864055943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A169669 n) (A229889 n)

end

end A257297.P16297418651864055943

namespace A257297

/-- `A169669(n)%A229889(n)` -/
def P16297418651864055943.Spec : Prop :=
  ∀ n, P16297418651864055943.a n = A257297 n

end A257297

