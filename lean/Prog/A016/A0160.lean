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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A016000: Inverse of 1991st cyclotomic polynomial.

The programs for A016000, there is no canonical definition to state claims against.
-/

/-! ## A016000.P9181602000088975896

`round(γ^A326472(n))`
-/

namespace A016000.P9181602000088975896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.eulerMascheroniConstant ^ (A326472 n : ℤ))

end

end A016000.P9181602000088975896

/-! ## A016000.P11323646900273677774

`round(1/(A326466(n)+1))`
-/

namespace A016000.P11323646900273677774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A326466 n + 1 : ℚ))

end

end A016000.P11323646900273677774

/-! ## A016000.P12497216263984352939

`val(n+2, lt[n+1, A106683(n+79)])`
-/

namespace A016000.P12497216263984352939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106683 (n + 79)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 2) (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A016000.P12497216263984352939

/-! ## A016000.P12671344418401641991

`A000081(C(2, A326472(n)))`
-/

namespace A016000.P12671344418401641991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (Nat.choose 2 (A326472 n).toNat)

end

end A016000.P12671344418401641991

/-! ## A016000.P8297848770958501984

`A048766(C(2, A326472(n)))`
-/

namespace A016000.P8297848770958501984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (Nat.choose 2 (A326472 n).toNat)

end

end A016000.P8297848770958501984

/-! ## A016000.P2975297553703073612

`A379071(C(2, A326472(n)))`
-/

namespace A016000.P2975297553703073612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379071 (Nat.choose 2 (A326472 n).toNat)

end

end A016000.P2975297553703073612

/-! ## A016000.P1679431632328833836

`C(A034851(n), A326472(n))`
-/

namespace A016000.P1679431632328833836
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A034851 n).toNat (A326472 n).toNat

end

end A016000.P1679431632328833836

/-! ## A016000.P16898039974281426807

`C(A050447(n), A326472(n)²)`
-/

namespace A016000.P16898039974281426807
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A050447 n).toNat (A326472 n ^ 2).toNat

end

end A016000.P16898039974281426807

/-! ## A016000.P8251131250255034109

`A339579(A014105(n)+1)^A161113(n+1)`
-/

namespace A016000.P8251131250255034109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A339579 (A014105 n + 1).toNat : ℚ) ^ (A161113 (n + 1) : ℤ)

end

end A016000.P8251131250255034109

/-! ## A016000.P11242531921115846481

`C(1+n, ∑[A299321(n+1)])`
-/

namespace A016000.P11242531921115846481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299321 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + n) (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016000.P11242531921115846481

/-! ## A016000.P9827326528182542921

`and(1, A079439(A079415(n+1)))`
-/

namespace A016000.P9827326528182542921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A079439 (A079415 (n + 1)).toNat)

end

end A016000.P9827326528182542921

/-!
# A016001: a(n) = (tau(n^6)+5)/6.

The programs for A016001, the canonical program `A016001.P16954826442227612215` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016001 has offset 1).

The definition of A016001 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016001.P16954826442227612215

`floor(A344329(n+1)/3)/2+1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A016001

/-- `floor(A344329(n+1)/3)/2+1` -/
def P16954826442227612215.Spec : Prop :=
  ∀ n, P16954826442227612215.a n = (A016001 (n + 1) : ℚ)

end A016001

/-! ## A016001.P11323128955576647870

`A052938(floor(A344329(n+1)/3))`
-/

namespace A016001.P11323128955576647870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 ⌊(A344329 (n + 1) : ℚ) / 3⌋.toNat

end

end A016001.P11323128955576647870

namespace A016001

/-- `A052938(floor(A344329(n+1)/3))` -/
def P11323128955576647870.Spec : Prop :=
  ∀ n, P11323128955576647870.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P1619651591051186707

`A117910((A344329(n+1)+1)/2)`
-/

namespace A016001.P1619651591051186707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117910 (SequenceMachineLib.roundAway ((A344329 (n + 1) + 1 : ℚ) / 2)).toNat

end

end A016001.P1619651591051186707

namespace A016001

/-- `A117910((A344329(n+1)+1)/2)` -/
def P1619651591051186707.Spec : Prop :=
  ∀ n, P1619651591051186707.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P6900631164470179554

`A026806(A344329(1+n))`
-/

namespace A016001.P6900631164470179554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026806 (A344329 (1 + n)).toNat

end

end A016001.P6900631164470179554

namespace A016001

/-- `A026806(A344329(1+n))` -/
def P6900631164470179554.Spec : Prop :=
  ∀ n, P6900631164470179554.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P8521380234538919076

`A008615(A344329(n+1)+1)`
-/

namespace A016001.P8521380234538919076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A344329 (n + 1) + 1).toNat

end

end A016001.P8521380234538919076

namespace A016001

/-- `A008615(A344329(n+1)+1)` -/
def P8521380234538919076.Spec : Prop :=
  ∀ n, P8521380234538919076.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P13636969906057440526

`A103221(A344329(n+1)+1)`
-/

namespace A016001.P13636969906057440526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A344329 (n + 1) + 1).toNat

end

end A016001.P13636969906057440526

namespace A016001

/-- `A103221(A344329(n+1)+1)` -/
def P13636969906057440526.Spec : Prop :=
  ∀ n, P13636969906057440526.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P6511593209959619530

`A117910(A344329(n+1)+1)`
-/

namespace A016001.P6511593209959619530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117910 (A344329 (n + 1) + 1).toNat

end

end A016001.P6511593209959619530

namespace A016001

/-- `A117910(A344329(n+1)+1)` -/
def P6511593209959619530.Spec : Prop :=
  ∀ n, P6511593209959619530.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P8524671140334500113

`A130747(A344329(n+1)+1)`
-/

namespace A016001.P8524671140334500113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130747 (A344329 (n + 1) + 1).toNat

end

end A016001.P8524671140334500113

namespace A016001

/-- `A130747(A344329(n+1)+1)` -/
def P8524671140334500113.Spec : Prop :=
  ∀ n, P8524671140334500113.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P15016125683993391901

`A278529(A344329(n+1)+4)`
-/

namespace A016001.P15016125683993391901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278529 (A344329 (n + 1) + 4).toNat

end

end A016001.P15016125683993391901

namespace A016001

/-- `A278529(A344329(n+1)+4)` -/
def P15016125683993391901.Spec : Prop :=
  ∀ n, P15016125683993391901.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P3081689999882141508

`ceil(A048785((n+1)²)/6)`
-/

namespace A016001.P3081689999882141508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A048785 ((n + 1) ^ 2) : ℚ) / 6⌉

end

end A016001.P3081689999882141508

namespace A016001

/-- `ceil(A048785((n+1)²)/6)` -/
def P3081689999882141508.Spec : Prop :=
  ∀ n, P3081689999882141508.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P17532026957042604344

`(A015995((n+1)*(n+1))+1)/2`
-/

namespace A016001.P17532026957042604344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015995 ((n + 1) * (n + 1)) + 1 : ℚ) / 2

end

end A016001.P17532026957042604344

namespace A016001

/-- `(A015995((n+1)*(n+1))+1)/2` -/
def P17532026957042604344.Spec : Prop :=
  ∀ n, P17532026957042604344.a n = (A016001 (n + 1) : ℚ)

end A016001

/-! ## A016001.P13872459986356367073

`A003602(A015995((n+1)²))`
-/

namespace A016001.P13872459986356367073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A015995 ((n + 1) ^ 2)).toNat

end

end A016001.P13872459986356367073

namespace A016001

/-- `A003602(A015995((n+1)²))` -/
def P13872459986356367073.Spec : Prop :=
  ∀ n, P13872459986356367073.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P15245411349798641464

`A140472(A015995(∑[2*n+1]))`
-/

namespace A016001.P15245411349798641464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140472 (A015995 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A016001.P15245411349798641464

namespace A016001

/-- `A140472(A015995(∑[2*n+1]))` -/
def P15245411349798641464.Spec : Prop :=
  ∀ n, P15245411349798641464.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P43747030290775175

`A000463((A048785((n+1)²)+2)/3)`
-/

namespace A016001.P43747030290775175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (SequenceMachineLib.roundAway ((A048785 ((n + 1) ^ 2) + 2 : ℚ) / 3)).toNat

end

end A016001.P43747030290775175

namespace A016001

/-- `A000463((A048785((n+1)²)+2)/3)` -/
def P43747030290775175.Spec : Prop :=
  ∀ n, P43747030290775175.a n = A016001 (n + 1)

end A016001

/-! ## A016001.P16922842197464529578

`A066620((n+1)²)+A018892(n+1)`
-/

namespace A016001.P16922842197464529578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066620 ((n + 1) ^ 2) + A018892 (n + 1)

end

end A016001.P16922842197464529578

namespace A016001

/-- `A066620((n+1)²)+A018892(n+1)` -/
def P16922842197464529578.Spec : Prop :=
  ∀ n, P16922842197464529578.a n = A016001 (n + 1)

end A016001

/-!
# A016002: a(n) = (tau(n^7)+6)/7.

The programs for A016002, the canonical program `A016002.P10244408839077172288` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016002 has offset 1).

The definition of A016002 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016002.P11560780958088172415

`ceil(A343526(1+n)/7)`
-/

namespace A016002.P11560780958088172415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A343526 (1 + n) : ℚ) / 7⌉

end

end A016002.P11560780958088172415

namespace A016002

/-- `ceil(A343526(1+n)/7)` -/
def P11560780958088172415.Spec : Prop :=
  ∀ n, P11560780958088172415.a n = A016002 (n + 1)

end A016002

/-! ## A016002.P10244408839077172288

`ceil(∏{e}[n+1, A016993(#)]/7)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A016002

/-- `ceil(∏{e}[n+1, A016993(#)]/7)` -/
def P10244408839077172288.Spec : Prop :=
  ∀ n, P10244408839077172288.a n = A016002 (n + 1)

theorem P10244408839077172288.correct : P10244408839077172288.Spec := by
  intro n
  simp only [A016002, Nat.add_sub_cancel]

end A016002

/-! ## A016002.P4979197502366363974

`∑{d}[1+n, A340149(A082476(#))]`
-/

namespace A016002.P4979197502366363974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A340149 (A082476 d).toNat

end

end A016002.P4979197502366363974

namespace A016002

/-- `∑{d}[1+n, A340149(A082476(#))]` -/
def P4979197502366363974.Spec : Prop :=
  ∀ n, P4979197502366363974.a n = A016002 (n + 1)

end A016002

/-! ## A016002.P776136398754728810

`A138999(A343526(n+1))`
-/

namespace A016002.P776136398754728810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138999 (A343526 (n + 1)).toNat

end

end A016002.P776136398754728810

namespace A016002

/-- `A138999(A343526(n+1))` -/
def P776136398754728810.Spec : Prop :=
  ∀ n, P776136398754728810.a n = A016002 (n + 1)

end A016002

/-! ## A016002.P9712321389014575392

`A260644(A343526(n+1)+6)`
-/

namespace A016002.P9712321389014575392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260644 (A343526 (n + 1) + 6).toNat

end

end A016002.P9712321389014575392

namespace A016002

/-- `A260644(A343526(n+1)+6)` -/
def P9712321389014575392.Spec : Prop :=
  ∀ n, P9712321389014575392.a n = A016002 (n + 1)

end A016002

/-! ## A016002.P8328380429617265510

`A037474(A016001(n+1)%A280107(n+1))`
-/

namespace A016002.P8328380429617265510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037474 (Int.tmod (A016001 (n + 1)) (A280107 (n + 1))).toNat

end

end A016002.P8328380429617265510

namespace A016002

/-- `A037474(A016001(n+1)%A280107(n+1))` -/
def P8328380429617265510.Spec : Prop :=
  ∀ n, P8328380429617265510.a n = A016002 (n + 1)

end A016002

/-!
# A016003: a(n) = (tau(n^8)+7)/8.

The programs for A016003, the canonical program `A016003.P15596064281964697989` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016003 has offset 1).

The definition of A016003 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016003.P15596064281964697989

`ceil(A344335(1+n)/8)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A016003

/-- `ceil(A344335(1+n)/8)` -/
def P15596064281964697989.Spec : Prop :=
  ∀ n, P15596064281964697989.a n = A016003 (n + 1)

theorem P15596064281964697989.correct : P15596064281964697989.Spec := by
  intro n
  simp only [A016003, Nat.add_sub_cancel]

end A016003

/-! ## A016003.P901840519541262839

`∑{d}[n+1, A007875(#)^3]`
-/

namespace A016003.P901840519541262839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007875 d ^ 3

end

end A016003.P901840519541262839

namespace A016003

/-- `∑{d}[n+1, A007875(#)^3]` -/
def P901840519541262839.Spec : Prop :=
  ∀ n, P901840519541262839.a n = A016003 (n + 1)

end A016003

/-! ## A016003.P651421492600094483

`∑{d}[n+1, 8^A297155(#)]`
-/

namespace A016003.P651421492600094483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (8 : ℚ) ^ (A297155 d : ℤ)

end

end A016003.P651421492600094483

namespace A016003

/-- `∑{d}[n+1, 8^A297155(#)]` -/
def P651421492600094483.Spec : Prop :=
  ∀ n, P651421492600094483.a n = (A016003 (n + 1) : ℚ)

end A016003

/-! ## A016003.P15930648731649157387

`∑{d}[n+1, A032742(A034444(#))^3]`
-/

namespace A016003.P15930648731649157387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A032742 (A034444 d).toNat ^ 3

end

end A016003.P15930648731649157387

namespace A016003

/-- `∑{d}[n+1, A032742(A034444(#))^3]` -/
def P15930648731649157387.Spec : Prop :=
  ∀ n, P15930648731649157387.a n = A016003 (n + 1)

end A016003

/-! ## A016003.P1367452814534535246

`A110656(A344335(n+1))`
-/

namespace A016003.P1367452814534535246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A344335 (n + 1)).toNat

end

end A016003.P1367452814534535246

namespace A016003

/-- `A110656(A344335(n+1))` -/
def P1367452814534535246.Spec : Prop :=
  ∀ n, P1367452814534535246.a n = A016003 (n + 1)

end A016003

/-! ## A016003.P1199382693604967876

`(A015996((n+1)²)+1)/2`
-/

namespace A016003.P1199382693604967876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015996 ((n + 1) ^ 2) + 1 : ℚ) / 2

end

end A016003.P1199382693604967876

namespace A016003

/-- `(A015996((n+1)²)+1)/2` -/
def P1199382693604967876.Spec : Prop :=
  ∀ n, P1199382693604967876.a n = (A016003 (n + 1) : ℚ)

end A016003

/-! ## A016003.P9826201576466084212

`A008619(A015996((n+1)²))`
-/

namespace A016003.P9826201576466084212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A015996 ((n + 1) ^ 2)).toNat

end

end A016003.P9826201576466084212

namespace A016003

/-- `A008619(A015996((n+1)²))` -/
def P9826201576466084212.Spec : Prop :=
  ∀ n, P9826201576466084212.a n = A016003 (n + 1)

end A016003

/-! ## A016003.P2431892749758968624

`A004526(A015996((n+1)²)+1)`
-/

namespace A016003.P2431892749758968624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A015996 ((n + 1) ^ 2) + 1).toNat

end

end A016003.P2431892749758968624

namespace A016003

/-- `A004526(A015996((n+1)²)+1)` -/
def P2431892749758968624.Spec : Prop :=
  ∀ n, P2431892749758968624.a n = A016003 (n + 1)

end A016003

/-!
# A016005: a(n) = (tau(n^9)+8)/9.

The programs for A016005, the canonical program `A016005.P14973226146040033123` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016005 has offset 1).

The definition of A016005 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016005.P14973226146040033123

`ceil(A344336(1+n)/9)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A016005

/-- `ceil(A344336(1+n)/9)` -/
def P14973226146040033123.Spec : Prop :=
  ∀ n, P14973226146040033123.a n = A016005 (n + 1)

theorem P14973226146040033123.correct : P14973226146040033123.Spec := by
  intro n
  simp only [A016005, Nat.add_sub_cancel]

end A016005

/-! ## A016005.P5473225566996355953

`A106610(A344336(1+n)+8)`
-/

namespace A016005.P5473225566996355953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106610 (A344336 (1 + n) + 8).toNat

end

end A016005.P5473225566996355953

namespace A016005

/-- `A106610(A344336(1+n)+8)` -/
def P5473225566996355953.Spec : Prop :=
  ∀ n, P5473225566996355953.a n = A016005 (n + 1)

end A016005

/-! ## A016005.P13976542590047978417

`A194523(A344336(1+n))`
-/

namespace A016005.P13976542590047978417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194523 (A344336 (1 + n)).toNat

end

end A016005.P13976542590047978417

namespace A016005

/-- `A194523(A344336(1+n))` -/
def P13976542590047978417.Spec : Prop :=
  ∀ n, P13976542590047978417.a n = A016005 (n + 1)

end A016005

/-! ## A016005.P17483406046485759369

`A008620(A008620(A344336(n+1))+1)`
-/

namespace A016005.P17483406046485759369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A008620 (A344336 (n + 1)).toNat + 1).toNat

end

end A016005.P17483406046485759369

namespace A016005

/-- `A008620(A008620(A344336(n+1))+1)` -/
def P17483406046485759369.Spec : Prop :=
  ∀ n, P17483406046485759369.a n = A016005 (n + 1)

end A016005

/-! ## A016005.P3480790637770711493

`A002264(A002264(A344336(n+1))+3)`
-/

namespace A016005.P3480790637770711493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A002264 (A344336 (n + 1)).toNat + 3).toNat

end

end A016005.P3480790637770711493

namespace A016005

/-- `A002264(A002264(A344336(n+1))+3)` -/
def P3480790637770711493.Spec : Prop :=
  ∀ n, P3480790637770711493.a n = A016005 (n + 1)

end A016005

/-! ## A016005.P4678180266725406150

`A033183(4*A344336(n+1))`
-/

namespace A016005.P4678180266725406150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (4 * A344336 (n + 1)).toNat

end

end A016005.P4678180266725406150

namespace A016005

/-- `A033183(4*A344336(n+1))` -/
def P4678180266725406150.Spec : Prop :=
  ∀ n, P4678180266725406150.a n = A016005 (n + 1)

end A016005

/-! ## A016005.P18315829730811961878

`A007094(A016002(n+1)%A175735(n+1))`
-/

namespace A016005.P18315829730811961878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 (Int.tmod (A016002 (n + 1)) (A175735 (n + 1))).toNat

end

end A016005.P18315829730811961878

namespace A016005

/-- `A007094(A016002(n+1)%A175735(n+1))` -/
def P18315829730811961878.Spec : Prop :=
  ∀ n, P18315829730811961878.a n = A016005 (n + 1)

end A016005

/-!
# A016006: a(n) = (tau(n^10)+9)/10.

The programs for A016006, the canonical program `A016006.P3429591531998065250` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016006 has offset 1).

The definition of A016006 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016006.P10348490636853887992

`A007094(A016003(n+1)%A072828(n+1))`
-/

namespace A016006.P10348490636853887992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 (Int.tmod (A016003 (n + 1)) (A072828 (n + 1))).toNat

end

end A016006.P10348490636853887992

namespace A016006

/-- `A007094(A016003(n+1)%A072828(n+1))` -/
def P10348490636853887992.Spec : Prop :=
  ∀ n, P10348490636853887992.a n = A016006 (n + 1)

end A016006

/-! ## A016006.P3429591531998065250

`A008619(A015999(A046523(n+1)²))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A016006

/-- `A008619(A015999(A046523(n+1)²))` -/
def P3429591531998065250.Spec : Prop :=
  ∀ n, P3429591531998065250.a n = A016006 (n + 1)

theorem P3429591531998065250.correct : P3429591531998065250.Spec := by
  intro n
  simp only [A016006, Nat.add_sub_cancel]

end A016006

/-! ## A016006.P5778079479601427115

`A008619(A015999((n+1)²))`
-/

namespace A016006.P5778079479601427115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A015999 ((n + 1) ^ 2)).toNat

end

end A016006.P5778079479601427115

namespace A016006

/-- `A008619(A015999((n+1)²))` -/
def P5778079479601427115.Spec : Prop :=
  ∀ n, P5778079479601427115.a n = A016006 (n + 1)

end A016006

/-! ## A016006.P9659198052529011900

`A108377(A015999(n+1))`
-/

namespace A016006.P9659198052529011900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108377 (A015999 (n + 1)).toNat

end

end A016006.P9659198052529011900

namespace A016006

/-- `A108377(A015999(n+1))` -/
def P9659198052529011900.Spec : Prop :=
  ∀ n, P9659198052529011900.a n = A016006 (n + 1)

end A016006

/-!
# A016007: a(n) = (tau(n^11)+10)/11.

The programs for A016007, there is no canonical definition to state claims against.
-/

/-! ## A016007.P17166965455753655666

`A097904(A016003(n+1))`
-/

namespace A016007.P17166965455753655666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097904 (A016003 (n + 1)).toNat

end

end A016007.P17166965455753655666

/-! ## A016007.P16426770456874571450

`A344543(A016005(n+1))`
-/

namespace A016007.P16426770456874571450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344543 (A016005 (n + 1)).toNat

end

end A016007.P16426770456874571450

/-!
# A016008: a(n) = (tau(n^12)+11)/12.

The programs for A016008, the canonical program `A016008.P15707281332845573364` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016008 has offset 1).

The definition of A016008 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016008.P17478564223975393262

`ceil(A016001(A046523(1+n)²)/2)`
-/

namespace A016008.P17478564223975393262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A016001 (A046523 (1 + n) ^ 2).toNat : ℚ) / 2⌉

end

end A016008.P17478564223975393262

namespace A016008

/-- `ceil(A016001(A046523(1+n)²)/2)` -/
def P17478564223975393262.Spec : Prop :=
  ∀ n, P17478564223975393262.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P5410628933893758185

`(A016001(A046523(n+1)²)+1)/2`
-/

namespace A016008.P5410628933893758185
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016001 (A046523 (n + 1) ^ 2).toNat + 1 : ℚ) / 2

end

end A016008.P5410628933893758185

namespace A016008

/-- `(A016001(A046523(n+1)²)+1)/2` -/
def P5410628933893758185.Spec : Prop :=
  ∀ n, P5410628933893758185.a n = (A016008 (n + 1) : ℚ)

end A016008

/-! ## A016008.P14352399168859825541

`A001057(A016001(A046523(n+1)²))`
-/

namespace A016008.P14352399168859825541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A016001 (A046523 (n + 1) ^ 2).toNat).toNat

end

end A016008.P14352399168859825541

namespace A016008

/-- `A001057(A016001(A046523(n+1)²))` -/
def P14352399168859825541.Spec : Prop :=
  ∀ n, P14352399168859825541.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P15068491649415217871

`ceil(A016001(A071364((n+1)²))/2)`
-/

namespace A016008.P15068491649415217871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A016001 (A071364 ((n + 1) ^ 2)).toNat : ℚ) / 2⌉

end

end A016008.P15068491649415217871

namespace A016008

/-- `ceil(A016001(A071364((n+1)²))/2)` -/
def P15068491649415217871.Spec : Prop :=
  ∀ n, P15068491649415217871.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P12376683636747262657

`A000463(A016001(A071364((n+1)²)))`
-/

namespace A016008.P12376683636747262657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A016001 (A071364 ((n + 1) ^ 2)).toNat).toNat

end

end A016008.P12376683636747262657

namespace A016008

/-- `A000463(A016001(A071364((n+1)²)))` -/
def P12376683636747262657.Spec : Prop :=
  ∀ n, P12376683636747262657.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P16838795008776541298

`ceil(A016001(A097272((n+1)²))/2)`
-/

namespace A016008.P16838795008776541298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A016001 (A097272 ((n + 1) ^ 2)).toNat : ℚ) / 2⌉

end

end A016008.P16838795008776541298

namespace A016008

/-- `ceil(A016001(A097272((n+1)²))/2)` -/
def P16838795008776541298.Spec : Prop :=
  ∀ n, P16838795008776541298.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P15164683627359187382

`A008619(A016001(A097272((n+1)²)))`
-/

namespace A016008.P15164683627359187382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A016001 (A097272 ((n + 1) ^ 2)).toNat).toNat

end

end A016008.P15164683627359187382

namespace A016008

/-- `A008619(A016001(A097272((n+1)²)))` -/
def P15164683627359187382.Spec : Prop :=
  ∀ n, P15164683627359187382.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P15707281332845573364

`ceil(A016001((n+1)²)/2)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A016008

/-- `ceil(A016001((n+1)²)/2)` -/
def P15707281332845573364.Spec : Prop :=
  ∀ n, P15707281332845573364.a n = A016008 (n + 1)

theorem P15707281332845573364.correct : P15707281332845573364.Spec := by
  intro n
  simp only [A016008, Nat.add_sub_cancel]

end A016008

/-! ## A016008.P3167618134937717100

`A000463(A016001((n+1)²))`
-/

namespace A016008.P3167618134937717100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A016001 ((n + 1) ^ 2)).toNat

end

end A016008.P3167618134937717100

namespace A016008

/-- `A000463(A016001((n+1)²))` -/
def P3167618134937717100.Spec : Prop :=
  ∀ n, P3167618134937717100.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P5300753595589111666

`(A016001(A046523((n+1)²))+1)/2`
-/

namespace A016008.P5300753595589111666
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016001 (A046523 ((n + 1) ^ 2)).toNat + 1 : ℚ) / 2

end

end A016008.P5300753595589111666

namespace A016008

/-- `(A016001(A046523((n+1)²))+1)/2` -/
def P5300753595589111666.Spec : Prop :=
  ∀ n, P5300753595589111666.a n = (A016008 (n + 1) : ℚ)

end A016008

/-! ## A016008.P13323893433297829291

`(A016001((n+1)²)-1)/A040000(n)+1`
-/

namespace A016008.P13323893433297829291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016001 ((n + 1) ^ 2) - 1 : ℚ) / (A040000 n : ℚ) + 1

end

end A016008.P13323893433297829291

namespace A016008

/-- `(A016001((n+1)²)-1)/A040000(n)+1` -/
def P13323893433297829291.Spec : Prop :=
  ∀ n, P13323893433297829291.a n = (A016008 (n + 1) : ℚ)

end A016008

/-! ## A016008.P14484836338842881178

`A008619(A016001(Δ[A000330(n)]))`
-/

namespace A016008.P14484836338842881178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A016001 (f1 (n + 1) - f1 n).toNat).toNat

end

end A016008.P14484836338842881178

namespace A016008

/-- `A008619(A016001(Δ[A000330(n)]))` -/
def P14484836338842881178.Spec : Prop :=
  ∀ n, P14484836338842881178.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P6343125084186007994

`A003602(A016001(A000027(n+1)²))`
-/

namespace A016008.P6343125084186007994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A016001 (A000027 (n + 1) ^ 2).toNat).toNat

end

end A016008.P6343125084186007994

namespace A016008

/-- `A003602(A016001(A000027(n+1)²))` -/
def P6343125084186007994.Spec : Prop :=
  ∀ n, P6343125084186007994.a n = A016008 (n + 1)

end A016008

/-! ## A016008.P17273230339270160957

`A001057(A016001(A046523((n+1)²)))`
-/

namespace A016008.P17273230339270160957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A016001 (A046523 ((n + 1) ^ 2)).toNat).toNat

end

end A016008.P17273230339270160957

namespace A016008

/-- `A001057(A016001(A046523((n+1)²)))` -/
def P17273230339270160957.Spec : Prop :=
  ∀ n, P17273230339270160957.a n = A016008 (n + 1)

end A016008

/-!
# A016009: a(n) = (tau(n^13)+12)/13.

The programs for A016009, there is no canonical definition to state claims against.
-/

/-! ## A016009.P15516729844749724418

`A272978(A016008(n+1))`
-/

namespace A016009.P15516729844749724418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272978 (A016008 (n + 1)).toNat

end

end A016009.P15516729844749724418

/-! ## A016009.P14567670074895603479

`∑{d}[n+1, A256504(A034444(#)!)]`
-/

namespace A016009.P14567670074895603479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A256504 (Nat.factorial (A034444 d).toNat)

end

end A016009.P14567670074895603479

/-! ## A016009.P8921665794055447789

`A302439(A046523(n+1)^∑{p}[n+1, gcd(n, #)])`
-/

namespace A016009.P8921665794055447789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302439 (A046523 (n + 1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p)).toNat

end

end A016009.P8921665794055447789

/-! ## A016009.P9998014061773191576

`A172270(A016008(n+1)%A015994(3*n+5))`
-/

namespace A016009.P9998014061773191576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172270 (Int.tmod (A016008 (n + 1)) (A015994 (3 * n + 5))).toNat

end

end A016009.P9998014061773191576

/-!
# A016010: Inverse of 2001st cyclotomic polynomial.

The programs for A016010, there is no canonical definition to state claims against.
-/

/-! ## A016010.P7082001361252580835

`A106510(lt[A029178(n), n])`
-/

namespace A016010.P7082001361252580835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029178 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106510 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A016010.P7082001361252580835

/-! ## A016010.P17185032867735843413

`A011646(A250394(n+1))`
-/

namespace A016010.P17185032867735843413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 (A250394 (n + 1)).toNat

end

end A016010.P17185032867735843413

/-!
# A016011: Inverse of 2002nd cyclotomic polynomial.

The programs for A016011, there is no canonical definition to state claims against.
-/

/-! ## A016011.P7623859515666949345

`A015010(n)*A033999(n)`
-/

namespace A016011.P7623859515666949345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015010 n * A033999 n

end

end A016011.P7623859515666949345

/-!
# A016012: a(n) = (tau(n^n)+n-1)/n.

The programs for A016012, the canonical program `A016012.P1395673583011163257` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016012 has offset 1).

The definition of A016012 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016012.P1395673583011163257

`ceil(∏{e}[n+1, #*(n+1)+1]/(n+1))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016012

/-- `ceil(∏{e}[n+1, #*(n+1)+1]/(n+1))` -/
def P1395673583011163257.Spec : Prop :=
  ∀ n, P1395673583011163257.a n = A016012 (n + 1)

theorem P1395673583011163257.correct : P1395673583011163257.Spec := by
  intro n
  simp only [A016012, Nat.add_sub_cancel]

end A016012

/-! ## A016012.P6713899350110892412

`ceil(A062319(n+1)/(n+1))`
-/

namespace A016012.P6713899350110892412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A062319 (n + 1) : ℚ) / (n + 1 : ℚ)⌉

end

end A016012.P6713899350110892412

namespace A016012

/-- `ceil(A062319(n+1)/(n+1))` -/
def P6713899350110892412.Spec : Prop :=
  ∀ n, P6713899350110892412.a n = A016012 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6713899350110892412.correct : P6713899350110892412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016012] [A016012.P6713899350110892412.a, A016012.P1395673583011163257.f1, A016012.P1395673583011163257.a] [A062319, A062319.P17615339707730084541.f1, A062319.P17615339707730084541.a]

end A016012

/-! ## A016012.P15834106845573620089

`∑{d}[1+n, (1+n)^A297155(#)]`
-/

namespace A016012.P15834106845573620089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 + n : ℚ) ^ (A297155 d : ℤ)

end

end A016012.P15834106845573620089

namespace A016012

/-- `∑{d}[1+n, (1+n)^A297155(#)]` -/
def P15834106845573620089.Spec : Prop :=
  ∀ n, P15834106845573620089.a n = (A016012 (n + 1) : ℚ)

end A016012

/-! ## A016012.P7064277385263397275

`(A062319(n+1)+n)/A000027(n+1)`
-/

namespace A016012.P7064277385263397275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062319 (n + 1) + (n : ℤ) : ℚ) / (A000027 (n + 1) : ℚ)

end

end A016012.P7064277385263397275

namespace A016012

/-- `(A062319(n+1)+n)/A000027(n+1)` -/
def P7064277385263397275.Spec : Prop :=
  ∀ n, P7064277385263397275.a n = (A016012 (n + 1) : ℚ)

end A016012

/-! ## A016012.P10639998017466916296

`(A062319(n+1)+n)/A028310(n+1)`
-/

namespace A016012.P10639998017466916296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062319 (n + 1) + (n : ℤ) : ℚ) / (A028310 (n + 1) : ℚ)

end

end A016012.P10639998017466916296

namespace A016012

/-- `(A062319(n+1)+n)/A028310(n+1)` -/
def P10639998017466916296.Spec : Prop :=
  ∀ n, P10639998017466916296.a n = (A016012 (n + 1) : ℚ)

end A016012

/-! ## A016012.P3383169151431476236

`∑{d}[n+1, (n+1)^A002264(A034444(#²))]`
-/

namespace A016012.P3383169151431476236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n + 1 : ℚ) ^ (A002264 (A034444 (d ^ 2)).toNat : ℤ)

end

end A016012.P3383169151431476236

namespace A016012

/-- `∑{d}[n+1, (n+1)^A002264(A034444(#²))]` -/
def P3383169151431476236.Spec : Prop :=
  ∀ n, P3383169151431476236.a n = (A016012 (n + 1) : ℚ)

end A016012

/-!
# A016014: Least k such that 2*n*k + 1 is a prime.

The programs for A016014, there is no canonical definition to state claims against.
-/

/-! ## A016014.P17819074712269539022

`A034693(2*(1+n))`
-/

namespace A016014.P17819074712269539022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034693 (2 * (1 + n))

end

end A016014.P17819074712269539022

/-! ## A016014.P12355080453494376679

`ceil(A070846(n+1)/(2*n+5))`
-/

namespace A016014.P12355080453494376679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A070846 (n + 1) : ℚ) / (2 * n + 5 : ℚ)⌉

end

end A016014.P12355080453494376679

/-! ## A016014.P9071396218779187646

`(A070846(n+1)-1)/A317440(n+1)`
-/

namespace A016014.P9071396218779187646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070846 (n + 1) - 1 : ℚ) / (A317440 (n + 1) : ℚ)

end

end A016014.P9071396218779187646

/-! ## A016014.P10514530770196581017

`A218344(2*n+1-A000720(2*n+1))`
-/

namespace A016014.P10514530770196581017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218344 ((2 * n + 1 : ℤ) - A000720 (2 * n + 1)).toNat

end

end A016014.P10514530770196581017

/-! ## A016014.P6342737133617426937

`round(A034694(2*(n+1))/(2*n+3))`
-/

namespace A016014.P6342737133617426937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A034694 (2 * (n + 1)) : ℚ) / (2 * n + 3 : ℚ))

end

end A016014.P6342737133617426937

/-! ## A016014.P9812555834784380548

`(A086507(2*(n+1))-1)/(2*(n+1))`
-/

namespace A016014.P9812555834784380548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086507 (2 * (n + 1)) - 1 : ℚ) / (2 * (n + 1) : ℚ)

end

end A016014.P9812555834784380548

/-! ## A016014.P6682843219433433615

`(A034694(2*(n+1))-1)/A004277(n+1)`
-/

namespace A016014.P6682843219433433615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034694 (2 * (n + 1)) - 1 : ℚ) / (A004277 (n + 1) : ℚ)

end

end A016014.P6682843219433433615

/-! ## A016014.P2266980072615105136

`(A034694(2*(n+1))-1)/A005843(n+1)`
-/

namespace A016014.P2266980072615105136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034694 (2 * (n + 1)) - 1 : ℚ) / (A005843 (n + 1) : ℚ)

end

end A016014.P2266980072615105136

/-! ## A016014.P12742534951390305199

`A072920(2*(n+1))-A072920(2*n+1)`
-/

namespace A016014.P12742534951390305199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072920 (2 * (n + 1)) - A072920 (2 * n + 1)

end

end A016014.P12742534951390305199

/-! ## A016014.P14106345446488217734

`floor(A034694(2*(n+1))/A151799(2*n+3))`
-/

namespace A016014.P14106345446488217734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A034694 (2 * (n + 1)) : ℚ) / (A151799 (2 * n + 3) : ℚ)⌋

end

end A016014.P14106345446488217734

/-! ## A016014.P17002510958906161462

`(A034694(2*(n+1))-1)/A000027(2*(n+1))`
-/

namespace A016014.P17002510958906161462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034694 (2 * (n + 1)) - 1 : ℚ) / (A000027 (2 * (n + 1)) : ℚ)

end

end A016014.P17002510958906161462

/-! ## A016014.P16812851928353080549

`(A034694(2*(n+1))-1)/A020725(2*n+1)`
-/

namespace A016014.P16812851928353080549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034694 (2 * (n + 1)) - 1 : ℚ) / (A020725 (2 * n + 1) : ℚ)

end

end A016014.P16812851928353080549

/-! ## A016014.P12694880437410077610

`(A034694(A103517(n))-1)/A103517(n)`
-/

namespace A016014.P12694880437410077610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034694 (A103517 n).toNat - 1 : ℚ) / (A103517 n : ℚ)

end

end A016014.P12694880437410077610

/-! ## A016014.P17180095833984094309

`floor(A034694(A061767(2*n+1))/A061767(2*n+1))`
-/

namespace A016014.P17180095833984094309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A034694 (A061767 (2 * n + 1)).toNat : ℚ) / (A061767 (2 * n + 1) : ℚ)⌋

end

end A016014.P17180095833984094309

/-! ## A016014.P2216003291755854385

`A103689(2*(n+1))+A200996(2*(n+1))-A053989(2*(n+1))`
-/

namespace A016014.P2216003291755854385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103689 (2 * (n + 1)) + (A200996 (2 * (n + 1)) - A053989 (2 * (n + 1)))

end

end A016014.P2216003291755854385

/-! ## A016014.P11795514200546436969

`A000010(A034694(2*(n+1)))/A000027(2*(n+1))`
-/

namespace A016014.P11795514200546436969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A034694 (2 * (n + 1))).toNat : ℚ) / (A000027 (2 * (n + 1)) : ℚ)

end

end A016014.P11795514200546436969

/-! ## A016014.P1385455869566747053

`A002616(A070846(n+1))/(n+1)`
-/

namespace A016014.P1385455869566747053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002616 (A070846 (n + 1)).toNat : ℚ) / (n + 1 : ℚ)

end

end A016014.P1385455869566747053

/-! ## A016014.P7444616126527725206

`A028242(A034694(2*(n+1)))/(n+1)`
-/

namespace A016014.P7444616126527725206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028242 (A034694 (2 * (n + 1))).toNat : ℚ) / (n + 1 : ℚ)

end

end A016014.P7444616126527725206

/-!
# A016015: Inverse of 2006th cyclotomic polynomial.

The programs for A016015, there is no canonical definition to state claims against.
-/

/-! ## A016015.P9634392618721294044

`A015012(n)*A033999(n)`
-/

namespace A016015.P9634392618721294044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015012 n * A033999 n

end

end A016015.P9634392618721294044

/-! ## A016015.P16277932423277827871

`A015012(n)*A034947(A005843(n)+1)`
-/

namespace A016015.P16277932423277827871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015012 n * A034947 (A005843 n + 1).toNat

end

end A016015.P16277932423277827871

/-! ## A016015.P9281926252716472085

`A015012(n)*A034947(n²+5)`
-/

namespace A016015.P9281926252716472085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015012 n * A034947 (n ^ 2 + 5)

end

end A016015.P9281926252716472085

/-! ## A016015.P8197719788527125177

`A015012(n)*A115636(A001511(n²+1))`
-/

namespace A016015.P8197719788527125177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015012 n * A115636 (A001511 (n ^ 2 + 1)).toNat

end

end A016015.P8197719788527125177

/-! ## A016015.P6423410533521348942

`A015075(A382019(n))`
-/

namespace A016015.P6423410533521348942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015075 (A382019 n).toNat

end

end A016015.P6423410533521348942

/-! ## A016015.P8600812548890415540

`(-floor(A391241(n+1)/A114391(n+1)))^n`
-/

namespace A016015.P8600812548890415540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-⌊(A391241 (n + 1) : ℚ) / (A114391 (n + 1) : ℚ)⌋) ^ n

end

end A016015.P8600812548890415540

/-! ## A016015.P6176550425224802224

`A352530(n)%A164083(n+1)`
-/

namespace A016015.P6176550425224802224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A352530 n) (A164083 (n + 1))

end

end A016015.P6176550425224802224

/-!
# A016016: Number of iterations of Reverse and Add which lead to a palindrome, or -1 if no palindrome is ever reached.

The programs for A016016, there is no canonical definition to state claims against.
-/

/-! ## A016016.P12743530770511229127

`A030547(A052008(1+n))`
-/

namespace A016016.P12743530770511229127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030547 (A052008 (1 + n)).toNat

end

end A016016.P12743530770511229127

/-! ## A016016.P15908065898502061210

`A033665(A056964(n+1))+1`
-/

namespace A016016.P15908065898502061210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033665 (A056964 (n + 1)).toNat + 1

end

end A016016.P15908065898502061210

/-! ## A016016.P1780563343435059618

`A033665(A004086(n+1)+n+1)+1`
-/

namespace A016016.P1780563343435059618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033665 (A004086 (n + 1) + (n + 1 : ℤ)).toNat + 1

end

end A016016.P1780563343435059618

/-! ## A016016.P3375435453931400804

`A033665(A004186(n+1)+A004185(n+1))+1`
-/

namespace A016016.P3375435453931400804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033665 (A004186 (n + 1) + A004185 (n + 1)).toNat + 1

end

end A016016.P3375435453931400804

/-! ## A016016.P8611943378826577705

`A008619(or(A151909(n), A225538(n)))`
-/

namespace A016016.P8611943378826577705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Int.lor (A151909 n) (A225538 n)).toNat

end

end A016016.P8611943378826577705

/-! ## A016016.P10053657670808620515

`A008619(A032559(A225538(n)))`
-/

namespace A016016.P10053657670808620515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A032559 (A225538 n).toNat).toNat

end

end A016016.P10053657670808620515

/-!
# A016017: Smallest k such that 1/k can be written as a sum of exactly 2 unit fractions in n ways.

The programs for A016017, there is no canonical definition to state claims against.
-/

/-! ## A016017.P17973516066476742582

`sqrt(A061283(n+1))`
-/

namespace A016017.P17973516066476742582
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A061283 (n + 1) : ℝ)

end

end A016017.P17973516066476742582

/-! ## A016017.P8985617324622698459

`ceil(A368041(n)/2)`
-/

namespace A016017.P8985617324622698459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A368041 n : ℚ) / 2⌉

end

end A016017.P8985617324622698459

/-! ## A016017.P9544598957451530229

`sqrt(A005179(2*n+1))`
-/

namespace A016017.P9544598957451530229
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A005179 (2 * n + 1) : ℝ)

end

end A016017.P9544598957451530229

/-! ## A016017.P11108659475450388541

`floor(sqrt(A145344(2*n+1)))`
-/

namespace A016017.P11108659475450388541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A145344 (2 * n + 1))

end

end A016017.P11108659475450388541

/-! ## A016017.P5902828973509531307

`A081532(∑[4*n]+1)`
-/

namespace A016017.P5902828973509531307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081532 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A016017.P5902828973509531307

/-! ## A016017.P3118247243569947205

`sqrt(A081532((2*n+1)*(n+1)))`
-/

namespace A016017.P3118247243569947205
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A081532 ((2 * n + 1) * (n + 1)) : ℝ)

end

end A016017.P3118247243569947205

/-! ## A016017.P2618009551016402567

`sqrt(sqrt(A130279(2*n+1)))`
-/

namespace A016017.P2618009551016402567
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A130279 (2 * n + 1) : ℝ))

end

end A016017.P2618009551016402567

/-! ## A016017.P9879563221404036838

`sqrt(A187941(2*n+1)/2)`
-/

namespace A016017.P9879563221404036838
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A187941 (2 * n + 1) : ℚ) / 2 : ℝ)

end

end A016017.P9879563221404036838

/-!
# A016018: Least k such that (tau(k^3)+2)/3=n.

The programs for A016018, there is no canonical definition to state claims against.
-/

/-! ## A016018.P9661324803870032922

`A275468(2^n)`
-/

namespace A016018.P9661324803870032922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275468 (2 ^ n)

end

end A016018.P9661324803870032922

/-! ## A016018.P11873482306373176993

`A285699(A355391(n+1))`
-/

namespace A016018.P11873482306373176993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285699 (A355391 (n + 1)).toNat

end

end A016018.P11873482306373176993

/-!
# A016019: Inverse of 2010th cyclotomic polynomial.

The programs for A016019, there is no canonical definition to state claims against.
-/

/-! ## A016019.P14825712216255713180

`A015014(n)*A033999(n)`
-/

namespace A016019.P14825712216255713180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015014 n * A033999 n

end

end A016019.P14825712216255713180

/-! ## A016019.P3955806534272451666

`A015014(n)*A034947(A005843(2*n+1))`
-/

namespace A016019.P3955806534272451666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015014 n * A034947 (A005843 (2 * n + 1)).toNat

end

end A016019.P3955806534272451666

/-! ## A016019.P10025747914012734728

`A014579(n)*A014592(A325163(n+2))`
-/

namespace A016019.P10025747914012734728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014579 n * A014592 (A325163 (n + 2)).toNat

end

end A016019.P10025747914012734728

/-! ## A016019.P6364359407297636336

`A014562(A362612(n))*A014579(n)`
-/

namespace A016019.P6364359407297636336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014562 (A362612 n).toNat * A014579 n

end

end A016019.P6364359407297636336

/-! ## A016019.P3558910233327324803

`A014542(A014557(n))*A014579(n)`
-/

namespace A016019.P3558910233327324803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014542 (A014557 n).toNat * A014579 n

end

end A016019.P3558910233327324803

/-! ## A016019.P7018181429712352589

`A014562(A122522(n+1))*A014579(n)`
-/

namespace A016019.P7018181429712352589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014562 (A122522 (n + 1)).toNat * A014579 n

end

end A016019.P7018181429712352589

/-!
# A016020: Least k such that (tau(k^4)+3)/4=n.

The programs for A016020, there is no canonical definition to state claims against.
-/

/-! ## A016020.P10782675899513000941

`fo[A015996(n+1)-1]+1`
-/

namespace A016020.P10782675899513000941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015996 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A016020.P10782675899513000941

/-! ## A016020.P8782409984259273201

`A000010(A001317(n)%A113378(3*n+1))`
-/

namespace A016020.P8782409984259273201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Int.tmod (A001317 n) (A113378 (3 * n + 1))).toNat

end

end A016020.P8782409984259273201

/-! ## A016020.P3746234990222115648

`(2^n)%A000124(A003060(n))`
-/

namespace A016020.P3746234990222115648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 ^ n : ℤ) (A000124 (A003060 n).toNat)

end

end A016020.P3746234990222115648

/-! ## A016020.P15332186796255847627

`A062759(lcm(2^n, A344180(n)))`
-/

namespace A016020.P15332186796255847627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062759 (Int.lcm (2 ^ n : ℤ) (A344180 n))

end

end A016020.P15332186796255847627

/-! ## A016020.P553619903678575338

`A071364(or(3^n, A008290(n)))`
-/

namespace A016020.P553619903678575338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071364 (Int.lor (3 ^ n : ℤ) (A008290 n)).toNat

end

end A016020.P553619903678575338

/-!
# A016021: Number of permutations of {1,2,...,n} in which each element follows its proper divisors.

The programs for A016021, there is no canonical definition to state claims against.
-/

/-! ## A016021.P554097943494114859

`A307730(A346077(∑[n]))`
-/

namespace A016021.P554097943494114859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307730 (A346077 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A016021.P554097943494114859

/-! ## A016021.P10699779171420113607

`A094953(A094934(n)+A063886(n))`
-/

namespace A016021.P10699779171420113607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094953 (A094934 n + A063886 n).toNat

end

end A016021.P10699779171420113607

/-! ## A016021.P17519519666167132563

`A087062(A297834(n)+A001181(n))`
-/

namespace A016021.P17519519666167132563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087062 (A297834 n + A001181 n).toNat

end

end A016021.P17519519666167132563

/-! ## A016021.P3649383676835312959

`A134478(A329976(n)^A289207(n))`
-/

namespace A016021.P3649383676835312959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134478 (SequenceMachineLib.roundAway ((A329976 n : ℚ) ^ (A289207 n : ℤ))).toNat

end

end A016021.P3649383676835312959

/-!
# A016022: Inverse of 2013th cyclotomic polynomial.

The programs for A016022, there is no canonical definition to state claims against.
-/

/-! ## A016022.P2549507878810783325

`A016220(A122079(A122079(n+1))-1)`
-/

namespace A016022.P2549507878810783325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016220 (A122079 (A122079 (n + 1)).toNat - 1).toNat

end

end A016022.P2549507878810783325

/-!
# A016023: Inverse of 2014th cyclotomic polynomial.

The programs for A016023, there is no canonical definition to state claims against.
-/

/-! ## A016023.P6688943043507102287

`A015016(n)*A033999(n)`
-/

namespace A016023.P6688943043507102287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015016 n * A033999 n

end

end A016023.P6688943043507102287

/-! ## A016023.P13285766502348400284

`A015016(n)*A034947(A005843(2*n+1))`
-/

namespace A016023.P13285766502348400284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015016 n * A034947 (A005843 (2 * n + 1)).toNat

end

end A016023.P13285766502348400284

/-! ## A016023.P16668800422149303372

`A016327(lt[A386296(n+2), A055012(3*n+4)])`
-/

namespace A016023.P16668800422149303372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386296 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055012 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016327 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A016023.P16668800422149303372

/-!
# A016025: Least k such that (tau(k^k)+k-1)/k=n.

The programs for A016025, there is no canonical definition to state claims against.
-/

/-! ## A016025.P3286492832915838034

`A357961(A357993(n))%A132753(A225589(n+1))`
-/

namespace A016025.P3286492832915838034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A357961 (A357993 n).toNat) (A132753 (A225589 (n + 1)).toNat)

end

end A016025.P3286492832915838034

/-! ## A016025.P9443285331599795541

`(2^n)%Δ[A153701(n+5)]`
-/

namespace A016025.P9443285331599795541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153701 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 ^ n : ℤ) (f1 (n + 1) - f1 n)

end

end A016025.P9443285331599795541

/-! ## A016025.P7675506488411450992

`A278233((A261494(n)+1)^n)`
-/

namespace A016025.P7675506488411450992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278233 ((A261494 n + 1) ^ n).toNat

end

end A016025.P7675506488411450992

/-!
# A016026: Smallest base relative to which n is palindromic.

The programs for A016026, there is no canonical definition to state claims against.
-/

/-! ## A016026.P9346479036341584147

`gcd(A342809(3*n+5), A349809(n+4))+1`
-/

namespace A016026.P9346479036341584147
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A342809 (3 * n + 5)) (A349809 (n + 4)) + 1

end

end A016026.P9346479036341584147

/-! ## A016026.P12381078734917137502

`A181502(A114320(n))+A053669(n+1)`
-/

namespace A016026.P12381078734917137502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181502 (A114320 n).toNat + A053669 (n + 1)

end

end A016026.P12381078734917137502

/-! ## A016026.P10629520307541397918

`A364830(A097777(n))+A053669(n+1)`
-/

namespace A016026.P10629520307541397918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364830 (A097777 n).toNat + A053669 (n + 1)

end

end A016026.P10629520307541397918

/-! ## A016026.P17021573931252276697

`A184945(A279788(n))+A053669(n+1)`
-/

namespace A016026.P17021573931252276697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184945 (A279788 n).toNat + A053669 (n + 1)

end

end A016026.P17021573931252276697

/-! ## A016026.P16455635029965566495

`A256974(A328221(n))+A053669(n+1)`
-/

namespace A016026.P16455635029965566495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256974 (A328221 n).toNat + A053669 (n + 1)

end

end A016026.P16455635029965566495

/-!
# A016027: Indices of prime Mersenne numbers (A001348).

The programs for A016027, there is no canonical definition to state claims against.
-/

/-! ## A016027.P2000046888708712593

`A000720(A000043(n+1))`
-/

namespace A016027.P2000046888708712593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A000043 (n + 1)).toNat

end

end A016027.P2000046888708712593

/-! ## A016027.P15350793992330572446

`∑[A135701(round(acot(n)+n))]`
-/

namespace A016027.P15350793992330572446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135701 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016027.P15350793992330572446

/-! ## A016027.P12780803145744252694

`A135701(n)+a(n-1)` with `a(0)=1`
-/

namespace A016027.P12780803145744252694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A135701 n + a (n - 1)

end

end A016027.P12780803145744252694

/-! ## A016027.P13955254441620845758

`∑[A135701(round(sqrt(n²+1)))]`
-/

namespace A016027.P13955254441620845758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135701 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016027.P13955254441620845758

/-! ## A016027.P9223957309187849115

`∑[A157890(round(acot(n)+n))+1]`
-/

namespace A016027.P9223957309187849115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157890 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016027.P9223957309187849115

/-!
# A016028: Expansion of (1 - x + x^4) / (1 - x)^3.

The programs for A016028, the canonical program `A016028.P4937296423029911129` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016028 has offset 1).

The definition of A016028 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+x^4)/(1-3x+3x^2-x^3))` (program `A016028.P4937296423029911129`, by `A016028.P4937296423029911129.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016028.P4937296423029911129

`ogf((1-x+x^4)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016028

/-- `ogf((1-x+x^4)/(1-3x+3x^2-x^3))` -/
def P4937296423029911129.Spec : Prop :=
  ∀ n, P4937296423029911129.a n = A016028 (n + 1)

theorem P4937296423029911129.correct : P4937296423029911129.Spec := by
  intro n
  simp only [A016028, Nat.add_sub_cancel]

end A016028

/-! ## A016028.P3210509418615055721

`∑[gcd(2-n, C(2, n))]`
-/

namespace A016028.P3210509418615055721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 - (n : ℤ)) (Nat.choose 2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P3210509418615055721

namespace A016028

/-- `∑[gcd(2-n, C(2, n))]` -/
def P3210509418615055721.Spec : Prop :=
  ∀ n, (P3210509418615055721.a n : ℤ) = A016028 (n + 1)

end A016028

/-! ## A016028.P16268586768620426570

`∑[row(4+∑[n-2])]`
-/

namespace A016028.P16268586768620426570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (4 + ∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P16268586768620426570

namespace A016028

/-- `∑[row(4+∑[n-2])]` -/
def P16268586768620426570.Spec : Prop :=
  ∀ n, (P16268586768620426570.a n : ℤ) = A016028 (n + 1)

end A016028

/-! ## A016028.P10947961763894088531

`∑[abs(2-(C(2, n)+n))]`
-/

namespace A016028.P10947961763894088531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (Nat.choose 2 n + n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P10947961763894088531

namespace A016028

/-- `∑[abs(2-(C(2, n)+n))]` -/
def P10947961763894088531.Spec : Prop :=
  ∀ n, P10947961763894088531.a n = A016028 (n + 1)

end A016028

/-! ## A016028.P15428469980994457109

`∑[abs(or(n-2, C(2, n)))]`
-/

namespace A016028.P15428469980994457109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor ((n : ℤ) - 2) (Nat.choose 2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P15428469980994457109

namespace A016028

/-- `∑[abs(or(n-2, C(2, n)))]` -/
def P15428469980994457109.Spec : Prop :=
  ∀ n, P15428469980994457109.a n = A016028 (n + 1)

end A016028

/-! ## A016028.P16424179525018475649

`∑[C(2, n)+n-2]+2`
-/

namespace A016028.P16424179525018475649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 n : ℤ) + ((n : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A016028.P16424179525018475649

namespace A016028

/-- `∑[C(2, n)+n-2]+2` -/
def P16424179525018475649.Spec : Prop :=
  ∀ n, P16424179525018475649.a n = A016028 (n + 1)

end A016028

/-! ## A016028.P17487712463887032803

`∑[abs(2-(char[2]+n))]-1`
-/

namespace A016028.P17487712463887032803
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (((if ∃ j, f2 j = n then 1 else 0) + n : ℕ) : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A016028.P17487712463887032803

namespace A016028

/-- `∑[abs(2-(char[2]+n))]-1` -/
def P17487712463887032803.Spec : Prop :=
  ∀ n, P17487712463887032803.a n = A016028 (n + 1)

end A016028

/-! ## A016028.P6375323336972815722

`∑[floor(sqrt(a(n-1)*n))]` with `a(0)=1`
-/

namespace A016028.P6375323336972815722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.sqrt (f1 (n - 1) * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P6375323336972815722

namespace A016028

/-- `∑[floor(sqrt(a(n-1)*n))]` -/
def P6375323336972815722.Spec : Prop :=
  ∀ n, (P6375323336972815722.a n : ℤ) = A016028 (n + 1)

end A016028

/-! ## A016028.P8657341378534407492

`∑[(n-2)^ceil(acot(n-3))]`
-/

namespace A016028.P8657341378534407492
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) ^ (⌈SequenceMachineLib.acot ((n : ℤ) - 3 : ℝ)⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P8657341378534407492

namespace A016028

/-- `∑[(n-2)^ceil(acot(n-3))]` -/
def P8657341378534407492.Spec : Prop :=
  ∀ n, P8657341378534407492.a n = (A016028 (n + 1) : ℚ)

end A016028

/-! ## A016028.P4967930418651467440

`∑[floor(n+1-atan(n²)²)]`
-/

namespace A016028.P4967930418651467440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) - Real.arctan (n ^ 2 : ℝ) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P4967930418651467440

namespace A016028

/-- `∑[floor(n+1-atan(n²)²)]` -/
def P4967930418651467440.Spec : Prop :=
  ∀ n, P4967930418651467440.a n = A016028 (n + 1)

end A016028

/-! ## A016028.P5343065452276468692

`∑[n+1-ceil(atan(n²)²)]`
-/

namespace A016028.P5343065452276468692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ⌈Real.arctan (n ^ 2 : ℝ) ^ 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P5343065452276468692

namespace A016028

/-- `∑[n+1-ceil(atan(n²)²)]` -/
def P5343065452276468692.Spec : Prop :=
  ∀ n, P5343065452276468692.a n = A016028 (n + 1)

end A016028

/-! ## A016028.P7312506220425792062

`∑[a(n-1)+1]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A016028.P7312506220425792062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P7312506220425792062

namespace A016028

/-- `∑[a(n-1)+1]` -/
def P7312506220425792062.Spec : Prop :=
  ∀ n, (P7312506220425792062.a n : ℤ) = A016028 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7312506220425792062.correct : P7312506220425792062.Spec := by
  sequence_tactic Tactics.keepers_merged [A016028] [A016028.P7312506220425792062.f1, A016028.P7312506220425792062.a, A016028.P4937296423029911129.a] []

end A016028

/-! ## A016028.P5411468145857293525

`a(n-1)+n-2` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A016028.P5411468145857293525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 1) + (n : ℤ) - 2

end

end A016028.P5411468145857293525

namespace A016028

/-- `a(n-1)+n-2` -/
def P5411468145857293525.Spec : Prop :=
  ∀ n, P5411468145857293525.a n = A016028 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5411468145857293525.correct : P5411468145857293525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016028, Nat.add_sub_cancel, A016028.P5411468145857293525.a, A016028.P4937296423029911129.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016028

/-! ## A016028.P2913621057275122071

`n-(2-a(n-1))` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A016028.P2913621057275122071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  (n : ℤ) - (2 - a (n - 1))

end

end A016028.P2913621057275122071

namespace A016028

/-- `n-(2-a(n-1))` -/
def P2913621057275122071.Spec : Prop :=
  ∀ n, P2913621057275122071.a n = A016028 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2913621057275122071.correct : P2913621057275122071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016028, Nat.add_sub_cancel, A016028.P2913621057275122071.a, A016028.P4937296423029911129.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016028

/-! ## A016028.P7843450298853513317

`∑[gcd(2*n-(n+2), floor((n+3)/(2*n+1)))]`
-/

namespace A016028.P7843450298853513317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((2 * n : ℤ) - (n + 2 : ℤ)) ⌊(n + 3 : ℚ) / (2 * n + 1 : ℚ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P7843450298853513317

namespace A016028

/-- `∑[gcd(2*n-(n+2), floor((n+3)/(2*n+1)))]` -/
def P7843450298853513317.Spec : Prop :=
  ∀ n, (P7843450298853513317.a n : ℤ) = A016028 (n + 1)

end A016028

/-! ## A016028.P10327098108732753961

`∑[A004278(n+1)-n]`
-/

namespace A016028.P10327098108732753961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004278 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016028.P10327098108732753961

namespace A016028

/-- `∑[A004278(n+1)-n]` -/
def P10327098108732753961.Spec : Prop :=
  ∀ n, P10327098108732753961.a n = A016028 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10327098108732753961.correct : P10327098108732753961.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016028, Nat.add_sub_cancel, A016028.P10327098108732753961.f1, A016028.P10327098108732753961.a, A016028.P4937296423029911129.a, A004278, A004278.P8746959300329534085.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 0, 0, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 0, 0, 1] [1, -2, 1] [1] [1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016028

/-! ## A016028.P7051937907435355857

`∪[A152950(n+1), A334822(n+1)]`
-/

namespace A016028.P7051937907435355857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334822 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A016028.P7051937907435355857

namespace A016028

/-- `∪[A152950(n+1), A334822(n+1)]` -/
def P7051937907435355857.Spec : Prop :=
  ∀ n, (P7051937907435355857.a n : ℤ) = A016028 (n + 1)

end A016028

/-! ## A016028.P8791438447083033350

`∪[A152950(n+1), A377273(n+1)]`
-/

namespace A016028.P8791438447083033350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A016028.P8791438447083033350

namespace A016028

/-- `∪[A152950(n+1), A377273(n+1)]` -/
def P8791438447083033350.Spec : Prop :=
  ∀ n, (P8791438447083033350.a n : ℤ) = A016028 (n + 1)

end A016028

/-!
# A016029: a(1) = a(2) = 1, a(2n + 1) = 2*a(2n) and a(2n) = 2*a(2n - 1) + (-1)^n.

The programs for A016029, the canonical program `A016029.P17561948932601970067` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016029 has offset 1).

The definition of A016029 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016029.P15405915399206011208

`ogf((1-x+x^2)/(1-2x+x^2-2x^3))`
-/

namespace A016029.P15405915399206011208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -2, 1, -2] n

end

end A016029.P15405915399206011208

namespace A016029

/-- `ogf((1-x+x^2)/(1-2x+x^2-2x^3))` -/
def P15405915399206011208.Spec : Prop :=
  ∀ n, P15405915399206011208.a n = A016029 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15405915399206011208.correct : P15405915399206011208.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016029, Nat.add_sub_cancel, A016029.P15405915399206011208.a, A016029.P17561948932601970067.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016029

/-! ## A016029.P17561948932601970067

`2*a(n-1)-a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016029

/-- `2*a(n-1)-a(n-2)+2*a(n-3)` -/
def P17561948932601970067.Spec : Prop :=
  ∀ n, P17561948932601970067.a n = A016029 (n + 1)

theorem P17561948932601970067.correct : P17561948932601970067.Spec := by
  intro n
  simp only [A016029, Nat.add_sub_cancel]

end A016029

/-! ## A016029.P17663337313868905280

`round(3*2^n/5)`
-/

namespace A016029.P17663337313868905280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 * 2 ^ n : ℚ) / 5)

end

end A016029.P17663337313868905280

namespace A016029

/-- `round(3*2^n/5)` -/
def P17663337313868905280.Spec : Prop :=
  ∀ n, P17663337313868905280.a n = A016029 (n + 1)

end A016029

/-! ## A016029.P4866953098401024384

`2^(n-2)*3-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A016029.P4866953098401024384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * 3 - a (n - 2)

end

end A016029.P4866953098401024384

namespace A016029

/-- `2^(n-2)*3-a(n-2)` -/
def P4866953098401024384.Spec : Prop :=
  ∀ n, P4866953098401024384.a n = (A016029 (n + 1) : ℚ)

end A016029

/-! ## A016029.P8934658417481193210

`2*a(n-1)-A101455(n)` with `a(0)=1`
-/

namespace A016029.P8934658417481193210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - A101455 n

end

end A016029.P8934658417481193210

namespace A016029

/-- `2*a(n-1)-A101455(n)` -/
def P8934658417481193210.Spec : Prop :=
  ∀ n, P8934658417481193210.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8934658417481193210.correct : P8934658417481193210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P8934658417481193210.a, A016029.P17561948932601970067.a] [A101455, A101455.P5149011412417872844.a]

end A016029

/-! ## A016029.P17565353867763257091

`2*a(n-1)+A056594(n+1)` with `a(0)=1`
-/

namespace A016029.P17565353867763257091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A056594 (n + 1)

end

end A016029.P17565353867763257091

namespace A016029

/-- `2*a(n-1)+A056594(n+1)` -/
def P17565353867763257091.Spec : Prop :=
  ∀ n, P17565353867763257091.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17565353867763257091.correct : P17565353867763257091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P17565353867763257091.a, A016029.P17561948932601970067.a] [A056594, A056594.P16236062631889685808.a]

end A016029

/-! ## A016029.P7617028671169969779

`a(n-1)+A163805(n)+a(n-1)` with `a(0)=1`
-/

namespace A016029.P7617028671169969779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A163805 n + a (n - 1))

end

end A016029.P7617028671169969779

namespace A016029

/-- `a(n-1)+A163805(n)+a(n-1)` -/
def P7617028671169969779.Spec : Prop :=
  ∀ n, P7617028671169969779.a n = A016029 (n + 1)

end A016029

/-! ## A016029.P11534322097369083496

`a(n-1)+a(n-1)-A117569(n)` with `a(0)=1`
-/

namespace A016029.P11534322097369083496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) - A117569 n)

end

end A016029.P11534322097369083496

namespace A016029

/-- `a(n-1)+a(n-1)-A117569(n)` -/
def P11534322097369083496.Spec : Prop :=
  ∀ n, P11534322097369083496.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11534322097369083496.correct : P11534322097369083496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P11534322097369083496.a, A016029.P17561948932601970067.a] [A117569, A117569.P9909763329727119488.a]

end A016029

/-! ## A016029.P16276154446157122039

`A100088(n)-A101455(n)`
-/

namespace A016029.P16276154446157122039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100088 n - A101455 n

end

end A016029.P16276154446157122039

namespace A016029

/-- `A100088(n)-A101455(n)` -/
def P16276154446157122039.Spec : Prop :=
  ∀ n, P16276154446157122039.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16276154446157122039.correct : P16276154446157122039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P16276154446157122039.a, A016029.P17561948932601970067.a] [A100088, A100088.P16898438507576814989.a, A101455, A101455.P5149011412417872844.a]

end A016029

/-! ## A016029.P17896192984962898480

`A100088(n)+A056594(n+1)`
-/

namespace A016029.P17896192984962898480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100088 n + A056594 (n + 1)

end

end A016029.P17896192984962898480

namespace A016029

/-- `A100088(n)+A056594(n+1)` -/
def P17896192984962898480.Spec : Prop :=
  ∀ n, P17896192984962898480.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17896192984962898480.correct : P17896192984962898480.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P17896192984962898480.a, A016029.P17561948932601970067.a] [A056594, A056594.P16236062631889685808.a, A100088, A100088.P16898438507576814989.a]

end A016029

/-! ## A016029.P6704853182625879398

`A001045(n+1)-A181586(n)`
-/

namespace A016029.P6704853182625879398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) - A181586 n

end

end A016029.P6704853182625879398

namespace A016029

/-- `A001045(n+1)-A181586(n)` -/
def P6704853182625879398.Spec : Prop :=
  ∀ n, P6704853182625879398.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6704853182625879398.correct : P6704853182625879398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P6704853182625879398.a, A016029.P17561948932601970067.a] [A001045, A001045.P7867134490160464591.a, A181586, A181586.P18149457714210898442.a]

end A016029

/-! ## A016029.P8113284301281389298

`A181586(n+2)+A001045(n)`
-/

namespace A016029.P8113284301281389298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181586 (n + 2) + A001045 n

end

end A016029.P8113284301281389298

namespace A016029

/-- `A181586(n+2)+A001045(n)` -/
def P8113284301281389298.Spec : Prop :=
  ∀ n, P8113284301281389298.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8113284301281389298.correct : P8113284301281389298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P8113284301281389298.a, A016029.P17561948932601970067.a] [A001045, A001045.P7867134490160464591.a, A181586, A181586.P18149457714210898442.a]

end A016029

/-! ## A016029.P9588383147915881567

`A101455(n+2)+A100088(n)`
-/

namespace A016029.P9588383147915881567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101455 (n + 2) + A100088 n

end

end A016029.P9588383147915881567

namespace A016029

/-- `A101455(n+2)+A100088(n)` -/
def P9588383147915881567.Spec : Prop :=
  ∀ n, P9588383147915881567.a n = A016029 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9588383147915881567.correct : P9588383147915881567.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016029] [A016029.P9588383147915881567.a, A016029.P17561948932601970067.a] [A100088, A100088.P16898438507576814989.a, A101455, A101455.P5149011412417872844.a]

end A016029

/-! ## A016029.P12473021838557497141

`A181586(n+3)+A139800(n)`
-/

namespace A016029.P12473021838557497141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181586 (n + 3) + A139800 n

end

end A016029.P12473021838557497141

namespace A016029

/-- `A181586(n+3)+A139800(n)` -/
def P12473021838557497141.Spec : Prop :=
  ∀ n, P12473021838557497141.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12473021838557497141.correct : P12473021838557497141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P12473021838557497141.a, A016029.P17561948932601970067.a] [A139800, A139800.P11324036949081883395.a, A181586, A181586.P18149457714210898442.a]

end A016029

/-! ## A016029.P13860660151523977187

`A256494(n+3)-A256494(n+1)`
-/

namespace A016029.P13860660151523977187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256494 (n + 3) - A256494 (n + 1)

end

end A016029.P13860660151523977187

namespace A016029

/-- `A256494(n+3)-A256494(n+1)` -/
def P13860660151523977187.Spec : Prop :=
  ∀ n, P13860660151523977187.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13860660151523977187.correct : P13860660151523977187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P13860660151523977187.a, A016029.P17561948932601970067.a] [A256494, A256494.P2666755602686015882.a]

end A016029

/-! ## A016029.P810881560182491784

`A007909(n)+A007910(n)-A100088(n)`
-/

namespace A016029.P810881560182491784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007909 n + (A007910 n - A100088 n)

end

end A016029.P810881560182491784

namespace A016029

/-- `A007909(n)+A007910(n)-A100088(n)` -/
def P810881560182491784.Spec : Prop :=
  ∀ n, P810881560182491784.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P810881560182491784.correct : P810881560182491784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P810881560182491784.a, A016029.P17561948932601970067.a] [A007909, A007909.P9585563749969821699.a, A007910, A007910.P14724443002774358306.a, A100088, A100088.P16898438507576814989.a]

end A016029

/-! ## A016029.P5223675429215558113

`A007679(n+1)+A007909(n)-A190569(n)`
-/

namespace A016029.P5223675429215558113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007679 (n + 1) + (A007909 n - A190569 n)

end

end A016029.P5223675429215558113

namespace A016029

/-- `A007679(n+1)+A007909(n)-A190569(n)` -/
def P5223675429215558113.Spec : Prop :=
  ∀ n, P5223675429215558113.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5223675429215558113.correct : P5223675429215558113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P5223675429215558113.a, A016029.P17561948932601970067.a] [A007679, A007679.P14526759962440073437.a, A007909, A007909.P9585563749969821699.a, A190569, A190569.P11253134245967014220.a]

end A016029

/-! ## A016029.P7458880528334419814

`A115451(n+1)+A115451(n)-A000079(n)`
-/

namespace A016029.P7458880528334419814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115451 (n + 1) + (A115451 n - A000079 n)

end

end A016029.P7458880528334419814

namespace A016029

/-- `A115451(n+1)+A115451(n)-A000079(n)` -/
def P7458880528334419814.Spec : Prop :=
  ∀ n, P7458880528334419814.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7458880528334419814.correct : P7458880528334419814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P7458880528334419814.a, A016029.P17561948932601970067.a] [A000079, A000079.P10855139691139572931.a, A115451, A115451.P1064776782662161810.a]

end A016029

/-! ## A016029.P85066927020170143

`A115451(n+1)+A139800(n)-A115451(n)`
-/

namespace A016029.P85066927020170143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115451 (n + 1) + (A139800 n - A115451 n)

end

end A016029.P85066927020170143

namespace A016029

/-- `A115451(n+1)+A139800(n)-A115451(n)` -/
def P85066927020170143.Spec : Prop :=
  ∀ n, P85066927020170143.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P85066927020170143.correct : P85066927020170143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P85066927020170143.a, A016029.P17561948932601970067.a] [A115451, A115451.P1064776782662161810.a, A139800, A139800.P11324036949081883395.a]

end A016029

/-! ## A016029.P17252766429891645280

`A056594(n+1)+A139763(n)-A181586(n)`
-/

namespace A016029.P17252766429891645280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (n + 1) + (A139763 n - A181586 n)

end

end A016029.P17252766429891645280

namespace A016029

/-- `A056594(n+1)+A139763(n)-A181586(n)` -/
def P17252766429891645280.Spec : Prop :=
  ∀ n, P17252766429891645280.a n = A016029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17252766429891645280.correct : P17252766429891645280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016029] [A016029.P17252766429891645280.a, A016029.P17561948932601970067.a] [A056594, A056594.P16236062631889685808.a, A139763, A139763.P13311849933044043768.a, A181586, A181586.P18149457714210898442.a]

end A016029

/-!
# A016030: Inverse of 2021st cyclotomic polynomial.

The programs for A016030, there is no canonical definition to state claims against.
-/

/-! ## A016030.P3501078635763753282

`or(A010054(A119338(5+n)), A015936(n))`
-/

namespace A016030.P3501078635763753282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010054 (A119338 (5 + n)).toNat) (A015936 n)

end

end A016030.P3501078635763753282

/-! ## A016030.P11447812873734193340

`A015526(n-(∑[A357187(n)]-A357187(n)))`
-/

namespace A016030.P11447812873734193340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357187 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015526 ((n : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j - A357187 n)).toNat

end

end A016030.P11447812873734193340

/-! ## A016030.P9058997333752541394

`A015936(A114539(n))`
-/

namespace A016030.P9058997333752541394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015936 (A114539 n).toNat

end

end A016030.P9058997333752541394

/-! ## A016030.P17939356203018783308

`∑[A240467(A055999(2*(n+1)))]+1`
-/

namespace A016030.P17939356203018783308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240467 (A055999 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A016030.P17939356203018783308

/-! ## A016030.P3474702946565907316

`A015652(and(A015772(n), A351290(n+1)))`
-/

namespace A016030.P3474702946565907316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015652 (Int.land (A015772 n) (A351290 (n + 1))).toNat

end

end A016030.P3474702946565907316

/-! ## A016030.P10489054099752862034

`or(A015936(n), A102460(A273866(n+5)))`
-/

namespace A016030.P10489054099752862034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A015936 n) (A102460 (A273866 (n + 5)).toNat)

end

end A016030.P10489054099752862034

/-! ## A016030.P8265723499111089205

`ceil(A363725(n)/A110331(3*n+4))+1`
-/

namespace A016030.P8265723499111089205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A363725 n : ℚ) / (A110331 (3 * n + 4) : ℚ)⌉ + 1

end

end A016030.P8265723499111089205

/-! ## A016030.P2468062147059391483

`2-A178334(A292673(2*n+1))`
-/

namespace A016030.P2468062147059391483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A178334 (A292673 (2 * n + 1)).toNat

end

end A016030.P2468062147059391483

/-!
# A016031: De Bruijn's sequence: 2^(2^(n-1) - n): number of ways of arranging 2^n bits in circle so all 2^n consecutive strings of length n are distinct.

The programs for A016031, the canonical program `A016031.P3105703537309694969` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016031 has offset 1).

The definition of A016031 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A016031.anchor (n : ℕ) : (A016031 (n + 1) : ℚ) = (2 : ℚ) ^ ((2 ^ n : ℤ) - (n + 1 : ℤ) : ℤ)` in `Proof.A016.A016031`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016031.P3105703537309694969

`2^(2^n-(n+1))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016031

/-- `2^(2^n-(n+1))` -/
def P3105703537309694969.Spec : Prop :=
  ∀ n, P3105703537309694969.a n = (A016031 (n + 1) : ℚ)

end A016031

/-! ## A016031.P7249689835471198215

`∏[2*a(n-1)²]` with `a(0)=1, a(1)=1`
-/

namespace A016031.P7249689835471198215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016031.P7249689835471198215

namespace A016031

/-- `∏[2*a(n-1)²]` -/
def P7249689835471198215.Spec : Prop :=
  ∀ n, (P7249689835471198215.a n : ℤ) = A016031 (n + 1)

end A016031

/-! ## A016031.P6417679770161460962

`∏[∏[a(n-1)²]]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A016031.P6417679770161460962
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f2 =>
  f2 (n - 1) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016031.P6417679770161460962

namespace A016031

/-- `∏[∏[a(n-1)²]]` -/
def P6417679770161460962.Spec : Prop :=
  ∀ n, (P6417679770161460962.a n : ℤ) = A016031 (n + 1)

end A016031

/-! ## A016031.P15548320084704819384

`ceil(2^xor(n, 2^n-1))`
-/

namespace A016031.P15548320084704819384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ (Int.xor (n : ℤ) ((2 ^ n : ℤ) - 1) : ℤ)⌉

end

end A016031.P15548320084704819384

namespace A016031

/-- `ceil(2^xor(n, 2^n-1))` -/
def P15548320084704819384.Spec : Prop :=
  ∀ n, P15548320084704819384.a n = A016031 (n + 1)

end A016031

/-! ## A016031.P18077563957112792422

`a(n-1)*2^(n-1)*a(n-1)` with `a(0)=1`
-/

namespace A016031.P18077563957112792422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * a (n - 1)

end

end A016031.P18077563957112792422

namespace A016031

/-- `a(n-1)*2^(n-1)*a(n-1)` -/
def P18077563957112792422.Spec : Prop :=
  ∀ n, P18077563957112792422.a n = (A016031 (n + 1) : ℚ)

end A016031

/-!
# A016032: Least positive integer that is the sum of two squares of positive integers in exactly n ways.

The programs for A016032, there is no canonical definition to state claims against.
-/

/-! ## A016032.P6086904177751912995

`min(A328151(2*n+1), A328151(2*(n+1)))`
-/

namespace A016032.P6086904177751912995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A328151 (2 * n + 1)) (A328151 (2 * (n + 1)))

end

end A016032.P6086904177751912995

/-!
# A016033: Inverse of 2024th cyclotomic polynomial.

The programs for A016033, there is no canonical definition to state claims against.
-/

/-! ## A016033.P2024479643259675503

`A015021(A047229(n+1)-n)`
-/

namespace A016033.P2024479643259675503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015021 (A047229 (n + 1) - (n : ℤ)).toNat

end

end A016033.P2024479643259675503

/-! ## A016033.P5523479570667616496

`A015021(lcm(2, n)/2)`
-/

namespace A016033.P5523479570667616496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015021 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

end

end A016033.P5523479570667616496

/-!
# A016034: Numbers having n self generators (not necessarily primitive).

The programs for A016034, there is no canonical definition to state claims against.
-/

/-! ## A016034.P7258692349038153399

`A004207(∑[a(n-1)-(1-a(n-1))]+1)` with `a(0)=0, a(1)=1, a(2)=12, a(3)=1, a(4)=1, a(5)=1, a(6)=2`
-/

namespace A016034.P7258692349038153399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 12, 1, 1, 1, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004207 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A016034.P7258692349038153399

/-!
# A016035: a(n) = Sum_{j|n, 1 < j < n} phi(j). Also a(n) = n - phi(n) - 1 for n > 1.

The programs for A016035, the canonical program `A016035.P2093318257914128569` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016035 has offset 1).

The definition of A016035 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016035.P2093318257914128569

`n-((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])%(n+1)`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016035

/-- `n-((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])%(n+1)` -/
def P2093318257914128569.Spec : Prop :=
  ∀ n, P2093318257914128569.a n = A016035 (n + 1)

theorem P2093318257914128569.correct : P2093318257914128569.Spec := by
  intro n
  simp only [A016035, Nat.add_sub_cancel]

end A016035

/-! ## A016035.P17305288386479436042

`A219428(abs(1-n)+2)`
-/

namespace A016035.P17305288386479436042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (|1 - (n : ℤ)| + 2).toNat

end

end A016035.P17305288386479436042

namespace A016035

/-- `A219428(abs(1-n)+2)` -/
def P17305288386479436042.Spec : Prop :=
  ∀ n, P17305288386479436042.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P2969147147411454070

`row(C(A051953(1+n), 2))`
-/

namespace A016035.P2969147147411454070
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A051953 (1 + n)).toNat 2)

end

end A016035.P2969147147411454070

namespace A016035

/-- `row(C(A051953(1+n), 2))` -/
def P2969147147411454070.Spec : Prop :=
  ∀ n, (P2969147147411454070.a n : ℤ) = A016035 (n + 1)

end A016035

/-! ## A016035.P3868727409918660098

`n-col(A286160(n+1))`
-/

namespace A016035.P3868727409918660098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.triCol (A286160 (n + 1)).toNat : ℤ)

end

end A016035.P3868727409918660098

namespace A016035

/-- `n-col(A286160(n+1))` -/
def P3868727409918660098.Spec : Prop :=
  ∀ n, P3868727409918660098.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P9195856610856036788

`A219428(n+1)%(n+1)`
-/

namespace A016035.P9195856610856036788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A219428 (n + 1)) (n + 1 : ℤ)

end

end A016035.P9195856610856036788

namespace A016035

/-- `A219428(n+1)%(n+1)` -/
def P9195856610856036788.Spec : Prop :=
  ∀ n, P9195856610856036788.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P18349267628587513299

`floor(A053650(n+1)/(n+2))`
-/

namespace A016035.P18349267628587513299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A053650 (n + 1) : ℚ) / (n + 2 : ℚ)⌋

end

end A016035.P18349267628587513299

namespace A016035

/-- `floor(A053650(n+1)/(n+2))` -/
def P18349267628587513299.Spec : Prop :=
  ∀ n, P18349267628587513299.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P13120757381629054644

`A051953(ceil(sqrt(n²+4)))-1`
-/

namespace A016035.P13120757381629054644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 ⌈Real.sqrt (n ^ 2 + 4 : ℝ)⌉.toNat - 1

end

end A016035.P13120757381629054644

namespace A016035

/-- `A051953(ceil(sqrt(n²+4)))-1` -/
def P13120757381629054644.Spec : Prop :=
  ∀ n, P13120757381629054644.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P7645561867821878131

`2/(n+1)*A308473(n+1)`
-/

namespace A016035.P7645561867821878131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) * (A308473 (n + 1) : ℚ)

end

end A016035.P7645561867821878131

namespace A016035

/-- `2/(n+1)*A308473(n+1)` -/
def P7645561867821878131.Spec : Prop :=
  ∀ n, P7645561867821878131.a n = (A016035 (n + 1) : ℚ)

end A016035

/-! ## A016035.P1458896559638686741

`n-A000010(n+1)%(n+1)`
-/

namespace A016035.P1458896559638686741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (A000010 (n + 1)) (n + 1 : ℤ)

end

end A016035.P1458896559638686741

namespace A016035

/-- `n-A000010(n+1)%(n+1)` -/
def P1458896559638686741.Spec : Prop :=
  ∀ n, P1458896559638686741.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P9179544926520193741

`Δ[a(n-1)-A000010(n)]+n` with `a(0)=0, a(1)=0`
-/

namespace A016035.P9179544926520193741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) - A000010 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A016035.P9179544926520193741

namespace A016035

/-- `Δ[a(n-1)-A000010(n)]+n` -/
def P9179544926520193741.Spec : Prop :=
  ∀ n, P9179544926520193741.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P16404647221732987631

`n-A000010(C(a(n-1), n)+n+1)` with `a(0)=0`
-/

namespace A016035.P16404647221732987631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - A000010 (Nat.choose (a (n - 1)).toNat n + (n + 1))

end

end A016035.P16404647221732987631

namespace A016035

/-- `n-A000010(C(a(n-1), n)+n+1)` -/
def P16404647221732987631.Spec : Prop :=
  ∀ n, P16404647221732987631.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P461680549343268245

`n-A000010(gcd(n+1, (n+1)*a(n-1)))` with `a(0)=0`
-/

namespace A016035.P461680549343268245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - A000010 (Int.gcd (n + 1 : ℤ) ((n + 1 : ℤ) * a (n - 1)))

end

end A016035.P461680549343268245

namespace A016035

/-- `n-A000010(gcd(n+1, (n+1)*a(n-1)))` -/
def P461680549343268245.Spec : Prop :=
  ∀ n, P461680549343268245.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P18116015763562076281

`A289207(A062830(n+1))`
-/

namespace A016035.P18116015763562076281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A062830 (n + 1)).toNat

end

end A016035.P18116015763562076281

namespace A016035

/-- `A289207(A062830(n+1))` -/
def P18116015763562076281.Spec : Prop :=
  ∀ n, P18116015763562076281.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P13351375577973108503

`A028310(n)-Δ[A005728(n)]`
-/

namespace A016035.P13351375577973108503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (f1 (n + 1) - f1 n)

end

end A016035.P13351375577973108503

namespace A016035

/-- `A028310(n)-Δ[A005728(n)]` -/
def P13351375577973108503.Spec : Prop :=
  ∀ n, P13351375577973108503.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P15667880809316188055

`A057428(n)+A051953(n+1)`
-/

namespace A016035.P15667880809316188055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A051953 (n + 1)

end

end A016035.P15667880809316188055

namespace A016035

/-- `A057428(n)+A051953(n+1)` -/
def P15667880809316188055.Spec : Prop :=
  ∀ n, P15667880809316188055.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P9910705106626685689

`A219428(n+1)+A000007(n)`
-/

namespace A016035.P9910705106626685689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 1) + A000007 n

end

end A016035.P9910705106626685689

namespace A016035

/-- `A219428(n+1)+A000007(n)` -/
def P9910705106626685689.Spec : Prop :=
  ∀ n, P9910705106626685689.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P11682549337130095287

`A028310(n)-A000010(n+1)`
-/

namespace A016035.P11682549337130095287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - A000010 (n + 1)

end

end A016035.P11682549337130095287

namespace A016035

/-- `A028310(n)-A000010(n+1)` -/
def P11682549337130095287.Spec : Prop :=
  ∀ n, P11682549337130095287.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P16428399203451043122

`A057427(n)*A219428(n+1)`
-/

namespace A016035.P16428399203451043122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A219428 (n + 1)

end

end A016035.P16428399203451043122

namespace A016035

/-- `A057427(n)*A219428(n+1)` -/
def P16428399203451043122.Spec : Prop :=
  ∀ n, P16428399203451043122.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P7017778005539375649

`A157928(n)*A219428(n+1)`
-/

namespace A016035.P7017778005539375649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n * A219428 (n + 1)

end

end A016035.P7017778005539375649

namespace A016035

/-- `A157928(n)*A219428(n+1)` -/
def P7017778005539375649.Spec : Prop :=
  ∀ n, P7017778005539375649.a n = A016035 (n + 1)

end A016035

/-! ## A016035.P2620222606571837820

`A219428(n+1)*A294619(n)`
-/

namespace A016035.P2620222606571837820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 1) * A294619 n

end

end A016035.P2620222606571837820

namespace A016035

/-- `A219428(n+1)*A294619(n)` -/
def P2620222606571837820.Spec : Prop :=
  ∀ n, P2620222606571837820.a n = A016035 (n + 1)

end A016035

/-!
# A016036: Row sums of triangle A000369.

The programs for A016036, there is no canonical definition to state claims against.
-/

/-! ## A016036.P2002687233006720488

`∑[record[A055945(A260878(n))]]`
-/

namespace A016036.P2002687233006720488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055945 (A260878 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016036.P2002687233006720488

/-!
# A016038: Strictly non-palindromic numbers: n is not palindromic in any base b with 2 <= b <= n-2.

The programs for A016038, there is no canonical definition to state claims against.
-/

/-! ## A016038.P12360340178548654394

`record[n*(2-A000010(A135551(n)+1))]`
-/

namespace A016038.P12360340178548654394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (2 - A000010 (A135551 n + 1).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016038.P12360340178548654394

/-! ## A016038.P10222756436891307847

`record[n/A006788(2*A135551(n)+1)]`
-/

namespace A016038.P10222756436891307847
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A006788 (2 * A135551 n + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016038.P10222756436891307847

/-! ## A016038.P14270678936795598

`record[n*A000007(A135551(A135551(n)²))]`
-/

namespace A016038.P14270678936795598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000007 (A135551 (A135551 n ^ 2).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016038.P14270678936795598

/-! ## A016038.P17575767882262254385

`lt[A135551(n), 2]`
-/

namespace A016038.P17575767882262254385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135551 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A016038.P17575767882262254385

/-! ## A016038.P7237754555187097532

`eq[0, A135551(A135551(n)²)]`
-/

namespace A016038.P7237754555187097532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135551 (A135551 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A016038.P7237754555187097532

/-! ## A016038.P5351890655522630424

`eq[1, A094497(A135551(n)+1)]`
-/

namespace A016038.P5351890655522630424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094497 (A135551 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A016038.P5351890655522630424

/-! ## A016038.P2079833675367961927

`eq[1, A094497(2*A135551(n))]`
-/

namespace A016038.P2079833675367961927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094497 (2 * A135551 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A016038.P2079833675367961927

/-! ## A016038.P3776724326601857496

`eq[0, A135549(n)]`
-/

namespace A016038.P3776724326601857496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135549 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A016038.P3776724326601857496

/-! ## A016038.P3917536499759195953

`lt[∑{d}[n, A135549(#)], 1]`
-/

namespace A016038.P3917536499759195953
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A135549 d

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A016038.P3917536499759195953

/-! ## A016038.P15107518557453250221

`lt[A008742(A135549(n)+1), 1]`
-/

namespace A016038.P15107518557453250221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008742 (A135549 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A016038.P15107518557453250221

/-! ## A016038.P15814278894635450277

`lt[A000040(A135549(n)+1), 3]`
-/

namespace A016038.P15814278894635450277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A135549 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A016038.P15814278894635450277

/-! ## A016038.P7192015668893360083

`lt[A000009(n)*A135549(n), 1]`
-/

namespace A016038.P7192015668893360083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A135549 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A016038.P7192015668893360083

/-! ## A016038.P13328281310434488536

`lt[A135549(n), 1/A016969(n)]`
-/

namespace A016038.P13328281310434488536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135549 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A016969 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A016038.P13328281310434488536

/-! ## A016038.P6080976249068218988

`lt[A135549(n)^A010693(n), 1]`
-/

namespace A016038.P6080976249068218988
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135549 n : ℚ) ^ (A010693 n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A016038.P6080976249068218988

/-! ## A016038.P4489109735858772129

`lt[A001747(A135549(n)+1)-1, 3]`
-/

namespace A016038.P4489109735858772129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (A135549 n + 1).toNat - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A016038.P4489109735858772129

/-! ## A016038.P537550810702502748

`lt[A040976(A135549(n)+1)+2, 3]`
-/

namespace A016038.P537550810702502748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (A135549 n + 1).toNat + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A016038.P537550810702502748

/-! ## A016038.P12539604796770796322

`record[n/A008578(A135549(n)²+1)²]`
-/

namespace A016038.P12539604796770796322
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A008578 (A135549 n ^ 2 + 1).toNat ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016038.P12539604796770796322

/-! ## A016038.P4778252175638016594

`lt[A135549(n), A160357(n+1)^(n-1)]`
-/

namespace A016038.P4778252175638016594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135549 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160357 (n + 1) : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A016038.P4778252175638016594

/-! ## A016038.P14091049788889264074

`lt[(C(A135549(n)+3, 3)-3)*4*n, A318984(n)]`
-/

namespace A016038.P14091049788889264074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (A135549 n + 3).toNat 3 : ℤ) - 3) * (4 * n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318984 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A016038.P14091049788889264074

/-!
# A016039: Inverse of 2030th cyclotomic polynomial.

The programs for A016039, there is no canonical definition to state claims against.
-/

/-! ## A016039.P6969217117652498219

`A015024(n)*A033999(n)`
-/

namespace A016039.P6969217117652498219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015024 n * A033999 n

end

end A016039.P6969217117652498219

/-! ## A016039.P3468482297951170384

`A015024(n)/A033999(n)%A040210(n)`
-/

namespace A016039.P3468482297951170384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015024 n : ℚ) / (Int.tmod (A033999 n) (A040210 n) : ℚ)

end

end A016039.P3468482297951170384

/-!
# A016040: Integer part of Chebyshev's theta function: floor( log(Product_{k=1..n} prime(k)) ).

The programs for A016040, the canonical program `A016040.P16668472596033548107` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016040 has offset 1).

The definition of A016040 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016040.P16668472596033548107

`floor(∑[log(A000040(n+1))])`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A016040

/-- `floor(∑[log(A000040(n+1))])` -/
def P16668472596033548107.Spec : Prop :=
  ∀ n, P16668472596033548107.a n = A016040 (n + 1)

theorem P16668472596033548107.correct : P16668472596033548107.Spec := by
  intro n
  simp only [A016040, Nat.add_sub_cancel]

end A016040

/-! ## A016040.P12831742679762594931

`floor(∑[log(A008864(n+1)-1)])`
-/

namespace A016040.P12831742679762594931
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A008864 (n + 1) - 1 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P12831742679762594931

namespace A016040

/-- `floor(∑[log(A008864(n+1)-1)])` -/
def P12831742679762594931.Spec : Prop :=
  ∀ n, P12831742679762594931.a n = A016040 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12831742679762594931.correct : P12831742679762594931.Spec := by
  intro n
  simp only [A016040, Nat.add_sub_cancel, A016040.P12831742679762594931.f1, A016040.P12831742679762594931.a, A016040.P16668472596033548107.f1, A016040.P16668472596033548107.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A016040

/-! ## A016040.P5728840136696120778

`floor(∑[log(A040976(n+1)+2)])`
-/

namespace A016040.P5728840136696120778
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A040976 (n + 1) + 2 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P5728840136696120778

namespace A016040

/-- `floor(∑[log(A040976(n+1)+2)])` -/
def P5728840136696120778.Spec : Prop :=
  ∀ n, P5728840136696120778.a n = A016040 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5728840136696120778.correct : P5728840136696120778.Spec := by
  intro n
  simp only [A016040, Nat.add_sub_cancel, A016040.P5728840136696120778.f1, A016040.P5728840136696120778.a, A016040.P16668472596033548107.f1, A016040.P16668472596033548107.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A016040

/-! ## A016040.P5385240384772424455

`floor(∑[log(A086801(n+1)+3)])`
-/

namespace A016040.P5385240384772424455
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A086801 (n + 1) + 3 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P5385240384772424455

namespace A016040

/-- `floor(∑[log(A086801(n+1)+3)])` -/
def P5385240384772424455.Spec : Prop :=
  ∀ n, P5385240384772424455.a n = A016040 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5385240384772424455.correct : P5385240384772424455.Spec := by
  intro n
  simp only [A016040, Nat.add_sub_cancel, A016040.P5385240384772424455.f1, A016040.P5385240384772424455.a, A016040.P16668472596033548107.f1, A016040.P16668472596033548107.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A086801, A086801.P17699144881820784956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A016040

/-! ## A016040.P120072644978556525

`floor(∑[log(A001748(n+1)/3)])`
-/

namespace A016040.P120072644978556525
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log ((A001748 (n + 1) : ℚ) / 3 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P120072644978556525

namespace A016040

/-- `floor(∑[log(A001748(n+1)/3)])` -/
def P120072644978556525.Spec : Prop :=
  ∀ n, P120072644978556525.a n = A016040 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P120072644978556525.correct : P120072644978556525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016040] [A016040.P120072644978556525.f1, A016040.P120072644978556525.a, A016040.P16668472596033548107.f1, A016040.P16668472596033548107.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A016040

/-! ## A016040.P10847804837668797056

`floor(∑[log(A175225(n+1)-10)])`
-/

namespace A016040.P10847804837668797056
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A175225 (n + 1) - 10 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P10847804837668797056

namespace A016040

/-- `floor(∑[log(A175225(n+1)-10)])` -/
def P10847804837668797056.Spec : Prop :=
  ∀ n, P10847804837668797056.a n = A016040 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10847804837668797056.correct : P10847804837668797056.Spec := by
  intro n
  simp only [A016040, Nat.add_sub_cancel, A016040.P10847804837668797056.f1, A016040.P10847804837668797056.a, A016040.P16668472596033548107.f1, A016040.P16668472596033548107.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175225, A175225.P11130791090975499720.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A016040

/-! ## A016040.P2862127797420767343

`floor(∑[log(A014689(n+1)+n+1)])`
-/

namespace A016040.P2862127797420767343
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A014689 (n + 1) + (n + 1 : ℤ) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P2862127797420767343

namespace A016040

/-- `floor(∑[log(A014689(n+1)+n+1)])` -/
def P2862127797420767343.Spec : Prop :=
  ∀ n, P2862127797420767343.a n = A016040 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2862127797420767343.correct : P2862127797420767343.Spec := by
  intro n
  simp only [A016040, Nat.add_sub_cancel, A016040.P2862127797420767343.f1, A016040.P2862127797420767343.a, A016040.P16668472596033548107.f1, A016040.P16668472596033548107.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A016040

/-! ## A016040.P1277488875560747530

`floor(∑[log(A008578(2+n))])`
-/

namespace A016040.P1277488875560747530
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A008578 (2 + n) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P1277488875560747530

namespace A016040

/-- `floor(∑[log(A008578(2+n))])` -/
def P1277488875560747530.Spec : Prop :=
  ∀ n, P1277488875560747530.a n = A016040 (n + 1)

end A016040

/-! ## A016040.P86257898233173696

`floor(∑[log(A182986(n+2))])`
-/

namespace A016040.P86257898233173696
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A182986 (n + 2) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P86257898233173696

namespace A016040

/-- `floor(∑[log(A182986(n+2))])` -/
def P86257898233173696.Spec : Prop :=
  ∀ n, P86257898233173696.a n = A016040 (n + 1)

end A016040

/-! ## A016040.P17858778332361206139

`floor(∑[record[log(A006530(n+2))]])`
-/

namespace A016040.P17858778332361206139
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A006530 (n + 2) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P17858778332361206139

namespace A016040

/-- `floor(∑[record[log(A006530(n+2))]])` -/
def P17858778332361206139.Spec : Prop :=
  ∀ n, P17858778332361206139.a n = A016040 (n + 1)

end A016040

/-! ## A016040.P2844056821468189831

`floor(∑[record[log(A020639(n+2))]])`
-/

namespace A016040.P2844056821468189831
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A020639 (n + 2) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P2844056821468189831

namespace A016040

/-- `floor(∑[record[log(A020639(n+2))]])` -/
def P2844056821468189831.Spec : Prop :=
  ∀ n, P2844056821468189831.a n = A016040 (n + 1)

end A016040

/-! ## A016040.P15377753063596240162

`floor(∑[log(A063904(n+1))])`
-/

namespace A016040.P15377753063596240162
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A063904 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016040.P15377753063596240162

namespace A016040

/-- `floor(∑[log(A063904(n+1))])` -/
def P15377753063596240162.Spec : Prop :=
  ∀ n, P15377753063596240162.a n = A016040 (n + 1)

end A016040

/-! ## A016040.P2373259616251472727

`A035158(A000040(n+1))`
-/

namespace A016040.P2373259616251472727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035158 (A000040 (n + 1)).toNat

end

end A016040.P2373259616251472727

namespace A016040

/-- `A035158(A000040(n+1))` -/
def P2373259616251472727.Spec : Prop :=
  ∀ n, P2373259616251472727.a n = A016040 (n + 1)

end A016040

/-! ## A016040.P13087986543571144490

`record[A035158(A006530(n+1))]`
-/

namespace A016040.P13087986543571144490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035158 (A006530 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016040.P13087986543571144490

namespace A016040

/-- `record[A035158(A006530(n+1))]` -/
def P13087986543571144490.Spec : Prop :=
  ∀ n, P13087986543571144490.a n = A016040 (n + 1)

end A016040

/-!
# A016041: Primes that are palindromic in base 2 (but written here in base 10).

The programs for A016041, there is no canonical definition to state claims against.
-/

/-! ## A016041.P17601912471684269113

`∑[A164124(1+n)]+3`
-/

namespace A016041.P17601912471684269113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164124 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A016041.P17601912471684269113

/-! ## A016041.P13141331185274577901

`p?[A006995(n+1)]`
-/

namespace A016041.P13141331185274577901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P13141331185274577901

/-! ## A016041.P7170142328196244375

`p?[A163410(n+1)]`
-/

namespace A016041.P7170142328196244375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P7170142328196244375

/-! ## A016041.P9705609943359456740

`p?[A180204(n+1)]`
-/

namespace A016041.P9705609943359456740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180204 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P9705609943359456740

/-! ## A016041.P110510210069565403

`p?[A329419(n+1)]`
-/

namespace A016041.P110510210069565403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329419 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P110510210069565403

/-! ## A016041.P15029231915253122965

`p?[A342572(n+1)]`
-/

namespace A016041.P15029231915253122965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342572 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P15029231915253122965

/-! ## A016041.P13219339688217446571

`p?[A376857(n+1)]`
-/

namespace A016041.P13219339688217446571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376857 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P13219339688217446571

/-! ## A016041.P7967251343762193402

`p?[A044918(n+3)]`
-/

namespace A016041.P7967251343762193402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044918 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P7967251343762193402

/-! ## A016041.P12813619467052657328

`p?[A161604(n+3)]`
-/

namespace A016041.P12813619467052657328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161604 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P12813619467052657328

/-! ## A016041.P16648373153301418002

`p?[∑[A164126(n+1)]]`
-/

namespace A016041.P16648373153301418002
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164126 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P16648373153301418002

/-! ## A016041.P15626733985351619901

`p?[Δ[A206920(n+1)]]`
-/

namespace A016041.P15626733985351619901
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206920 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P15626733985351619901

/-! ## A016041.P6428336824672280110

`p?[2*A044051(n+1)-1]`
-/

namespace A016041.P6428336824672280110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A044051 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P6428336824672280110

/-! ## A016041.P710168693588361610

`p?[A048700(n+1)+A000038(n)]`
-/

namespace A016041.P710168693588361610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048700 (n + 1) + A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A016041.P710168693588361610

/-! ## A016041.P7511854119772973140

`∩[A006995(n+1), A074832(n+1)]`
-/

namespace A016041.P7511854119772973140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016041.P7511854119772973140

/-! ## A016041.P11463316360899855706

`∩[A044918(n+1), A074832(n+1)]`
-/

namespace A016041.P11463316360899855706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044918 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016041.P11463316360899855706

/-! ## A016041.P1457590468635158392

`∩[A057890(n+1), A074832(n+1)]`
-/

namespace A016041.P1457590468635158392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016041.P1457590468635158392

/-! ## A016041.P5352625553795073166

`∩[A074832(n+1), A161604(n+1)]`
-/

namespace A016041.P5352625553795073166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161604 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016041.P5352625553795073166

/-! ## A016041.P10704638345397393074

`∩[A074832(n+1), A163410(n+1)]`
-/

namespace A016041.P10704638345397393074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163410 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016041.P10704638345397393074

/-! ## A016041.P9395786055302845500

`∩[A074832(n+1), A180204(n+1)]`
-/

namespace A016041.P9395786055302845500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180204 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016041.P9395786055302845500

/-!
# A016042: Inverse of 2033rd cyclotomic polynomial.

The programs for A016042, there is no canonical definition to state claims against.
-/

/-! ## A016042.P4483735492149467678

`A014958(∑[gcd(n+1, A314157(2*(n+2)))%2])`
-/

namespace A016042.P4483735492149467678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A314157 (2 * (n + 2))) % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014958 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016042.P4483735492149467678

/-! ## A016042.P4763529327756074401

`A015658(∑[A275949(A335816(n+1))])`
-/

namespace A016042.P4763529327756074401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275949 (A335816 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015658 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016042.P4763529327756074401

/-! ## A016042.P6328955164965347223

`C(18, A326540(n))`
-/

namespace A016042.P6328955164965347223
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 18 (A326540 n).toNat

end

end A016042.P6328955164965347223

/-! ## A016042.P4291541069293821534

`C(2, ∑[A326548(n)])`
-/

namespace A016042.P4291541069293821534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326548 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016042.P4291541069293821534

/-! ## A016042.P12220382030277578187

`C(2, A326541(n+2))`
-/

namespace A016042.P12220382030277578187
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A326541 (n + 2)).toNat

end

end A016042.P12220382030277578187

/-! ## A016042.P3053607594061602221

`C(2, A326543(n+2))`
-/

namespace A016042.P3053607594061602221
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A326543 (n + 2)).toNat

end

end A016042.P3053607594061602221

/-! ## A016042.P7240607099864806736

`C(2, 2*A034450(n+3))`
-/

namespace A016042.P7240607099864806736
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (2 * A034450 (n + 3)).toNat

end

end A016042.P7240607099864806736

/-! ## A016042.P9936179359059628368

`C(A071858(n), A326548(n))`
-/

namespace A016042.P9936179359059628368
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A071858 n).toNat (A326548 n).toNat

end

end A016042.P9936179359059628368

/-! ## A016042.P6485718162386596729

`C(runs[A034930(n)], A326548(n))`
-/

namespace A016042.P6485718162386596729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034930 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) (A326548 n).toNat

end

end A016042.P6485718162386596729

/-! ## A016042.P17716548767848969344

`C(A000002(n+1), A326548(n))`
-/

namespace A016042.P17716548767848969344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000002 (n + 1)).toNat (A326548 n).toNat

end

end A016042.P17716548767848969344

/-! ## A016042.P721606903604241806

`A000007(A326632(floor((n+1)/2)))`
-/

namespace A016042.P721606903604241806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A326632 ⌊(n + 1 : ℚ) / 2⌋.toNat).toNat

end

end A016042.P721606903604241806

/-! ## A016042.P1080890785181107890

`C(A079359(n+1), A326548(n)²)`
-/

namespace A016042.P1080890785181107890
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A079359 (n + 1)).toNat (A326548 n ^ 2).toNat

end

end A016042.P1080890785181107890

/-! ## A016042.P17982229756885746063

`C(A194832(n+1), A326548(n)²)`
-/

namespace A016042.P17982229756885746063
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A194832 (n + 1)).toNat (A326548 n ^ 2).toNat

end

end A016042.P17982229756885746063

/-! ## A016042.P2164368096693127105

`C(A174965(∏{p}[n+1, 5%(#+4)]), A326548(n))`
-/

namespace A016042.P2164368096693127105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A174965 (∏ p ∈ Nat.primeFactors (f1 n), 5 % (p + 4))).toNat (A326548 n).toNat

end

end A016042.P2164368096693127105

/-! ## A016042.P17200354862805049608

`C(A257511(A154435(n)), A326548(n))`
-/

namespace A016042.P17200354862805049608
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A257511 (A154435 n).toNat).toNat (A326548 n).toNat

end

end A016042.P17200354862805049608

/-! ## A016042.P2454594013833323993

`C(A257511(A001082(n+1)), A326548(n))`
-/

namespace A016042.P2454594013833323993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A257511 (A001082 (n + 1)).toNat).toNat (A326548 n).toNat

end

end A016042.P2454594013833323993

/-! ## A016042.P16644769904181277534

`C(2, ∑[A326546(n)])`
-/

namespace A016042.P16644769904181277534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326546 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016042.P16644769904181277534

/-!
# A016043: 2^(2^n) +- 1 without repeats.

The programs for A016043, there is no canonical definition to state claims against.
-/

/-! ## A016043.P2404905006843290263

`∩[A001317(n), A107684(n)]`
-/

namespace A016043.P2404905006843290263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001317 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107684 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016043.P2404905006843290263

/-! ## A016043.P7907876241240926852

`∩[A107684(n), A197818(n)]`
-/

namespace A016043.P7907876241240926852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197818 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016043.P7907876241240926852

/-! ## A016043.P10670031963904469012

`record[A288196(n)+A249695(n)]`
-/

namespace A016043.P10670031963904469012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288196 n + A249695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016043.P10670031963904469012

/-! ## A016043.P1746800482942250896

`A001317(eq[0, A164089(n+1)])`
-/

namespace A016043.P1746800482942250896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001317 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A016043.P1746800482942250896

/-! ## A016043.P9728981571170005383

`∩[A001317(n), A108155(n+1)]`
-/

namespace A016043.P9728981571170005383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001317 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016043.P9728981571170005383

/-!
# A016044: Inverse of 2035th cyclotomic polynomial.

The programs for A016044, there is no canonical definition to state claims against.
-/

/-! ## A016044.P6042401457849744045

`A016264(n)^A056594(n*A185284(n))`
-/

namespace A016044.P6042401457849744045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016264 n : ℚ) ^ (A056594 ((n : ℤ) * A185284 n).toNat : ℤ)

end

end A016044.P6042401457849744045

/-!
# A016045: a(n) is the smallest prime prime(k) such that the gaps between the primes prime(k), prime(k+1), prime(k+2), ..., prime(k+n) are 2, 4, 6, ... 2n.

The programs for A016045, there is no canonical definition to state claims against.
-/

/-! ## A016045.P11894316875390007222

`A349121(or(n+1, A343873(n)))`
-/

namespace A016045.P11894316875390007222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349121 (Int.lor (n + 1 : ℤ) (A343873 n)).toNat

end

end A016045.P11894316875390007222

/-! ## A016045.P5571792341402887853

`A349121(A327156(n+1)+n)`
-/

namespace A016045.P5571792341402887853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349121 (A327156 (n + 1) + (n : ℤ)).toNat

end

end A016045.P5571792341402887853

/-!
# A016046: First occurrence of exactly n identical terms in A007448.

The programs for A016046, there is no canonical definition to state claims against.
-/

/-! ## A016046.P11340045406099719075

`A058361(n+1)%C(n+8, 8)+n+1`
-/

namespace A016046.P11340045406099719075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058361 (n + 1)) (Nat.choose (n + 8) 8 : ℤ) + (n + 1 : ℤ)

end

end A016046.P11340045406099719075

/-! ## A016046.P11976253806005640032

`A058361(1+n)*A178334(n)+1+n`
-/

namespace A016046.P11976253806005640032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058361 (1 + n) * A178334 n + (1 + n : ℤ)

end

end A016046.P11976253806005640032

/-! ## A016046.P13672365665987805012

`1+A058361(n+1)%A058390(n)+n`
-/

namespace A016046.P13672365665987805012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.tmod (A058361 (n + 1)) (A058390 n) + (n : ℤ)

end

end A016046.P13672365665987805012

/-! ## A016046.P1926534248726745786

`A001221(A000961(n+1))*A058361(n+1)+n+1`
-/

namespace A016046.P1926534248726745786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A000961 (n + 1)).toNat * A058361 (n + 1) + (n + 1 : ℤ)

end

end A016046.P1926534248726745786

/-! ## A016046.P15270989619293366695

`A007448(A058361(n+1)*A178334(n))`
-/

namespace A016046.P15270989619293366695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007448 (A058361 (n + 1) * A178334 n).toNat

end

end A016046.P15270989619293366695

/-!
# A016047: Smallest prime factor of Mersenne numbers 2^p-1, where p is prime.

The programs for A016047, the canonical program `A016047.P6449722243398759847` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016047 has offset 1).

The definition of A016047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016047.P6449722243398759847

`A020639(A001348(n+1))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A016047

/-- `A020639(A001348(n+1))` -/
def P6449722243398759847.Spec : Prop :=
  ∀ n, P6449722243398759847.a n = A016047 (n + 1)

theorem P6449722243398759847.correct : P6449722243398759847.Spec := by
  intro n
  simp only [A016047, Nat.add_sub_cancel]

end A016047

/-! ## A016047.P44620226174024339

`A049479(p?[comp[n²]])`
-/

namespace A016047.P44620226174024339
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049479 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A016047.P44620226174024339

namespace A016047

/-- `A049479(p?[comp[n²]])` -/
def P44620226174024339.Spec : Prop :=
  ∀ n, P44620226174024339.a n = A016047 (n + 1)

end A016047

/-! ## A016047.P2260991550216798631

`A112927(p?[comp[n²]])`
-/

namespace A016047.P2260991550216798631
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112927 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A016047.P2260991550216798631

namespace A016047

/-- `A112927(p?[comp[n²]])` -/
def P2260991550216798631.Spec : Prop :=
  ∀ n, P2260991550216798631.a n = A016047 (n + 1)

end A016047

/-! ## A016047.P11008505421174722549

`A212953(Δ[A007504(n)])`
-/

namespace A016047.P11008505421174722549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212953 (f1 (n + 1) - f1 n).toNat

end

end A016047.P11008505421174722549

namespace A016047

/-- `A212953(Δ[A007504(n)])` -/
def P11008505421174722549.Spec : Prop :=
  ∀ n, P11008505421174722549.a n = A016047 (n + 1)

end A016047

/-! ## A016047.P11031153496011361151

`A186522(A000040(n+1))`
-/

namespace A016047.P11031153496011361151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186522 (A000040 (n + 1)).toNat

end

end A016047.P11031153496011361151

namespace A016047

/-- `A186522(A000040(n+1))` -/
def P11031153496011361151.Spec : Prop :=
  ∀ n, P11031153496011361151.a n = A016047 (n + 1)

end A016047

/-!
# A016048: Least k such that (2*p_n)*k + 1 | Mersenne(p_n), p_n = n-th prime, n >= 2.

The programs for A016048, the canonical program `A016048.P13707330005197631493` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016048 has offset 2).

The definition of A016048 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016048.P13707330005197631493

`(A016047(n+2)-1)/(2*A000040(n+2))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A016048

/-- `(A016047(n+2)-1)/(2*A000040(n+2))` -/
def P13707330005197631493.Spec : Prop :=
  ∀ n, P13707330005197631493.a n = (A016048 (n + 2) : ℚ)

end A016048

/-! ## A016048.P16408194840348849945

`A186283(p?[2*n+1])/2`
-/

namespace A016048.P16408194840348849945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186283 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) : ℚ) / 2

end

end A016048.P16408194840348849945

namespace A016048

/-- `A186283(p?[2*n+1])/2` -/
def P16408194840348849945.Spec : Prop :=
  ∀ n, P16408194840348849945.a n = (A016048 (n + 2) : ℚ)

end A016048

/-! ## A016048.P10182489841429002949

`A186283(A065091(n+1))/2`
-/

namespace A016048.P10182489841429002949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186283 (A065091 (n + 1)).toNat : ℚ) / 2

end

end A016048.P10182489841429002949

namespace A016048

/-- `A186283(A065091(n+1))/2` -/
def P10182489841429002949.Spec : Prop :=
  ∀ n, P10182489841429002949.a n = (A016048 (n + 2) : ℚ)

end A016048

/-! ## A016048.P13468982025160239896

`A186283(A000040(n+2))/2`
-/

namespace A016048.P13468982025160239896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186283 (A000040 (n + 2)).toNat : ℚ) / 2

end

end A016048.P13468982025160239896

namespace A016048

/-- `A186283(A000040(n+2))/2` -/
def P13468982025160239896.Spec : Prop :=
  ∀ n, P13468982025160239896.a n = (A016048 (n + 2) : ℚ)

end A016048

/-!
# A016049: Inverse of 2040th cyclotomic polynomial.

The programs for A016049, there is no canonical definition to state claims against.
-/

/-! ## A016049.P13835467399206615672

`A015029(lcm(2, n)/2)`
-/

namespace A016049.P13835467399206615672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015029 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

end

end A016049.P13835467399206615672

/-! ## A016049.P6657422872269710175

`A015539(A342131(n))`
-/

namespace A016049.P6657422872269710175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015539 (A342131 n).toNat

end

end A016049.P6657422872269710175

/-!
# A016050: Inverse of 2041st cyclotomic polynomial.

The programs for A016050, there is no canonical definition to state claims against.
-/

/-! ## A016050.P2883706862195895598

`A016258(lt[A255756(n+1), A255756(3*n+4)])`
-/

namespace A016050.P2883706862195895598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255756 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016258 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A016050.P2883706862195895598

/-! ## A016050.P7120316303829835254

`row(C(2, A326595(n)))`
-/

namespace A016050.P7120316303829835254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose 2 (A326595 n).toNat)

end

end A016050.P7120316303829835254

/-! ## A016050.P15669325237783804091

`a(n-1)*A339884(ceil(n/2))` with `a(0)=1`
-/

namespace A016050.P15669325237783804091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A339884 ⌈(n : ℚ) / 2⌉.toNat

end

end A016050.P15669325237783804091

/-! ## A016050.P11853802496898447781

`C(2, A326634(floor(sqrt(n)+1/2)²))`
-/

namespace A016050.P11853802496898447781
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A326634 (⌊Real.sqrt (n : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋ ^ 2).toNat).toNat

end

end A016050.P11853802496898447781

/-! ## A016050.P13546074526756590191

`round(2/A381815(floor(sqrt(n)+1/2)))`
-/

namespace A016050.P13546074526756590191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / (A381815 ⌊Real.sqrt (n : ℝ) + ((1 : ℚ) / 2 : ℝ)⌋.toNat : ℚ))

end

end A016050.P13546074526756590191

/-! ## A016050.P13882366093269210817

`A000045(C(2, A326595(n)))`
-/

namespace A016050.P13882366093269210817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (A326595 n).toNat)

end

end A016050.P13882366093269210817

/-! ## A016050.P7503196662596123725

`A003986(C(2, A326595(n)))`
-/

namespace A016050.P7503196662596123725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003986 (Nat.choose 2 (A326595 n).toNat)

end

end A016050.P7503196662596123725

/-! ## A016050.P1064921992437058085

`C(A003842(n), A326595(n))`
-/

namespace A016050.P1064921992437058085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003842 n).toNat (A326595 n).toNat

end

end A016050.P1064921992437058085

/-! ## A016050.P11280622364464370191

`C(A188431(n), A326595(n))`
-/

namespace A016050.P11280622364464370191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A188431 n).toNat (A326595 n).toNat

end

end A016050.P11280622364464370191

/-! ## A016050.P12556518116045184163

`C(A306734(n), A326632(n))`
-/

namespace A016050.P12556518116045184163
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A306734 n).toNat (A326632 n).toNat

end

end A016050.P12556518116045184163

/-! ## A016050.P1696542321907606426

`4-A055642(A376538(n+4))`
-/

namespace A016050.P1696542321907606426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A055642 (A376538 (n + 4)).toNat

end

end A016050.P1696542321907606426

/-! ## A016050.P12187089533192093389

`C(A324883(2*n+3)+1, A326632(n))`
-/

namespace A016050.P12187089533192093389
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A324883 (2 * n + 3) + 1).toNat (A326632 n).toNat

end

end A016050.P12187089533192093389

/-! ## A016050.P8355771424624950726

`C(A007424(A070296(n)), A326632(n))`
-/

namespace A016050.P8355771424624950726
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007424 (A070296 n).toNat).toNat (A326632 n).toNat

end

end A016050.P8355771424624950726

/-! ## A016050.P7557014566068930665

`C(A374740(A245710(n)), A326595(n))`
-/

namespace A016050.P7557014566068930665
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A374740 (A245710 n).toNat).toNat (A326595 n).toNat

end

end A016050.P7557014566068930665

/-! ## A016050.P12775760801507756473

`C(A003842(A139264(n+1)), A026816(n))`
-/

namespace A016050.P12775760801507756473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003842 (A139264 (n + 1)).toNat).toNat (A026816 n).toNat

end

end A016050.P12775760801507756473

/-! ## A016050.P9409338642633432821

`C(A008963(A008289(n+1)), A326632(n))`
-/

namespace A016050.P9409338642633432821
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A008963 (A008289 (n + 1)).toNat).toNat (A326632 n).toNat

end

end A016050.P9409338642633432821

/-! ## A016050.P13162377074547084907

`A124767(C(A008289(n+1), A326632(n)))`
-/

namespace A016050.P13162377074547084907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124767 (Nat.choose (A008289 (n + 1)).toNat (A326632 n).toNat)

end

end A016050.P13162377074547084907

/-! ## A016050.P11567619818406188028

`C(A124767(A138121(n+1)), A326632(n))`
-/

namespace A016050.P11567619818406188028
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A124767 (A138121 (n + 1)).toNat).toNat (A326632 n).toNat

end

end A016050.P11567619818406188028

/-! ## A016050.P14582834965438988414

`C(A211992(A069734(n+1)), A326595(n))`
-/

namespace A016050.P14582834965438988414
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A211992 (A069734 (n + 1)).toNat).toNat (A326595 n).toNat

end

end A016050.P14582834965438988414

/-! ## A016050.P17124799596860623366

`C(A306239(A000720(n+1)), A326595(n))`
-/

namespace A016050.P17124799596860623366
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A306239 (A000720 (n + 1)).toNat).toNat (A326595 n).toNat

end

end A016050.P17124799596860623366

/-!
# A016051: Numbers of the form 9*k+3 or 9*k+6.

The programs for A016051, the canonical program `A016051.P7470134516956408217` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016051 has offset 1).

The definition of A016051 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016051.P7470134516956408217

`9*n-a(n-1)` with `a(0)=3`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016051

/-- `9*n-a(n-1)` -/
def P7470134516956408217.Spec : Prop :=
  ∀ n, P7470134516956408217.a n = A016051 (n + 1)

theorem P7470134516956408217.correct : P7470134516956408217.Spec := by
  intro n
  simp only [A016051, Nat.add_sub_cancel]

end A016051

/-! ## A016051.P8494238864252938011

`ogf((3+3x+3x^2)/(1-x-x^2+x^3))`
-/

namespace A016051.P8494238864252938011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 3, 3] [1, -1, -1, 1] n

end

end A016051.P8494238864252938011

namespace A016051

/-- `ogf((3+3x+3x^2)/(1-x-x^2+x^3))` -/
def P8494238864252938011.Spec : Prop :=
  ∀ n, P8494238864252938011.a n = A016051 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8494238864252938011.correct : P8494238864252938011.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016051, Nat.add_sub_cancel, A016051.P8494238864252938011.a, A016051.P7470134516956408217.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016051

/-! ## A016051.P10985355663868801340

`9*(n+1)/2-9/4-3*(-1)^(n+1)/4`
-/

namespace A016051.P10985355663868801340
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * (n + 1) : ℚ) / 2 - (9 : ℚ) / 4 - (3 * (-1) ^ (n + 1) : ℚ) / 4

end

end A016051.P10985355663868801340

namespace A016051

/-- `9*(n+1)/2-9/4-3*(-1)^(n+1)/4` -/
def P10985355663868801340.Spec : Prop :=
  ∀ n, P10985355663868801340.a n = (A016051 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10985355663868801340.correct : P10985355663868801340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A016051, Nat.add_sub_cancel, A016051.P10985355663868801340.a, A016051.P7470134516956408217.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A016051, Nat.add_sub_cancel, A016051.P10985355663868801340.a, A016051.P7470134516956408217.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016051

/-! ## A016051.P8900667860885125722

`3*A001651(n+1)`
-/

namespace A016051.P8900667860885125722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001651 (n + 1)

end

end A016051.P8900667860885125722

namespace A016051

/-- `3*A001651(n+1)` -/
def P8900667860885125722.Spec : Prop :=
  ∀ n, P8900667860885125722.a n = A016051 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8900667860885125722.correct : P8900667860885125722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016051] [A016051.P8900667860885125722.a, A016051.P7470134516956408217.a] [A001651, A001651.P13723075172717705446.a]

end A016051

/-! ## A016051.P16025290409368952359

`record[lcm(1+n, 3)]`
-/

namespace A016051.P16025290409368952359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + n) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016051.P16025290409368952359

namespace A016051

/-- `record[lcm(1+n, 3)]` -/
def P16025290409368952359.Spec : Prop :=
  ∀ n, (P16025290409368952359.a n : ℤ) = A016051 (n + 1)

end A016051

/-! ## A016051.P13178977177892263641

`comp[lcm(n, gcd(3, n)²)]`
-/

namespace A016051.P13178977177892263641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (Nat.gcd 3 n ^ 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A016051.P13178977177892263641

namespace A016051

/-- `comp[lcm(n, gcd(3, n)²)]` -/
def P13178977177892263641.Spec : Prop :=
  ∀ n, (P13178977177892263641.a n : ℤ) = A016051 (n + 1)

end A016051

/-! ## A016051.P7964072629727716891

`a(n-2)+9` with `a(0)=3, a(1)=6`
-/

namespace A016051.P7964072629727716891
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 6] fun n a =>
  a (n - 2) + 9

end

end A016051.P7964072629727716891

namespace A016051

/-- `a(n-2)+9` -/
def P7964072629727716891.Spec : Prop :=
  ∀ n, (P7964072629727716891.a n : ℤ) = A016051 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7964072629727716891.correct : P7964072629727716891.Spec := by
  sequence_tactic Tactics.keepers_merged [A016051] [A016051.P7964072629727716891.a, A016051.P7470134516956408217.a] []

end A016051

/-! ## A016051.P13405968680601679039

`record[lcm(9, 1-n)/3]`
-/

namespace A016051.P13405968680601679039
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 9 (1 - (n : ℤ)) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016051.P13405968680601679039

namespace A016051

/-- `record[lcm(9, 1-n)/3]` -/
def P13405968680601679039.Spec : Prop :=
  ∀ n, P13405968680601679039.a n = (A016051 (n + 1) : ℚ)

end A016051

/-! ## A016051.P7043490264156766591

`∑[9-a(n-1)]` with `a(0)=3, a(1)=3`
-/

namespace A016051.P7043490264156766591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  9 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016051.P7043490264156766591

namespace A016051

/-- `∑[9-a(n-1)]` -/
def P7043490264156766591.Spec : Prop :=
  ∀ n, P7043490264156766591.a n = A016051 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7043490264156766591.correct : P7043490264156766591.Spec := by
  sequence_tactic Tactics.keepers_merged [A016051] [A016051.P7043490264156766591.f1, A016051.P7043490264156766591.a, A016051.P7470134516956408217.a] []

end A016051

/-! ## A016051.P4140309152042997498

`filter[3*(n+1), val(#, 3)]`
-/

namespace A016051.P4140309152042997498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => SequenceMachineLib.valuation (f1 j) 3 = 1) n)

end

end A016051.P4140309152042997498

namespace A016051

/-- `filter[3*(n+1), val(#, 3)]` -/
def P4140309152042997498.Spec : Prop :=
  ∀ n, (P4140309152042997498.a n : ℤ) = A016051 (n + 1)

end A016051

/-! ## A016051.P9721678957615631009

`record[n+3-dr(n^5)]`
-/

namespace A016051.P9721678957615631009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - (SequenceMachineLib.digitalRoot (n ^ 5 : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016051.P9721678957615631009

namespace A016051

/-- `record[n+3-dr(n^5)]` -/
def P9721678957615631009.Spec : Prop :=
  ∀ n, P9721678957615631009.a n = A016051 (n + 1)

end A016051

/-! ## A016051.P15618712000408001929

`∑[∑[ogf((3+3x+3x^2)/(1+x))]]`
-/

namespace A016051.P15618712000408001929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 3, 3] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016051.P15618712000408001929

namespace A016051

/-- `∑[∑[ogf((3+3x+3x^2)/(1+x))]]` -/
def P15618712000408001929.Spec : Prop :=
  ∀ n, P15618712000408001929.a n = A016051 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15618712000408001929.correct : P15618712000408001929.Spec := by
  sequence_tactic Tactics.keepers_merged [A016051] [A016051.P15618712000408001929.f2, A016051.P15618712000408001929.f1, A016051.P15618712000408001929.a, A016051.P7470134516956408217.a] []

end A016051

/-! ## A016051.P3618458141140334608

`eq[gcd(9, 2*n)+n, n+3]`
-/

namespace A016051.P3618458141140334608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 9 (2 * n) + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A016051.P3618458141140334608

namespace A016051

/-- `eq[gcd(9, 2*n)+n, n+3]` -/
def P3618458141140334608.Spec : Prop :=
  ∀ n, (P3618458141140334608.a n : ℤ) = A016051 (n + 1)

end A016051

/-! ## A016051.P10023067777488452776

`record[3*(n+1-val(n+1, 3))]`
-/

namespace A016051.P10023067777488452776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℤ) - (SequenceMachineLib.valuation (n + 1) 3 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016051.P10023067777488452776

namespace A016051

/-- `record[3*(n+1-val(n+1, 3))]` -/
def P10023067777488452776.Spec : Prop :=
  ∀ n, P10023067777488452776.a n = A016051 (n + 1)

end A016051

/-! ## A016051.P2242290545321688895

`floor(n/(1/3)²-a(n-1))` with `a(0)=3`
-/

namespace A016051.P2242290545321688895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊(n : ℚ) / ((1 : ℚ) / 3) ^ 2 - (a (n - 1) : ℚ)⌋

end

end A016051.P2242290545321688895

namespace A016051

/-- `floor(n/(1/3)²-a(n-1))` -/
def P2242290545321688895.Spec : Prop :=
  ∀ n, P2242290545321688895.a n = A016051 (n + 1)

end A016051

/-! ## A016051.P644107846685199977

`∑[A040007(n)]`
-/

namespace A016051.P644107846685199977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016051.P644107846685199977

namespace A016051

/-- `∑[A040007(n)]` -/
def P644107846685199977.Spec : Prop :=
  ∀ n, P644107846685199977.a n = A016051 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P644107846685199977.correct : P644107846685199977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016051] [A016051.P644107846685199977.f1, A016051.P644107846685199977.a, A016051.P7470134516956408217.a] [A040007, A040007.P13122378373294432007.a]

end A016051

/-! ## A016051.P7759407096612031051

`∑[dr(A040133(n))]`
-/

namespace A016051.P7759407096612031051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A040133 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016051.P7759407096612031051

namespace A016051

/-- `∑[dr(A040133(n))]` -/
def P7759407096612031051.Spec : Prop :=
  ∀ n, (P7759407096612031051.a n : ℤ) = A016051 (n + 1)

end A016051

/-! ## A016051.P7928913447261043808

`∑[dr(A040139(n))]`
-/

namespace A016051.P7928913447261043808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A040139 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016051.P7928913447261043808

namespace A016051

/-- `∑[dr(A040139(n))]` -/
def P7928913447261043808.Spec : Prop :=
  ∀ n, (P7928913447261043808.a n : ℤ) = A016051 (n + 1)

end A016051

/-! ## A016051.P14316491973183717232

`∑[dr(A040421(n))]`
-/

namespace A016051.P14316491973183717232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A040421 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016051.P14316491973183717232

namespace A016051

/-- `∑[dr(A040421(n))]` -/
def P14316491973183717232.Spec : Prop :=
  ∀ n, (P14316491973183717232.a n : ℤ) = A016051 (n + 1)

end A016051

/-! ## A016051.P6111430670717199132

`∑[dr(A040433(n))]`
-/

namespace A016051.P6111430670717199132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A040433 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016051.P6111430670717199132

namespace A016051

/-- `∑[dr(A040433(n))]` -/
def P6111430670717199132.Spec : Prop :=
  ∀ n, (P6111430670717199132.a n : ℤ) = A016051 (n + 1)

end A016051

/-!
# A016052: a(1) = 3; for n >= 1, a(n+1) = a(n) + sum of its digits.

The programs for A016052, the canonical program `A016052.P16387825715003404480` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016052 has offset 1).

The definition of A016052 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016052.P16387825715003404480

`A062028(a(n-1))` with `a(0)=3`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A016052

/-- `A062028(a(n-1))` -/
def P16387825715003404480.Spec : Prop :=
  ∀ n, P16387825715003404480.a n = A016052 (n + 1)

theorem P16387825715003404480.correct : P16387825715003404480.Spec := by
  intro n
  simp only [A016052, Nat.add_sub_cancel]

end A016052

/-! ## A016052.P16346748293597414620

`3*A230286(1+n)`
-/

namespace A016052.P16346748293597414620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A230286 (1 + n)

end

end A016052.P16346748293597414620

namespace A016052

/-- `3*A230286(1+n)` -/
def P16346748293597414620.Spec : Prop :=
  ∀ n, P16346748293597414620.a n = A016052 (n + 1)

end A016052

/-! ## A016052.P15190529639553553252

`lcm(3, A230286(n+1))`
-/

namespace A016052.P15190529639553553252
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A230286 (n + 1))

end

end A016052.P15190529639553553252

namespace A016052

/-- `lcm(3, A230286(n+1))` -/
def P15190529639553553252.Spec : Prop :=
  ∀ n, (P15190529639553553252.a n : ℤ) = A016052 (n + 1)

end A016052

/-! ## A016052.P18310689277281872305

`A123171(n+1)%∑[40+n]`
-/

namespace A016052.P18310689277281872305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  40 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123171 (n + 1)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016052.P18310689277281872305

namespace A016052

/-- `A123171(n+1)%∑[40+n]` -/
def P18310689277281872305.Spec : Prop :=
  ∀ n, P18310689277281872305.a n = A016052 (n + 1)

end A016052

/-! ## A016052.P11315374984737508081

`∑[A084228(n+2)]+1`
-/

namespace A016052.P11315374984737508081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084228 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A016052.P11315374984737508081

namespace A016052

/-- `∑[A084228(n+2)]+1` -/
def P11315374984737508081.Spec : Prop :=
  ∀ n, P11315374984737508081.a n = A016052 (n + 1)

end A016052

/-! ## A016052.P91660628422416077

`A008486(A230286(n+1))`
-/

namespace A016052.P91660628422416077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A230286 (n + 1)).toNat

end

end A016052.P91660628422416077

namespace A016052

/-- `A008486(A230286(n+1))` -/
def P91660628422416077.Spec : Prop :=
  ∀ n, P91660628422416077.a n = A016052 (n + 1)

end A016052

/-! ## A016052.P14406379412633594141

`A160931(a(n-1)-1)+1` with `a(0)=3`
-/

namespace A016052.P14406379412633594141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A160931 (a (n - 1) - 1).toNat + 1

end

end A016052.P14406379412633594141

namespace A016052

/-- `A160931(a(n-1)-1)+1` -/
def P14406379412633594141.Spec : Prop :=
  ∀ n, P14406379412633594141.a n = A016052 (n + 1)

end A016052

/-! ## A016052.P3759569479978650300

`A160939(1+a(n-1))-1` with `a(0)=3`
-/

namespace A016052.P3759569479978650300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A160939 (1 + a (n - 1)).toNat - 1

end

end A016052.P3759569479978650300

namespace A016052

/-- `A160939(1+a(n-1))-1` -/
def P3759569479978650300.Spec : Prop :=
  ∀ n, P3759569479978650300.a n = A016052 (n + 1)

end A016052

/-! ## A016052.P15814866596479130366

`A007953(a(n-1))+a(n-1)` with `a(0)=3`
-/

namespace A016052.P15814866596479130366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A007953 (a (n - 1)).toNat + a (n - 1)

end

end A016052.P15814866596479130366

namespace A016052

/-- `A007953(a(n-1))+a(n-1)` -/
def P15814866596479130366.Spec : Prop :=
  ∀ n, P15814866596479130366.a n = A016052 (n + 1)

end A016052

/-! ## A016052.P8760413302440054841

`eq[2, A155043(A036233(n+1))]+1`
-/

namespace A016052.P8760413302440054841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155043 (A036233 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A016052.P8760413302440054841

namespace A016052

/-- `eq[2, A155043(A036233(n+1))]+1` -/
def P8760413302440054841.Spec : Prop :=
  ∀ n, (P8760413302440054841.a n : ℤ) = A016052 (n + 1)

end A016052

/-! ## A016052.P3158883256158609021

`and(A093069(n+1), A123171(n+1))`
-/

namespace A016052.P3158883256158609021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A093069 (n + 1)) (A123171 (n + 1))

end

end A016052.P3158883256158609021

namespace A016052

/-- `and(A093069(n+1), A123171(n+1))` -/
def P3158883256158609021.Spec : Prop :=
  ∀ n, P3158883256158609021.a n = A016052 (n + 1)

end A016052

/-!
# A016053: Inverse of 2044th cyclotomic polynomial.

The programs for A016053, there is no canonical definition to state claims against.
-/

/-! ## A016053.P11987264835953888949

`A014757(A308920(n))²*A015997(n)`
-/

namespace A016053.P11987264835953888949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014757 (A308920 n).toNat ^ 2 * A015997 n

end

end A016053.P11987264835953888949

/-!
# A016054: Numbers n such that (13^n - 1)/12 is prime.

The programs for A016054, there is no canonical definition to state claims against.
-/

/-! ## A016054.P5160568515066497483

`A146972(A022630(n)+1)`
-/

namespace A016054.P5160568515066497483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146972 (A022630 n + 1).toNat

end

end A016054.P5160568515066497483

/-!
# A016055: Inverse of 2046th cyclotomic polynomial.

The programs for A016055, there is no canonical definition to state claims against.
-/

/-! ## A016055.P7812258890468992378

`A015032(n)*A033999(n)`
-/

namespace A016055.P7812258890468992378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015032 n * A033999 n

end

end A016055.P7812258890468992378

/-!
# A016056: Inverse of 2047th cyclotomic polynomial.

The programs for A016056, there is no canonical definition to state claims against.
-/

/-! ## A016056.P899898642639065901

`∑[A121373(A050944(2*n+5)+1)]+1`
-/

namespace A016056.P899898642639065901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A050944 (2 * n + 5) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A016056.P899898642639065901

/-! ## A016056.P4847548181838481519

`1-∑[char[A124993(n+1)]]`
-/

namespace A016056.P4847548181838481519
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124993 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016056.P4847548181838481519

/-! ## A016056.P18437213216487911531

`A353258(∑[char[A124993(1+n)]])`
-/

namespace A016056.P18437213216487911531
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124993 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353258 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016056.P18437213216487911531

/-! ## A016056.P15443995050163422919

`C(n, lt[0, A217695(n)])`
-/

namespace A016056.P15443995050163422919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217695 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A016056.P15443995050163422919

/-! ## A016056.P10967732869696994759

`round(3/sqrt(A078490(n+2)+6))`
-/

namespace A016056.P10967732869696994759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 / Real.sqrt (A078490 (n + 2) + 6 : ℝ))

end

end A016056.P10967732869696994759

/-! ## A016056.P15921994555027443132

`A010054(floor(sqrt(n+1)-root(n+1, 3))^6)`
-/

namespace A016056.P15921994555027443132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (⌊Real.sqrt (n + 1 : ℝ) - (n + 1 : ℝ) ^ (1 / (3 : ℝ))⌋ ^ 6).toNat

end

end A016056.P15921994555027443132

/-! ## A016056.P839547595380172470

`A121373(floor(sqrt(n+1)-root(n+1, 3))^6)`
-/

namespace A016056.P839547595380172470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (⌊Real.sqrt (n + 1 : ℝ) - (n + 1 : ℝ) ^ (1 / (3 : ℝ))⌋ ^ 6).toNat

end

end A016056.P839547595380172470

/-! ## A016056.P9835789506441173071

`A192490(7^floor(sqrt(n+1)-root(n+1, 3)))`
-/

namespace A016056.P9835789506441173071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192490 (SequenceMachineLib.roundAway ((7 : ℚ) ^ (⌊Real.sqrt (n + 1 : ℝ) - (n + 1 : ℝ) ^ (1 / (3 : ℝ))⌋ : ℤ))).toNat

end

end A016056.P9835789506441173071

/-! ## A016056.P4215517370583194420

`A393067(10^floor(sqrt(n+1)-root(n+1, 3)))`
-/

namespace A016056.P4215517370583194420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393067 (SequenceMachineLib.roundAway ((10 : ℚ) ^ (⌊Real.sqrt (n + 1 : ℝ) - (n + 1 : ℝ) ^ (1 / (3 : ℝ))⌋ : ℤ))).toNat

end

end A016056.P4215517370583194420

/-! ## A016056.P16099824477016906492

`A353627(13^floor(sqrt(n+1)-root(n+1, 3)))`
-/

namespace A016056.P16099824477016906492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353627 (SequenceMachineLib.roundAway ((13 : ℚ) ^ (⌊Real.sqrt (n + 1 : ℝ) - (n + 1 : ℝ) ^ (1 / (3 : ℝ))⌋ : ℤ))).toNat

end

end A016056.P16099824477016906492

/-!
# A016057: Pseudo-powers to base 3: numbers k that are not powers of 3 such that k divides 2^k + 1.

The programs for A016057, there is no canonical definition to state claims against.
-/

/-! ## A016057.P6230227518657978778

`filter[A006521(n+1), A355447(#)]`
-/

namespace A016057.P6230227518657978778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006521 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A016057.P6230227518657978778

/-! ## A016057.P2056898580563070787

`filter[A006521(n+2), A354108(#)]`
-/

namespace A016057.P2056898580563070787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006521 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354108 (f1 j).toNat = 1) n)

end

end A016057.P2056898580563070787

/-! ## A016057.P12893745422975301081

`filter[A289257(n+1), A355447(#)]`
-/

namespace A016057.P12893745422975301081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289257 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A016057.P12893745422975301081

/-! ## A016057.P10564983271107350269

`filter[A289257(n+2), A354108(#)]`
-/

namespace A016057.P10564983271107350269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289257 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354108 (f1 j).toNat = 1) n)

end

end A016057.P10564983271107350269

/-! ## A016057.P3069416920909315957

`filter[A006521(n+1), A065202(#)]`
-/

namespace A016057.P3069416920909315957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006521 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065202 (f1 j).toNat = 1) n)

end

end A016057.P3069416920909315957

/-!
# A016059: (s(n)+s(n+1))/6, where s()=A006521.

The programs for A016059, there is no canonical definition to state claims against.
-/

/-! ## A016059.P17929322114798174280

`(A015955(n+1)+A015955(n+2))/2`
-/

namespace A016059.P17929322114798174280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015955 (n + 1) + A015955 (n + 2) : ℚ) / 2

end

end A016059.P17929322114798174280

/-! ## A016059.P9659090799689493003

`A015955(n+1)+A014682(Δ[A015955(n+1)])`
-/

namespace A016059.P9659090799689493003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015955 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015955 (n + 1) + A014682 (f1 (n + 1) - f1 n).toNat

end

end A016059.P9659090799689493003

/-! ## A016059.P10527539753678253111

`A273943(Δ[A015955(n+1)])+A015955(n+1)`
-/

namespace A016059.P10527539753678253111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015955 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (f1 (n + 1) - f1 n).toNat + A015955 (n + 1)

end

end A016059.P10527539753678253111

/-! ## A016059.P4376582627498224865

`A302042(Δ[A015955(n+1)])+A015955(n+1)`
-/

namespace A016059.P4376582627498224865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015955 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (f1 (n + 1) - f1 n).toNat + A015955 (n + 1)

end

end A016059.P4376582627498224865

/-! ## A016059.P4082758808181325278

`A332893(Δ[A015955(n+1)])+A015955(n+1)`
-/

namespace A016059.P4082758808181325278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015955 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332893 (f1 (n + 1) - f1 n).toNat + A015955 (n + 1)

end

end A016059.P4082758808181325278

/-!
# A016060: (s(n)+s(n+1))/18, where s()=A006521.

The programs for A016060, there is no canonical definition to state claims against.
-/

/-! ## A016060.P9220839029221652830

`A016059(n+3)/3`
-/

namespace A016060.P9220839029221652830
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016059 (n + 3) : ℚ) / 3

end

end A016060.P9220839029221652830

/-! ## A016060.P3409541236497018407

`a(n-1)*ratio[A016059(n+2)]` with `a(0)=2`
-/

namespace A016060.P3409541236497018407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016059 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A016060.P3409541236497018407

/-! ## A016060.P3383591652680076622

`∑[A047878(Δ[A016059(n+2)])]`
-/

namespace A016060.P3383591652680076622
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016059 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047878 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016060.P3383591652680076622

/-! ## A016060.P5862734686267918990

`∑[A285870(Δ[A016059(n+2)])]`
-/

namespace A016060.P5862734686267918990
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016059 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285870 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016060.P5862734686267918990

/-! ## A016060.P17645493258154894293

`A255588(A016059(n+3))`
-/

namespace A016060.P17645493258154894293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255588 (A016059 (n + 3)).toNat

end

end A016060.P17645493258154894293

/-!
# A016061: a(n) = n*(n+1)*(4*n+5)/6.

The programs for A016061, the canonical program `A016061.P6789614648281652611` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016061 has offset 0).

The definition of A016061 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A016061.anchor (n : ℕ) : (A016061 n : ℚ) = (n * (n + 1) * (4 * n + 5) : ℚ) / 6` in `Proof.A016.A016061`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016061.P17905746018573203830

`ogf((3x+x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A016061.P17905746018573203830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 1] [1, -4, 6, -4, 1] n

end

end A016061.P17905746018573203830

namespace A016061

/-- `ogf((3x+x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P17905746018573203830.Spec : Prop :=
  ∀ n, P17905746018573203830.a n = A016061 n

end A016061

/-! ## A016061.P6789614648281652611

`n*(n+1)*(4*n+5)/6`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016061

/-- `n*(n+1)*(4*n+5)/6` -/
def P6789614648281652611.Spec : Prop :=
  ∀ n, P6789614648281652611.a n = (A016061 n : ℚ)

end A016061

/-! ## A016061.P9752934854176425144

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=13, a(3)=34`
-/

namespace A016061.P9752934854176425144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 13, 34] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A016061.P9752934854176425144

namespace A016061

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9752934854176425144.Spec : Prop :=
  ∀ n, P9752934854176425144.a n = A016061 n

end A016061

/-! ## A016061.P15725024535171237571

`∑[C(Δ[n²], 2)]`
-/

namespace A016061.P15725024535171237571
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016061.P15725024535171237571

namespace A016061

/-- `∑[C(Δ[n²], 2)]` -/
def P15725024535171237571.Spec : Prop :=
  ∀ n, (P15725024535171237571.a n : ℤ) = A016061 n

end A016061

/-! ## A016061.P8784934178304486951

`∑[lcm(n, Δ[n²])]`
-/

namespace A016061.P8784934178304486951
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016061.P8784934178304486951

namespace A016061

/-- `∑[lcm(n, Δ[n²])]` -/
def P8784934178304486951.Spec : Prop :=
  ∀ n, (P8784934178304486951.a n : ℤ) = A016061 n

end A016061

/-! ## A016061.P11935263867254587611

`Δ[(n+1)*∑[C(n, 2)]]`
-/

namespace A016061.P11935263867254587611
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016061.P11935263867254587611

namespace A016061

/-- `Δ[(n+1)*∑[C(n, 2)]]` -/
def P11935263867254587611.Spec : Prop :=
  ∀ n, P11935263867254587611.a n = A016061 n

end A016061

/-! ## A016061.P7186843781237919767

`∑[∑[a(n-1)+4]]` with `a(0)=0, a(1)=3`
-/

namespace A016061.P7186843781237919767
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016061.P7186843781237919767

namespace A016061

/-- `∑[∑[a(n-1)+4]]` -/
def P7186843781237919767.Spec : Prop :=
  ∀ n, (P7186843781237919767.a n : ℤ) = A016061 n

end A016061

/-! ## A016061.P1698618429469815930

`Δ[(n+1)*C(n+1, 3)]`
-/

namespace A016061.P1698618429469815930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose (n + 1) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016061.P1698618429469815930

namespace A016061

/-- `Δ[(n+1)*C(n+1, 3)]` -/
def P1698618429469815930.Spec : Prop :=
  ∀ n, P1698618429469815930.a n = A016061 n

end A016061

/-! ## A016061.P15334130396255957553

`4*C(n+2, 3)-∑[n]`
-/

namespace A016061.P15334130396255957553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose (n + 2) 3 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016061.P15334130396255957553

namespace A016061

/-- `4*C(n+2, 3)-∑[n]` -/
def P15334130396255957553.Spec : Prop :=
  ∀ n, P15334130396255957553.a n = A016061 n

end A016061

/-! ## A016061.P7129872531869451562

`-∑[n*xor(2*n, -1)]`
-/

namespace A016061.P7129872531869451562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.xor (2 * n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016061.P7129872531869451562

namespace A016061

/-- `-∑[n*xor(2*n, -1)]` -/
def P7129872531869451562.Spec : Prop :=
  ∀ n, P7129872531869451562.a n = A016061 n

end A016061

/-! ## A016061.P3381743751957700136

`∑[lcm(2, 2*n²)]+∑[n]`
-/

namespace A016061.P3381743751957700136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (2 * n ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A016061.P3381743751957700136

namespace A016061

/-- `∑[lcm(2, 2*n²)]+∑[n]` -/
def P3381743751957700136.Spec : Prop :=
  ∀ n, (P3381743751957700136.a n : ℤ) = A016061 n

end A016061

/-! ## A016061.P109972302570737116

`∑[∑[ogf((3x+x^2)/(1-2x+x^2))]]`
-/

namespace A016061.P109972302570737116
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 1] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016061.P109972302570737116

namespace A016061

/-- `∑[∑[ogf((3x+x^2)/(1-2x+x^2))]]` -/
def P109972302570737116.Spec : Prop :=
  ∀ n, P109972302570737116.a n = A016061 n

end A016061

/-! ## A016061.P11918535226992270885

`∑[1-∑[a(n-1)-4]]` with `a(0)=1`
-/

namespace A016061.P11918535226992270885
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016061.P11918535226992270885

namespace A016061

/-- `∑[1-∑[a(n-1)-4]]` -/
def P11918535226992270885.Spec : Prop :=
  ∀ n, P11918535226992270885.a n = A016061 n

end A016061

/-! ## A016061.P16818787227842246265

`∑[2*n²]+C(n+1, 2)`
-/

namespace A016061.P16818787227842246265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 1) 2

end

end A016061.P16818787227842246265

namespace A016061

/-- `∑[2*n²]+C(n+1, 2)` -/
def P16818787227842246265.Spec : Prop :=
  ∀ n, (P16818787227842246265.a n : ℤ) = A016061 n

end A016061

/-! ## A016061.P13328985189331631315

`∑[C(2*n, 2)]+∑[2*n]`
-/

namespace A016061.P13328985189331631315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A016061.P13328985189331631315

namespace A016061

/-- `∑[C(2*n, 2)]+∑[2*n]` -/
def P13328985189331631315.Spec : Prop :=
  ∀ n, (P13328985189331631315.a n : ℤ) = A016061 n

end A016061

/-! ## A016061.P7110114297325019308

`a(n-1)+n*Δ[n²]` with `a(0)=0`
-/

namespace A016061.P7110114297325019308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A016061.P7110114297325019308

namespace A016061

/-- `a(n-1)+n*Δ[n²]` -/
def P7110114297325019308.Spec : Prop :=
  ∀ n, P7110114297325019308.a n = A016061 n

end A016061

/-! ## A016061.P18413947442077146874

`∑[lcm(2*n+1, 2*n)]/2`
-/

namespace A016061.P18413947442077146874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n + 1) (2 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A016061.P18413947442077146874

namespace A016061

/-- `∑[lcm(2*n+1, 2*n)]/2` -/
def P18413947442077146874.Spec : Prop :=
  ∀ n, P18413947442077146874.a n = (A016061 n : ℚ)

end A016061

/-! ## A016061.P17239602447972046265

`∑[2*n*or(1, 2*n)]/2`
-/

namespace A016061.P17239602447972046265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.lor 1 (2 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A016061.P17239602447972046265

namespace A016061

/-- `∑[2*n*or(1, 2*n)]/2` -/
def P17239602447972046265.Spec : Prop :=
  ∀ n, P17239602447972046265.a n = (A016061 n : ℚ)

end A016061

/-! ## A016061.P13084695011335533456

`∑[2*n*xor(1, 2*n)]/2`
-/

namespace A016061.P13084695011335533456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.xor 1 (2 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A016061.P13084695011335533456

namespace A016061

/-- `∑[2*n*xor(1, 2*n)]/2` -/
def P13084695011335533456.Spec : Prop :=
  ∀ n, P13084695011335533456.a n = (A016061 n : ℚ)

end A016061

/-! ## A016061.P5517866402490131460

`xor(1, xor(1, ∑[n*(2*n+1)]))`
-/

namespace A016061.P5517866402490131460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A016061.P5517866402490131460

namespace A016061

/-- `xor(1, xor(1, ∑[n*(2*n+1)]))` -/
def P5517866402490131460.Spec : Prop :=
  ∀ n, (P5517866402490131460.a n : ℤ) = A016061 n

end A016061

/-!
# A016062: Write down decimal expansion of Pi; divide up into chunks of minimal length so that chunks are increasing numbers and do not begin with 0.

The programs for A016062, there is no canonical definition to state claims against.
-/

/-! ## A016062.P3037185028138266227

`or(A000005(A171314(n+1)), A008829(n+1))`
-/

namespace A016062.P3037185028138266227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000005 (A171314 (n + 1)).toNat) (A008829 (n + 1))

end

end A016062.P3037185028138266227

/-!
# A016063: Inverse of 2054th cyclotomic polynomial.

The programs for A016063, there is no canonical definition to state claims against.
-/

/-! ## A016063.P14056952215385861677

`A014971(A048327(n))`
-/

namespace A016063.P14056952215385861677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014971 (A048327 n).toNat

end

end A016063.P14056952215385861677

/-! ## A016063.P11074592958648393628

`A016236(lt[1, A376308(1+n)])*(-1)^n`
-/

namespace A016063.P11074592958648393628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376308 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016236 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) * (-1) ^ n

end

end A016063.P11074592958648393628

/-! ## A016063.P3868125491988961802

`floor(A259506(n)/(A342819(n+3)²+1))^n`
-/

namespace A016063.P3868125491988961802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A259506 n : ℚ) / (A342819 (n + 3) ^ 2 + 1 : ℚ)⌋ ^ n

end

end A016063.P3868125491988961802

/-! ## A016063.P9516891562698404736

`A209229(∏[char[A047617(n+4)]+1]+1)/(-1)^n`
-/

namespace A016063.P9516891562698404736
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047617 (n + 4)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209229 (∏ j ∈ Finset.range (n + 1), f1 j + 1) : ℚ) / ((-1) ^ n : ℚ)

end

end A016063.P9516891562698404736

/-! ## A016063.P5508950741868183242

`(-1)^n*A103451(A105960(n+2))`
-/

namespace A016063.P5508950741868183242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A103451 (A105960 (n + 2)).toNat

end

end A016063.P5508950741868183242

/-! ## A016063.P17186410104874063778

`(A008864(A303694(n))%3-1)*a(n-1)` with `a(0)=1`
-/

namespace A016063.P17186410104874063778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.tmod (A008864 (A303694 n).toNat) 3 - 1) * a (n - 1)

end

end A016063.P17186410104874063778

/-!
# A016064: Smallest side lengths of almost-equilateral Heronian triangles (sides are consecutive positive integers, area is a nonnegative integer).

The programs for A016064, the canonical program `A016064.P1719532868807128248` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016064 has offset 0).

The definition of A016064 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016064.P1266339331793611549

`3+floor((2+sqrt(3))*a(n-1))` with `a(0)=1, a(1)=3, a(2)=13`
-/

namespace A016064.P1266339331793611549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 13] fun n a =>
  3 + ⌊(2 + Real.sqrt (3 : ℝ)) * (a (n - 1) : ℝ)⌋

end

end A016064.P1266339331793611549

namespace A016064

/-- `3+floor((2+sqrt(3))*a(n-1))` -/
def P1266339331793611549.Spec : Prop :=
  ∀ n, P1266339331793611549.a n = A016064 n

end A016064

/-! ## A016064.P1719532868807128248

`4*a(n-1)-a(n-2)+2` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016064

/-- `4*a(n-1)-a(n-2)+2` -/
def P1719532868807128248.Spec : Prop :=
  ∀ n, P1719532868807128248.a n = A016064 n

theorem P1719532868807128248.correct : P1719532868807128248.Spec := by
  intro n
  simp only [A016064]

end A016064

/-! ## A016064.P1090490556788833448

`A003500(n)-1`
-/

namespace A016064.P1090490556788833448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 n - 1

end

end A016064.P1090490556788833448

namespace A016064

/-- `A003500(n)-1` -/
def P1090490556788833448.Spec : Prop :=
  ∀ n, P1090490556788833448.a n = A016064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1090490556788833448.correct : P1090490556788833448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P1090490556788833448.a, A016064.P1719532868807128248.a] [A003500, A003500.P8204487719202750174.a]

end A016064

/-! ## A016064.P15373887582923105690

`2*A001075(n)-1`
-/

namespace A016064.P15373887582923105690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001075 n - 1

end

end A016064.P15373887582923105690

namespace A016064

/-- `2*A001075(n)-1` -/
def P15373887582923105690.Spec : Prop :=
  ∀ n, P15373887582923105690.a n = A016064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15373887582923105690.correct : P15373887582923105690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P15373887582923105690.a, A016064.P1719532868807128248.a] [A001075, A001075.P11337327749206570882.a]

end A016064

/-! ## A016064.P9217952316676787179

`floor((2+sqrt(3))^n)`
-/

namespace A016064.P9217952316676787179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 + Real.sqrt (3 : ℝ)) ^ n⌋

end

end A016064.P9217952316676787179

namespace A016064

/-- `floor((2+sqrt(3))^n)` -/
def P9217952316676787179.Spec : Prop :=
  ∀ n, P9217952316676787179.a n = A016064 n

end A016064

/-! ## A016064.P7528960450463499996

`∑[ogf((1-2x+3x^2)/(1-4x+x^2))]`
-/

namespace A016064.P7528960450463499996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -4, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016064.P7528960450463499996

namespace A016064

/-- `∑[ogf((1-2x+3x^2)/(1-4x+x^2))]` -/
def P7528960450463499996.Spec : Prop :=
  ∀ n, P7528960450463499996.a n = A016064 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7528960450463499996.correct : P7528960450463499996.Spec := by
  sequence_tactic Tactics.keepers_merged [A016064] [A016064.P7528960450463499996.f1, A016064.P7528960450463499996.a, A016064.P1719532868807128248.a] []

end A016064

/-! ## A016064.P9116038172688825422

`ogf((1-2x+3x^2)/(1-5x+5x^2-x^3))`
-/

namespace A016064.P9116038172688825422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -5, 5, -1] n

end

end A016064.P9116038172688825422

namespace A016064

/-- `ogf((1-2x+3x^2)/(1-5x+5x^2-x^3))` -/
def P9116038172688825422.Spec : Prop :=
  ∀ n, P9116038172688825422.a n = A016064 n

/-- Found by the tactic `generating_function`. -/
theorem P9116038172688825422.correct : P9116038172688825422.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016064, Nat.add_sub_cancel, A016064.P9116038172688825422.a, A016064.P1719532868807128248.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016064

/-! ## A016064.P17854372995248526232

`∑[ceil((sqrt(3)+2)*a(n-1))]` with `a(0)=1, a(1)=2, a(2)=10`
-/

namespace A016064.P17854372995248526232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 10] fun n f1 =>
  ⌈(Real.sqrt (3 : ℝ) + 2) * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016064.P17854372995248526232

namespace A016064

/-- `∑[ceil((sqrt(3)+2)*a(n-1))]` -/
def P17854372995248526232.Spec : Prop :=
  ∀ n, P17854372995248526232.a n = A016064 n

end A016064

/-! ## A016064.P10291338005309576581

`4*a(n-1)+2-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A016064.P10291338005309576581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 * a (n - 1) + 2 - a (n - 2)

end

end A016064.P10291338005309576581

namespace A016064

/-- `4*a(n-1)+2-a(n-2)` -/
def P10291338005309576581.Spec : Prop :=
  ∀ n, P10291338005309576581.a n = A016064 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10291338005309576581.correct : P10291338005309576581.Spec := by
  intro n
  simp only [A016064, Nat.add_sub_cancel, A016064.P10291338005309576581.a, A016064.P1719532868807128248.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A016064

/-! ## A016064.P9217957347261390164

`2-(a(n-2)-4*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A016064.P9217957347261390164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 - (a (n - 2) - 4 * a (n - 1))

end

end A016064.P9217957347261390164

namespace A016064

/-- `2-(a(n-2)-4*a(n-1))` -/
def P9217957347261390164.Spec : Prop :=
  ∀ n, P9217957347261390164.a n = A016064 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9217957347261390164.correct : P9217957347261390164.Spec := by
  sequence_tactic Tactics.keepers_merged [A016064] [A016064.P9217957347261390164.a, A016064.P1719532868807128248.a] []

end A016064

/-! ## A016064.P4205351065813393693

`2*A092184(n)+1`
-/

namespace A016064.P4205351065813393693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A092184 n + 1

end

end A016064.P4205351065813393693

namespace A016064

/-- `2*A092184(n)+1` -/
def P4205351065813393693.Spec : Prop :=
  ∀ n, P4205351065813393693.a n = A016064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4205351065813393693.correct : P4205351065813393693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P4205351065813393693.a, A016064.P1719532868807128248.a] [A092184, A092184.P3874901060963972069.a]

end A016064

/-! ## A016064.P3103070705809545259

`2*A121401(n)-3`
-/

namespace A016064.P3103070705809545259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A121401 n - 3

end

end A016064.P3103070705809545259

namespace A016064

/-- `2*A121401(n)-3` -/
def P3103070705809545259.Spec : Prop :=
  ∀ n, P3103070705809545259.a n = A016064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3103070705809545259.correct : P3103070705809545259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P3103070705809545259.a, A016064.P1719532868807128248.a] [A121401, A121401.P16705120384378547019.a]

end A016064

/-! ## A016064.P14091175620038037548

`record[or(1, A174500(n+1))]`
-/

namespace A016064.P14091175620038037548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A174500 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016064.P14091175620038037548

namespace A016064

/-- `record[or(1, A174500(n+1))]` -/
def P14091175620038037548.Spec : Prop :=
  ∀ n, P14091175620038037548.a n = A016064 n

end A016064

/-! ## A016064.P7263730096410701830

`2*A002531(2*n)-1`
-/

namespace A016064.P7263730096410701830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002531 (2 * n) - 1

end

end A016064.P7263730096410701830

namespace A016064

/-- `2*A002531(2*n)-1` -/
def P7263730096410701830.Spec : Prop :=
  ∀ n, P7263730096410701830.a n = A016064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7263730096410701830.correct : P7263730096410701830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P7263730096410701830.a, A016064.P1719532868807128248.a] [A002531, A002531.P4762918667796212619.a]

end A016064

/-! ## A016064.P6970247679669075883

`A321119(2*n)/2-1`
-/

namespace A016064.P6970247679669075883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321119 (2 * n) : ℚ) / 2 - 1

end

end A016064.P6970247679669075883

namespace A016064

/-- `A321119(2*n)/2-1` -/
def P6970247679669075883.Spec : Prop :=
  ∀ n, P6970247679669075883.a n = (A016064 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6970247679669075883.correct : P6970247679669075883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P6970247679669075883.a, A016064.P1719532868807128248.a] [A321119, A321119.P4966666294206585193.a]

end A016064

/-! ## A016064.P9197960291088735116

`2*A005246(2*n+1)-1`
-/

namespace A016064.P9197960291088735116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005246 (2 * n + 1) - 1

end

end A016064.P9197960291088735116

namespace A016064

/-- `2*A005246(2*n+1)-1` -/
def P9197960291088735116.Spec : Prop :=
  ∀ n, P9197960291088735116.a n = A016064 n

end A016064

/-! ## A016064.P17922641602640662291

`4*A133161(n)-a(n-1)` with `a(0)=1`
-/

namespace A016064.P17922641602640662291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * A133161 n - a (n - 1)

end

end A016064.P17922641602640662291

namespace A016064

/-- `4*A133161(n)-a(n-1)` -/
def P17922641602640662291.Spec : Prop :=
  ∀ n, P17922641602640662291.a n = A016064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17922641602640662291.correct : P17922641602640662291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P17922641602640662291.a, A016064.P1719532868807128248.a] [A133161, A133161.P9852779448912526366.a]

end A016064

/-! ## A016064.P7527660588495624307

`or(1, A174500(A004277(n)))`
-/

namespace A016064.P7527660588495624307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A174500 (A004277 n).toNat)

end

end A016064.P7527660588495624307

namespace A016064

/-- `or(1, A174500(A004277(n)))` -/
def P7527660588495624307.Spec : Prop :=
  ∀ n, P7527660588495624307.a n = A016064 n

end A016064

/-! ## A016064.P5428538626225848567

`A092184(n)+A001075(n)`
-/

namespace A016064.P5428538626225848567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092184 n + A001075 n

end

end A016064.P5428538626225848567

namespace A016064

/-- `A092184(n)+A001075(n)` -/
def P5428538626225848567.Spec : Prop :=
  ∀ n, P5428538626225848567.a n = A016064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5428538626225848567.correct : P5428538626225848567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P5428538626225848567.a, A016064.P1719532868807128248.a] [A001075, A001075.P11337327749206570882.a, A092184, A092184.P3874901060963972069.a]

end A016064

/-! ## A016064.P10658123738502577208

`A077236(n)-A102206(n)`
-/

namespace A016064.P10658123738502577208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077236 n - A102206 n

end

end A016064.P10658123738502577208

namespace A016064

/-- `A077236(n)-A102206(n)` -/
def P10658123738502577208.Spec : Prop :=
  ∀ n, P10658123738502577208.a n = A016064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10658123738502577208.correct : P10658123738502577208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016064] [A016064.P10658123738502577208.a, A016064.P1719532868807128248.a] [A077236, A077236.P12637168139624556619.a, A102206, A102206.P5618594336050092166.a]

end A016064

/-!
# A016065: a(n) = Sum_{k=0..n} k!*(k+1)!.

The programs for A016065, there is no canonical definition to state claims against.
-/

/-! ## A016065.P15544205423353063065

`∑[(1+n)*n!²]`
-/

namespace A016065.P15544205423353063065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * Nat.factorial n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016065.P15544205423353063065

/-! ## A016065.P2048349416251286700

`∑[(1+n)!*n!]`
-/

namespace A016065.P2048349416251286700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (1 + n) * Nat.factorial n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016065.P2048349416251286700

/-! ## A016065.P4483383238961333874

`∑[record[2*n*T(n-1,k)]]` with `a(0)=1`
-/

namespace A016065.P4483383238961333874
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 * n * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016065.P4483383238961333874

/-! ## A016065.P18381076086038974075

`∑[∏[n^ceil(atan(n))+n]]`
-/

namespace A016065.P18381076086038974075
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (⌈Real.arctan (n : ℝ)⌉ : ℤ) + (n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016065.P18381076086038974075

/-! ## A016065.P14777998125283512766

`∑[(n+1)!²/(n+1)]`
-/

namespace A016065.P14777998125283512766
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) ^ 2 : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016065.P14777998125283512766

/-!
# A016066: a(n) = round(e^(e^n)).

The programs for A016066, there is no canonical definition to state claims against.
-/

/-! ## A016066.P11873199810465542203

`round(exp(exp(n)))`
-/

namespace A016066.P11873199810465542203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.exp (Real.exp (n : ℝ)))

end

end A016066.P11873199810465542203

/-!
# A016067: Consider all ways of writing a number as p+2m^2 where p is 1 or a prime and m >= 0; sequence gives numbers that are expressible in at least 2 more ways than any smaller number.

The programs for A016067, there is no canonical definition to state claims against.
-/

/-! ## A016067.P3070772814115619531

`record[A007697(n+7)%A228466(n+7)]`
-/

namespace A016067.P3070772814115619531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007697 (n + 7)) (A228466 (n + 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016067.P3070772814115619531

/-! ## A016067.P15159116104764286038

`record[gcd(A007697(n+7), A007697(n+8))]`
-/

namespace A016067.P15159116104764286038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007697 (n + 7)) (A007697 (n + 8))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016067.P15159116104764286038

/-! ## A016067.P323956083669352456

`A007697(eq[A007697(n+1), A228466(n+2)]+1)`
-/

namespace A016067.P323956083669352456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007697 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228466 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007697 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A016067.P323956083669352456

/-!
# A016068: Inverse of 2059th cyclotomic polynomial.

The programs for A016068, there is no canonical definition to state claims against.
-/

/-! ## A016068.P6061650419847260587

`A016126(∑[A016099(2*(n+2))]+n)`
-/

namespace A016068.P6061650419847260587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016099 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016126 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A016068.P6061650419847260587

/-! ## A016068.P6118294108253084118

`A014902(A233583(1+n)-A008620(n))`
-/

namespace A016068.P6118294108253084118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014902 (A233583 (1 + n) - A008620 n).toNat

end

end A016068.P6118294108253084118

/-! ## A016068.P15814663023450042267

`A016272(comp[A198778(3*n+2)+A137579(n)])`
-/

namespace A016068.P15814663023450042267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198778 (3 * n + 2) + A137579 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016068.P15814663023450042267

/-! ## A016068.P15607806008066777390

`A016272(A015862(n)+comp[A198778(3*n+2)])`
-/

namespace A016068.P15607806008066777390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198778 (3 * n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (A015862 n + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)).toNat

end

end A016068.P15607806008066777390

/-! ## A016068.P7690176695450426650

`A016126(A348040(1+n)+n)`
-/

namespace A016068.P7690176695450426650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016126 (A348040 (1 + n) + (n : ℤ)).toNat

end

end A016068.P7690176695450426650

/-!
# A016069: Numbers k such that k^2 contains exactly 2 distinct digits.

The programs for A016069, there is no canonical definition to state claims against.
-/

/-! ## A016069.P10628560935044063691

`sqrt(A018885(n+5))`
-/

namespace A016069.P10628560935044063691
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A018885 (n + 5) : ℝ)

end

end A016069.P10628560935044063691

/-! ## A016069.P3975501286975287240

`sqrt(A235717(n+1))`
-/

namespace A016069.P3975501286975287240
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A235717 (n + 1) : ℝ)

end

end A016069.P3975501286975287240

/-! ## A016069.P13957842242795057997

`eq[2, A309432(n)]`
-/

namespace A016069.P13957842242795057997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309432 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A016069.P13957842242795057997

/-! ## A016069.P12506920131859231574

`A000194(A368049(n+1))`
-/

namespace A016069.P12506920131859231574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A368049 (n + 1)).toNat

end

end A016069.P12506920131859231574

/-!
# A016070: Numbers k such that k^2 contains exactly 2 different digits, excluding 10^m, 2*10^m, 3*10^m.

The programs for A016070, there is no canonical definition to state claims against.
-/

/-! ## A016070.P164767942103539002

`sqrt(A018884(n+4))`
-/

namespace A016070.P164767942103539002
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A018884 (n + 4) : ℝ)

end

end A016070.P164767942103539002

/-! ## A016070.P15526066513843259150

`record[A004151(A016069(n+1))]`
-/

namespace A016070.P15526066513843259150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (A016069 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016070.P15526066513843259150

/-! ## A016070.P8215808572849018803

`filter[A016069(n+1), A168184(#)]`
-/

namespace A016070.P8215808572849018803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016069 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168184 (f1 j).toNat = 1) n)

end

end A016070.P8215808572849018803

/-! ## A016070.P5167675349962282900

`record[A004151(sqrt(A235717(n+1)))]`
-/

namespace A016070.P5167675349962282900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (SequenceMachineLib.roundAway (Real.sqrt (A235717 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016070.P5167675349962282900

/-! ## A016070.P9060156683911963675

`record[A004151(sqrt(A018885(n+5)))]`
-/

namespace A016070.P9060156683911963675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (SequenceMachineLib.roundAway (Real.sqrt (A018885 (n + 5) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016070.P9060156683911963675

/-!
# A016071: Successive pattern lengths of a conjectured Busy Beaver by Uwe Schult.

The programs for A016071, there is no canonical definition to state claims against.
-/

/-! ## A016071.P2268317519052913443

`A243117(A038391(n))`
-/

namespace A016071.P2268317519052913443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243117 (A038391 n).toNat

end

end A016071.P2268317519052913443

/-! ## A016071.P10614475542984613566

`A002024(A052226(n))-A112467(n)`
-/

namespace A016071.P10614475542984613566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A052226 n).toNat - A112467 n

end

end A016071.P10614475542984613566

/-!
# A016072: Obsolete sequence of lower bounds for A028444.

The programs for A016072, there is no canonical definition to state claims against.
-/

/-! ## A016072.P10148196927905918990

`A000769(a(n-1))+2` with `a(0)=1, a(1)=4`
-/

namespace A016072.P10148196927905918990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  A000769 (a (n - 1)).toNat + 2

end

end A016072.P10148196927905918990

/-!
# A016073: Undulating squares.

The programs for A016073, there is no canonical definition to state claims against.
-/

/-! ## A016073.P10615273732350766161

`A122875(n+1)²`
-/

namespace A016073.P10615273732350766161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122875 (n + 1) ^ 2

end

end A016073.P10615273732350766161

/-! ## A016073.P11893097720263176063

`∩[A033619(n+1), n²]`
-/

namespace A016073.P11893097720263176063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033619 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A016073.P11893097720263176063

/-! ## A016073.P14645468332916782716

`A002620(2*A122875(n+1))`
-/

namespace A016073.P14645468332916782716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A122875 (n + 1)).toNat

end

end A016073.P14645468332916782716

/-! ## A016073.P18096708292314439320

`A004652(2*A122875(n+1))`
-/

namespace A016073.P18096708292314439320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (2 * A122875 (n + 1)).toNat

end

end A016073.P18096708292314439320

/-! ## A016073.P5595683384687302912

`A122875(A000027(n+1))^2`
-/

namespace A016073.P5595683384687302912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122875 (A000027 (n + 1)).toNat ^ 2

end

end A016073.P5595683384687302912

/-!
# A016074: Inverse of 2065th cyclotomic polynomial.

The programs for A016074, there is no canonical definition to state claims against.
-/

/-! ## A016074.P10714113391354813532

`A015654(n)*A015688(A351592(n))`
-/

namespace A016074.P10714113391354813532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015654 n * A015688 (A351592 n).toNat

end

end A016074.P10714113391354813532

/-!
# A016075: Expansion of 1/((1-8*x)*(1-9*x)*(1-10*x)*(1-11*x)).

The programs for A016075, the canonical program `A016075.P3746278437214922692` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016075 has offset 0).

The definition of A016075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016075.P3746278437214922692

`21*a(n-1)-110*a(n-2)+9^(n+1)-8^(n+1)` with `a(0)=1, a(1)=38`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016075

/-- `21*a(n-1)-110*a(n-2)+9^(n+1)-8^(n+1)` -/
def P3746278437214922692.Spec : Prop :=
  ∀ n, P3746278437214922692.a n = A016075 n

theorem P3746278437214922692.correct : P3746278437214922692.Spec := by
  intro n
  simp only [A016075]

end A016075

/-! ## A016075.P17187798039956173744

`Δ[A024772(n)-A024771(n)]`
-/

namespace A016075.P17187798039956173744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024772 n - A024771 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016075.P17187798039956173744

namespace A016075

/-- `Δ[A024772(n)-A024771(n)]` -/
def P17187798039956173744.Spec : Prop :=
  ∀ n, P17187798039956173744.a n = A016075 n

end A016075

/-! ## A016075.P18422654322522072555

`Δ[A025009(n)-A024999(n)]`
-/

namespace A016075.P18422654322522072555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025009 n - A024999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016075.P18422654322522072555

namespace A016075

/-- `Δ[A025009(n)-A024999(n)]` -/
def P18422654322522072555.Spec : Prop :=
  ∀ n, P18422654322522072555.a n = A016075 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18422654322522072555.correct : P18422654322522072555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016075] [A016075.P18422654322522072555.f1, A016075.P18422654322522072555.a, A016075.P3746278437214922692.a] [A024999, A024999.P12476340926576179036.a, A025009, A025009.P12734742941306305801.f1, A025009.P12734742941306305801.a, A016259, A016259.P4145220330907529218.a, A020982, A020982.P14037398491337518063.a]

end A016075

/-! ## A016075.P17144137856786293457

`2*A028196(n)-A028190(n)`
-/

namespace A016075.P17144137856786293457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028196 n - A028190 n

end

end A016075.P17144137856786293457

namespace A016075

/-- `2*A028196(n)-A028190(n)` -/
def P17144137856786293457.Spec : Prop :=
  ∀ n, P17144137856786293457.a n = A016075 n

end A016075

/-! ## A016075.P14359105389721381076

`2*A028216(n)-A028211(n)`
-/

namespace A016075.P14359105389721381076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028216 n - A028211 n

end

end A016075.P14359105389721381076

namespace A016075

/-- `2*A028216(n)-A028211(n)` -/
def P14359105389721381076.Spec : Prop :=
  ∀ n, P14359105389721381076.a n = A016075 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14359105389721381076.correct : P14359105389721381076.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016075] [A016075.P14359105389721381076.a, A016075.P3746278437214922692.a] [A028211, A028211.P10447906100485110187.a, A028216, A028216.P3173743611604398153.a]

end A016075

/-! ## A016075.P8720208841263493650

`2*A028225(n)-A028222(n)`
-/

namespace A016075.P8720208841263493650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028225 n - A028222 n

end

end A016075.P8720208841263493650

namespace A016075

/-- `2*A028225(n)-A028222(n)` -/
def P8720208841263493650.Spec : Prop :=
  ∀ n, P8720208841263493650.a n = A016075 n

end A016075

/-! ## A016075.P11184474883851793905

`A020977(n+1)-A020976(n+1)`
-/

namespace A016075.P11184474883851793905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020977 (n + 1) - A020976 (n + 1)

end

end A016075.P11184474883851793905

namespace A016075

/-- `A020977(n+1)-A020976(n+1)` -/
def P11184474883851793905.Spec : Prop :=
  ∀ n, P11184474883851793905.a n = A016075 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11184474883851793905.correct : P11184474883851793905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016075] [A016075.P11184474883851793905.a, A016075.P3746278437214922692.a] [A020976, A020976.P7934533177074195732.a, A020977, A020977.P8877902374104096923.a]

end A016075

/-! ## A016075.P5020365739739117293

`A020979(n+1)-A020977(n+1)`
-/

namespace A016075.P5020365739739117293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020979 (n + 1) - A020977 (n + 1)

end

end A016075.P5020365739739117293

namespace A016075

/-- `A020979(n+1)-A020977(n+1)` -/
def P5020365739739117293.Spec : Prop :=
  ∀ n, P5020365739739117293.a n = A016075 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5020365739739117293.correct : P5020365739739117293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016075] [A016075.P5020365739739117293.a, A016075.P3746278437214922692.a] [A020977, A020977.P8877902374104096923.a, A020979, A020979.P9921577355019025596.a]

end A016075

/-! ## A016075.P13573257690183934337

`(A020982(n+1)-A020977(n+1))/2`
-/

namespace A016075.P13573257690183934337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020982 (n + 1) - A020977 (n + 1) : ℚ) / 2

end

end A016075.P13573257690183934337

namespace A016075

/-- `(A020982(n+1)-A020977(n+1))/2` -/
def P13573257690183934337.Spec : Prop :=
  ∀ n, P13573257690183934337.a n = (A016075 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13573257690183934337.correct : P13573257690183934337.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016075] [A016075.P13573257690183934337.a, A016075.P3746278437214922692.a] [A020977, A020977.P8877902374104096923.a, A020982, A020982.P14037398491337518063.a]

end A016075

/-! ## A016075.P4123641271632123219

`A028213(n)+A028216(n)-A028210(n)`
-/

namespace A016075.P4123641271632123219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028213 n + (A028216 n - A028210 n)

end

end A016075.P4123641271632123219

namespace A016075

/-- `A028213(n)+A028216(n)-A028210(n)` -/
def P4123641271632123219.Spec : Prop :=
  ∀ n, P4123641271632123219.a n = A016075 n

end A016075

/-!
# A016076: Inverse of 2067th cyclotomic polynomial.

The programs for A016076, there is no canonical definition to state claims against.
-/

/-! ## A016076.P4261210419428024395

`A016310(n)*A305008(A132710(n))`
-/

namespace A016076.P4261210419428024395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016310 n * A305008 (A132710 n).toNat

end

end A016076.P4261210419428024395

/-! ## A016076.P17148043488583159806

`A016310(n)+A000007(A246786(n+1))`
-/

namespace A016076.P17148043488583159806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016310 n + A000007 (A246786 (n + 1)).toNat

end

end A016076.P17148043488583159806

/-! ## A016076.P16237587673348282030

`A016310(n)+A000007(A028263(2*(n+2)))`
-/

namespace A016076.P16237587673348282030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016310 n + A000007 (A028263 (2 * (n + 2))).toNat

end

end A016076.P16237587673348282030

/-! ## A016076.P3726511983558260341

`A016310(n)^A006562(A136057(3*n+4))`
-/

namespace A016076.P3726511983558260341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016310 n : ℚ) ^ (A006562 (A136057 (3 * n + 4)).toNat : ℤ)

end

end A016076.P3726511983558260341

/-! ## A016076.P4455913904014800330

`A016310(n)^A056610(∏{p}[A246786(n+1), #])`
-/

namespace A016076.P4455913904014800330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246786 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016310 n : ℚ) ^ (A056610 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p) : ℤ)

end

end A016076.P4455913904014800330

/-! ## A016076.P2463686299926428445

`A016310(n)^A070858(ceil(A246786(n+1)/2)+1)`
-/

namespace A016076.P2463686299926428445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016310 n : ℚ) ^ (A070858 (⌈(A246786 (n + 1) : ℚ) / 2⌉ + 1).toNat : ℤ)

end

end A016076.P2463686299926428445

/-! ## A016076.P16249934764583087781

`A016310(n)^∑[A246786(n+1)-A335294(n+1)]`
-/

namespace A016076.P16249934764583087781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246786 (n + 1) - A335294 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016310 n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A016076.P16249934764583087781

/-! ## A016076.P3111665698051120946

`A016310(n)*A110112(A243830(n))`
-/

namespace A016076.P3111665698051120946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016310 n * A110112 (A243830 n).toNat

end

end A016076.P3111665698051120946

/-! ## A016076.P5134450808737957441

`A016310(n)^A224511(A179787(n+1))`
-/

namespace A016076.P5134450808737957441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016310 n : ℚ) ^ (A224511 (A179787 (n + 1)).toNat : ℤ)

end

end A016076.P5134450808737957441

/-! ## A016076.P4357407574850246484

`A016310(n)*A025527(Δ[A246786(n+1)])`
-/

namespace A016076.P4357407574850246484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246786 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016310 n * A025527 (f1 (n + 1) - f1 n).toNat

end

end A016076.P4357407574850246484

/-!
# A016077: Inverse of 2068th cyclotomic polynomial.

The programs for A016077, there is no canonical definition to state claims against.
-/

/-! ## A016077.P5547777699949277794

`∑[A015043(floor(n/2))*A033999(n)]`
-/

namespace A016077.P5547777699949277794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015043 ⌊(n : ℚ) / 2⌋.toNat * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016077.P5547777699949277794

/-! ## A016077.P1781892458941167328

`(A323719(n+1)-2)*a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A016077.P1781892458941167328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (A323719 (n + 1) - 2) * a (n - 2)

end

end A016077.P1781892458941167328

/-! ## A016077.P13373248771868575889

`A015366(A098011(row(n)+1))*A015373(n)`
-/

namespace A016077.P13373248771868575889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015366 (A098011 (SequenceMachineLib.triRow n + 1)).toNat * A015373 n

end

end A016077.P13373248771868575889

/-! ## A016077.P18210960176525711040

`A008966(A344115(row(n)+1))*A016245(n)`
-/

namespace A016077.P18210960176525711040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A344115 (SequenceMachineLib.triRow n + 1)).toNat * A016245 n

end

end A016077.P18210960176525711040

/-! ## A016077.P12253322069234184142

`A056594(n)%A077594(A317088(n))`
-/

namespace A016077.P12253322069234184142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056594 n) (A077594 (A317088 n).toNat)

end

end A016077.P12253322069234184142

/-!
# A016079: Inverse of 2070th cyclotomic polynomial.

The programs for A016079, there is no canonical definition to state claims against.
-/

/-! ## A016079.P14247689750779573668

`(-1)^n*A015044(n)`
-/

namespace A016079.P14247689750779573668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015044 n

end

end A016079.P14247689750779573668

/-! ## A016079.P18154689828931772687

`A015389(A092942(n))`
-/

namespace A016079.P18154689828931772687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015389 (A092942 n).toNat

end

end A016079.P18154689828931772687

/-! ## A016079.P9140152857139057860

`A016124(n)*A166006(A278920(n+1))`
-/

namespace A016079.P9140152857139057860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016124 n * A166006 (A278920 (n + 1)).toNat

end

end A016079.P9140152857139057860

/-! ## A016079.P9609221542350686199

`A015944(n)*A016350(n)`
-/

namespace A016079.P9609221542350686199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015944 n * A016350 n

end

end A016079.P9609221542350686199

/-! ## A016079.P16091902832790670012

`A011646(n)*A016124(n)*A016155(n)`
-/

namespace A016079.P16091902832790670012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 n * A016124 n * A016155 n

end

end A016079.P16091902832790670012

/-!
# A016080: Inverse of 2071st cyclotomic polynomial.

The programs for A016080, there is no canonical definition to state claims against.
-/

/-! ## A016080.P8530461918628575655

`A014958(∑[A053602(n)%2])`
-/

namespace A016080.P8530461918628575655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053602 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014958 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016080.P8530461918628575655

/-! ## A016080.P12552529890963954024

`C(2, A326549(n))`
-/

namespace A016080.P12552529890963954024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A326549 n).toNat

end

end A016080.P12552529890963954024

/-! ## A016080.P3530456008850183945

`C(2, ∑[A326541(n)])`
-/

namespace A016080.P3530456008850183945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326541 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016080.P3530456008850183945

/-! ## A016080.P2694371958829753950

`C(2, ∑[A326543(n)])`
-/

namespace A016080.P2694371958829753950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326543 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016080.P2694371958829753950

/-! ## A016080.P14142876760149326292

`C(2, ∑[A326544(n)])`
-/

namespace A016080.P14142876760149326292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326544 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016080.P14142876760149326292

/-! ## A016080.P869393288425386222

`C(A299038(n), A326543(n))`
-/

namespace A016080.P869393288425386222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A299038 n).toNat (A326543 n).toNat

end

end A016080.P869393288425386222

/-! ## A016080.P4894591563656749422

`C(A200329(n+1), A326543(n)²)`
-/

namespace A016080.P4894591563656749422
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A200329 (n + 1)).toNat (A326543 n ^ 2).toNat

end

end A016080.P4894591563656749422

/-! ## A016080.P10688257186471258917

`C(A228572(A078898(n)), A326541(n))`
-/

namespace A016080.P10688257186471258917
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A228572 (A078898 n).toNat).toNat (A326541 n).toNat

end

end A016080.P10688257186471258917

/-! ## A016080.P1959760208571403172

`C(A001221(A362626(n+1)), A326541(n))`
-/

namespace A016080.P1959760208571403172
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001221 (A362626 (n + 1)).toNat).toNat (A326541 n).toNat

end

end A016080.P1959760208571403172

/-! ## A016080.P8377277540749679424

`C(A001221(A078898(n+2)), A326541(n))`
-/

namespace A016080.P8377277540749679424
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001221 (A078898 (n + 2)).toNat).toNat (A326541 n).toNat

end

end A016080.P8377277540749679424

/-! ## A016080.P9061525465728624919

`C(A072000(n+1), A072000(A246086(n+1)))`
-/

namespace A016080.P9061525465728624919
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A072000 (n + 1)).toNat (A072000 (A246086 (n + 1)).toNat).toNat

end

end A016080.P9061525465728624919

/-! ## A016080.P4028529601637100782

`C(2, A006918(A326458(n)))`
-/

namespace A016080.P4028529601637100782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A006918 (A326458 n).toNat).toNat

end

end A016080.P4028529601637100782

/-! ## A016080.P11543252992351972119

`C(A081603(n+2), A370804(A123108(n)))`
-/

namespace A016080.P11543252992351972119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A081603 (n + 2)).toNat (A370804 (A123108 n).toNat).toNat

end

end A016080.P11543252992351972119

/-!
# A016081: Add 4, then reverse digits; start with 3.

The programs for A016081, there is no canonical definition to state claims against.
-/

/-! ## A016081.P14499052036032066983

`A004086(4+a(n-1))` with `a(0)=3`
-/

namespace A016081.P14499052036032066983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A004086 (4 + a (n - 1)).toNat

end

end A016081.P14499052036032066983

/-!
# A016082: Add 4, then reverse the decimal digits; start with 10.

The programs for A016082, there is no canonical definition to state claims against.
-/

/-! ## A016082.P3273239567473501155

`A004086(4+a(n-1))` with `a(0)=10`
-/

namespace A016082.P3273239567473501155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  A004086 (4 + a (n - 1)).toNat

end

end A016082.P3273239567473501155

/-!
# A016083: Inverse of 2074th cyclotomic polynomial.

The programs for A016083, there is no canonical definition to state claims against.
-/

/-! ## A016083.P1745315855322647270

`(-1)^n*A015046(n)`
-/

namespace A016083.P1745315855322647270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015046 n

end

end A016083.P1745315855322647270

/-! ## A016083.P17752006120188356964

`A015046(n)*A033999(n)`
-/

namespace A016083.P17752006120188356964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015046 n * A033999 n

end

end A016083.P17752006120188356964

/-! ## A016083.P13260087356594965132

`A015046(n)*A269529(A120880(n))`
-/

namespace A016083.P13260087356594965132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015046 n * A269529 (A120880 n).toNat

end

end A016083.P13260087356594965132

/-! ## A016083.P9217725313238093329

`A015046(n)*A097807(∑[n])`
-/

namespace A016083.P9217725313238093329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015046 n * A097807 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016083.P9217725313238093329

/-! ## A016083.P12963051666346030269

`val(A062670(n+1), A324697(n+1))-a(n-1)` with `a(0)=1`
-/

namespace A016083.P12963051666346030269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.valuation (A062670 (n + 1)).toNat (A324697 (n + 1)).toNat : ℤ) - a (n - 1)

end

end A016083.P12963051666346030269

/-! ## A016083.P17852491336458195521

`A015267(n)*A015270(A342496(n))`
-/

namespace A016083.P17852491336458195521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015267 n * A015270 (A342496 n).toNat

end

end A016083.P17852491336458195521

/-! ## A016083.P16991461415267632483

`A010054(A199261(n+1))*a(n-2)` with `a(0)=1, a(1)=-1`
-/

namespace A016083.P16991461415267632483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  A010054 (A199261 (n + 1)).toNat * a (n - 2)

end

end A016083.P16991461415267632483

/-!
# A016084: a(n+1) = a(n) + its digital root.

The programs for A016084, the canonical program `A016084.P18245201934313195723` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016084 has offset 1).

The definition of A016084 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016084.P18245201934313195723

`ogf((5-4x^2+6x^3+2x^4)/(1-2x+x^2+x^3-2x^4+x^5))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016084

/-- `ogf((5-4x^2+6x^3+2x^4)/(1-2x+x^2+x^3-2x^4+x^5))` -/
def P18245201934313195723.Spec : Prop :=
  ∀ n, P18245201934313195723.a n = A016084 (n + 1)

theorem P18245201934313195723.correct : P18245201934313195723.Spec := by
  intro n
  simp only [A016084, Nat.add_sub_cancel]

end A016084

/-! ## A016084.P14569315839070266625

`(18*(n+1)-9+(-1)^(n+1))/4+3*A128834(n+1)`
-/

namespace A016084.P14569315839070266625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((18 * (n + 1) : ℤ) - 9 + (-1) ^ (n + 1) : ℚ) / 4 + (3 * A128834 (n + 1) : ℚ)

end

end A016084.P14569315839070266625

namespace A016084

/-- `(18*(n+1)-9+(-1)^(n+1))/4+3*A128834(n+1)` -/
def P14569315839070266625.Spec : Prop :=
  ∀ n, P14569315839070266625.a n = (A016084 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14569315839070266625.correct : P14569315839070266625.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016084, Nat.add_sub_cancel, A016084.P14569315839070266625.a, A016084.P18245201934313195723.a, A128834, A128834.P4430347604004376390.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 0, -4, 6, 2] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1] [1, -1, 1] [1, -1, -1, 1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016084

/-! ## A016084.P7699162782000942772

`∑[dr(2*a(n-1))]` with `a(0)=5, a(1)=5`
-/

namespace A016084.P7699162782000942772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 5] fun n f1 =>
  SequenceMachineLib.digitalRoot (2 * f1 (n - 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016084.P7699162782000942772

namespace A016084

/-- `∑[dr(2*a(n-1))]` -/
def P7699162782000942772.Spec : Prop :=
  ∀ n, (P7699162782000942772.a n : ℤ) = A016084 (n + 1)

end A016084

/-! ## A016084.P8283339739643284257

`∑[9-a(n-3)]` with `a(0)=5, a(1)=5, a(2)=1, a(3)=2`
-/

namespace A016084.P8283339739643284257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 5, 1, 2] fun n f1 =>
  9 - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016084.P8283339739643284257

namespace A016084

/-- `∑[9-a(n-3)]` -/
def P8283339739643284257.Spec : Prop :=
  ∀ n, P8283339739643284257.a n = A016084 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8283339739643284257.correct : P8283339739643284257.Spec := by
  sequence_tactic Tactics.keepers_merged [A016084] [A016084.P8283339739643284257.f1, A016084.P8283339739643284257.a, A016084.P18245201934313195723.a] []

end A016084

/-! ## A016084.P11075121890445555179

`a(n-1)+dr(a(n-1))` with `a(0)=5`
-/

namespace A016084.P11075121890445555179
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + SequenceMachineLib.digitalRoot (a (n - 1) : ℤ)

end

end A016084.P11075121890445555179

namespace A016084

/-- `a(n-1)+dr(a(n-1))` -/
def P11075121890445555179.Spec : Prop :=
  ∀ n, (P11075121890445555179.a n : ℤ) = A016084 (n + 1)

end A016084

/-! ## A016084.P3120888548149379511

`a(n-1)+a(n-1)%9` with `a(0)=5`
-/

namespace A016084.P3120888548149379511
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + a (n - 1) % 9

end

end A016084.P3120888548149379511

namespace A016084

/-- `a(n-1)+a(n-1)%9` -/
def P3120888548149379511.Spec : Prop :=
  ∀ n, (P3120888548149379511.a n : ℤ) = A016084 (n + 1)

end A016084

/-! ## A016084.P5292907982105819404

`a(n-1)--a(n-1)%9` with `a(0)=5`
-/

namespace A016084.P5292907982105819404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) - Int.tmod (-a (n - 1)) 9

end

end A016084.P5292907982105819404

namespace A016084

/-- `a(n-1)--a(n-1)%9` -/
def P5292907982105819404.Spec : Prop :=
  ∀ n, P5292907982105819404.a n = A016084 (n + 1)

end A016084

/-! ## A016084.P13753659698323925335

`∑[A154529(n)]+4`
-/

namespace A016084.P13753659698323925335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154529 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A016084.P13753659698323925335

namespace A016084

/-- `∑[A154529(n)]+4` -/
def P13753659698323925335.Spec : Prop :=
  ∀ n, P13753659698323925335.a n = A016084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13753659698323925335.correct : P13753659698323925335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016084] [A016084.P13753659698323925335.f1, A016084.P13753659698323925335.a, A016084.P18245201934313195723.a] [A154529, A154529.P17304074432521253088.a]

end A016084

/-! ## A016084.P8977848726383735849

`∑[A007953(2*a(n-1))]` with `a(0)=5, a(1)=5`
-/

namespace A016084.P8977848726383735849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 5] fun n f1 =>
  A007953 (2 * f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016084.P8977848726383735849

namespace A016084

/-- `∑[A007953(2*a(n-1))]` -/
def P8977848726383735849.Spec : Prop :=
  ∀ n, P8977848726383735849.a n = A016084 (n + 1)

end A016084

/-! ## A016084.P5832167767487326109

`∑[A154529(xor(n, A000007(n)))]`
-/

namespace A016084.P5832167767487326109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154529 (Int.xor (n : ℤ) (A000007 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016084.P5832167767487326109

namespace A016084

/-- `∑[A154529(xor(n, A000007(n)))]` -/
def P5832167767487326109.Spec : Prop :=
  ∀ n, P5832167767487326109.a n = A016084 (n + 1)

end A016084

/-! ## A016084.P5473671932288393716

`A146501(n)+A007612(n+1)`
-/

namespace A016084.P5473671932288393716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146501 n + A007612 (n + 1)

end

end A016084.P5473671932288393716

namespace A016084

/-- `A146501(n)+A007612(n+1)` -/
def P5473671932288393716.Spec : Prop :=
  ∀ n, P5473671932288393716.a n = A016084 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5473671932288393716.correct : P5473671932288393716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016084, Nat.add_sub_cancel, A016084.P5473671932288393716.a, A016084.P18245201934313195723.a, A007612, A007612.P16174081075036260108.a, A146501, A146501.P8636145526918608047.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 0, -4, 6, 2] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [4, 4, -1, 2] [1, -1, 0, 1, -1] [1, -1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1, 3, 4] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016084

/-! ## A016084.P5940410981955520429

`A132708(n)+A056020(n+1)`
-/

namespace A016084.P5940410981955520429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132708 n + A056020 (n + 1)

end

end A016084.P5940410981955520429

namespace A016084

/-- `A132708(n)+A056020(n+1)` -/
def P5940410981955520429.Spec : Prop :=
  ∀ n, P5940410981955520429.a n = A016084 (n + 1)

end A016084

/-! ## A016084.P3748683774742433977

`∑[A146501(n+2)]-2`
-/

namespace A016084.P3748683774742433977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146501 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A016084.P3748683774742433977

namespace A016084

/-- `∑[A146501(n+2)]-2` -/
def P3748683774742433977.Spec : Prop :=
  ∀ n, P3748683774742433977.a n = A016084 (n + 1)

end A016084

/-! ## A016084.P16764686788388942509

`A153130(n+2)+A007612(n+1)`
-/

namespace A016084.P16764686788388942509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153130 (n + 2) + A007612 (n + 1)

end

end A016084.P16764686788388942509

namespace A016084

/-- `A153130(n+2)+A007612(n+1)` -/
def P16764686788388942509.Spec : Prop :=
  ∀ n, P16764686788388942509.a n = A016084 (n + 1)

end A016084

/-! ## A016084.P1900669923121789441

`A029898(n+3)+A007612(n+1)`
-/

namespace A016084.P1900669923121789441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029898 (n + 3) + A007612 (n + 1)

end

end A016084.P1900669923121789441

namespace A016084

/-- `A029898(n+3)+A007612(n+1)` -/
def P1900669923121789441.Spec : Prop :=
  ∀ n, P1900669923121789441.a n = A016084 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1900669923121789441.correct : P1900669923121789441.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016084, Nat.add_sub_cancel, A016084.P1900669923121789441.a, A016084.P18245201934313195723.a, A007612, A007612.P16174081075036260108.a, A029898, A029898.P18338770899237512004.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 0, -4, 6, 2] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 1, 3, 4] [1, -1, 0, 1, -1] [1, -1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1, 3, 4] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016084

/-! ## A016084.P204553972678623984

`A130917(n+2)+A029898(n+3)`
-/

namespace A016084.P204553972678623984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130917 (n + 2) + A029898 (n + 3)

end

end A016084.P204553972678623984

namespace A016084

/-- `A130917(n+2)+A029898(n+3)` -/
def P204553972678623984.Spec : Prop :=
  ∀ n, P204553972678623984.a n = A016084 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P204553972678623984.correct : P204553972678623984.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016084, Nat.add_sub_cancel, A016084.P204553972678623984.a, A016084.P18245201934313195723.a, A029898, A029898.P18338770899237512004.a, A130917, A130917.P9891177339964175213.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 0, -4, 6, 2] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 1, 3, 4] [1, -1, 0, 1, -1] [1, -1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 1, 2, 1, 5] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016084

/-! ## A016084.P17105733338068976924

`A007612(n+1)+Δ[A007612(n+3)]`
-/

namespace A016084.P17105733338068976924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007612 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007612 (n + 1) + (f1 (n + 1) - f1 n)

end

end A016084.P17105733338068976924

namespace A016084

/-- `A007612(n+1)+Δ[A007612(n+3)]` -/
def P17105733338068976924.Spec : Prop :=
  ∀ n, P17105733338068976924.a n = A016084 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17105733338068976924.correct : P17105733338068976924.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016084, Nat.add_sub_cancel, A016084.P17105733338068976924.f1, A016084.P17105733338068976924.a, A016084.P18245201934313195723.a, A007612, A007612.P16174081075036260108.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 0, -4, 6, 2] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 1, 3, 4] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 1, 3, 4] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1, 3, 4] [1, -2, 1, 1, -2, 1] [1] [1, -2, 1, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016084

/-! ## A016084.P614475899274145263

`A146501(n+8)+a(n-1)` with `a(0)=5`
-/

namespace A016084.P614475899274145263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A146501 (n + 8) + a (n - 1)

end

end A016084.P614475899274145263

namespace A016084

/-- `A146501(n+8)+a(n-1)` -/
def P614475899274145263.Spec : Prop :=
  ∀ n, P614475899274145263.a n = A016084 (n + 1)

end A016084

/-! ## A016084.P2576968011997187473

`A064806(a(n-1))` with `a(0)=5`
-/

namespace A016084.P2576968011997187473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A064806 (a (n - 1)).toNat

end

end A016084.P2576968011997187473

namespace A016084

/-- `A064806(a(n-1))` -/
def P2576968011997187473.Spec : Prop :=
  ∀ n, P2576968011997187473.a n = A016084 (n + 1)

end A016084

/-! ## A016084.P13276400502390964763

`A277547(a(n-1))+a(n-1)` with `a(0)=5`
-/

namespace A016084.P13276400502390964763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A277547 (a (n - 1)).toNat + a (n - 1)

end

end A016084.P13276400502390964763

namespace A016084

/-- `A277547(a(n-1))+a(n-1)` -/
def P13276400502390964763.Spec : Prop :=
  ∀ n, P13276400502390964763.a n = A016084 (n + 1)

end A016084

/-!
# A016085: a(1) = 1; a(n+1) = floor((sum{k=1 to n} a(k)^3)^(1/3)).

The programs for A016085, there is no canonical definition to state claims against.
-/

/-! ## A016085.P17059340079679875100

`ceil(Δ[root(A243735(n+1), 3)])`
-/

namespace A016085.P17059340079679875100
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A243735 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A016085.P17059340079679875100

/-! ## A016085.P14335668156257164036

`round(A083844(n+1)/A182780(n))`
-/

namespace A016085.P14335668156257164036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A083844 (n + 1) : ℚ) / (A182780 n : ℚ))

end

end A016085.P14335668156257164036

/-!
# A016086: Inverse of 2077th cyclotomic polynomial.

The programs for A016086, there is no canonical definition to state claims against.
-/

/-! ## A016086.P12275156932116112001

`A015090(A248227(n+1)+A107078(n+1))`
-/

namespace A016086.P12275156932116112001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015090 (A248227 (n + 1) + A107078 (n + 1)).toNat

end

end A016086.P12275156932116112001

/-! ## A016086.P2482428537983493518

`A014262(floor((n+2)/3)%A197299(n+1))`
-/

namespace A016086.P2482428537983493518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014262 (Int.tmod ⌊(n + 2 : ℚ) / 3⌋ (A197299 (n + 1))).toNat

end

end A016086.P2482428537983493518

/-! ## A016086.P15561884421001304013

`round(sqrt(1/sqrt(A376661(n))))`
-/

namespace A016086.P15561884421001304013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (1 / Real.sqrt (A376661 n : ℝ)))

end

end A016086.P15561884421001304013

/-! ## A016086.P923118692664912412

`C(2, round(root(A196105(n+1), 4)))`
-/

namespace A016086.P923118692664912412
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (SequenceMachineLib.roundAway ((A196105 (n + 1) : ℝ) ^ (1 / (4 : ℝ)))).toNat

end

end A016086.P923118692664912412

/-! ## A016086.P4144077763808138251

`round(2/log(A175141(n+4)+1))`
-/

namespace A016086.P4144077763808138251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / Real.log (A175141 (n + 4) + 1 : ℝ))

end

end A016086.P4144077763808138251

/-! ## A016086.P4827530716800896485

`A015952(A353847(n+1))`
-/

namespace A016086.P4827530716800896485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015952 (A353847 (n + 1)).toNat

end

end A016086.P4827530716800896485

/-! ## A016086.P6580163736352010602

`C(2, A006983(A361110(n+1)))`
-/

namespace A016086.P6580163736352010602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A006983 (A361110 (n + 1)).toNat).toNat

end

end A016086.P6580163736352010602

/-! ## A016086.P16493264070783464552

`val(A395899(A035115(n+5)), 2)`
-/

namespace A016086.P16493264070783464552
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A395899 (A035115 (n + 5)).toNat).toNat 2

end

end A016086.P16493264070783464552

/-! ## A016086.P2191767265649516129

`A376583(A178502(n+1)-n)`
-/

namespace A016086.P2191767265649516129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376583 (A178502 (n + 1) - (n : ℤ)).toNat

end

end A016086.P2191767265649516129

/-! ## A016086.P9950689757724275707

`A247889(A333228(n+1)-n)`
-/

namespace A016086.P9950689757724275707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247889 (A333228 (n + 1) - (n : ℤ)).toNat

end

end A016086.P9950689757724275707

/-!
# A016088: a(n) = smallest prime p such that Sum_{primes q = 2, ..., p} 1/q exceeds n.

The programs for A016088, there is no canonical definition to state claims against.
-/

/-! ## A016088.P2371507990361077934

`A103592(∑[A103609(n)+1])`
-/

namespace A016088.P2371507990361077934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103592 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016088.P2371507990361077934

/-!
# A016089: Numbers n such that n divides n-th Lucas number A000032(n).

The programs for A016089, there is no canonical definition to state claims against.
-/

/-! ## A016089.P7993287486457250884

`lt[A213060(n+1), 1]+1`
-/

namespace A016089.P7993287486457250884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213060 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A016089.P7993287486457250884

/-! ## A016089.P18135635541934229315

`A286956(Δ[3^n])`
-/

namespace A016089.P18135635541934229315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286956 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A016089.P18135635541934229315

/-! ## A016089.P3280783474535521325

`Δ[A334998(3^n)]`
-/

namespace A016089.P3280783474535521325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334998 (3 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016089.P3280783474535521325

/-!
# A016090: a(n) = 16^(5^n) mod 10^n: Automorphic numbers ending in digit 6, with repetitions.

The programs for A016090, there is no canonical definition to state claims against.
-/

/-! ## A016090.P4715626420084387543

`A216093(1+n)+1`
-/

namespace A016090.P4715626420084387543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216093 (1 + n) + 1

end

end A016090.P4715626420084387543

/-! ## A016090.P3967701340697544738

`2^(n+1)*A214883(n+1)`
-/

namespace A016090.P3967701340697544738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) * A214883 (n + 1)

end

end A016090.P3967701340697544738

/-! ## A016090.P14096069997670181440

`∑[A011557(n)*A018248(n)]`
-/

namespace A016090.P14096069997670181440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n * A018248 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016090.P14096069997670181440

/-! ## A016090.P4242793548368033755

`∑[A011557(n)*A091663(n)]+1`
-/

namespace A016090.P4242793548368033755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n * A091663 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A016090.P4242793548368033755

/-! ## A016090.P13492817384322514460

`2*A214883(n+1)*A000079(n)`
-/

namespace A016090.P13492817384322514460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A214883 (n + 1) * A000079 n

end

end A016090.P13492817384322514460

/-! ## A016090.P710888462710358679

`lcm(A000079(A214881(n+1)), A214883(n+1))`
-/

namespace A016090.P710888462710358679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 (A214881 (n + 1)).toNat) (A214883 (n + 1))

end

end A016090.P710888462710358679

/-! ## A016090.P15266476761553459540

`A000533(n+1)-A007185(n+1)`
-/

namespace A016090.P15266476761553459540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000533 (n + 1) - A007185 (n + 1)

end

end A016090.P15266476761553459540

/-! ## A016090.P7934403186189534567

`A038444(A000124(n))-A007185(n+1)`
-/

namespace A016090.P7934403186189534567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038444 (A000124 n).toNat - A007185 (n + 1)

end

end A016090.P7934403186189534567

/-!
# A016091: Expansion of 1/((1-8x)(1-9x)(1-10x)(1-12x)).

The programs for A016091, the canonical program `A016091.P1287992440763834131` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016091 has offset 0).

The definition of A016091 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016091.P1287992440763834131

`22*a(n-1)-120*a(n-2)+9^(n+1)-8^(n+1)` with `a(0)=1, a(1)=39`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016091

/-- `22*a(n-1)-120*a(n-2)+9^(n+1)-8^(n+1)` -/
def P1287992440763834131.Spec : Prop :=
  ∀ n, P1287992440763834131.a n = A016091 n

theorem P1287992440763834131.correct : P1287992440763834131.Spec := by
  intro n
  simp only [A016091]

end A016091

/-! ## A016091.P1386469781439989610

`A020978(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A016091.P1386469781439989610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020978 n + 10 * a (n - 1)

end

end A016091.P1386469781439989610

namespace A016091

/-- `A020978(n)+10*a(n-1)` -/
def P1386469781439989610.Spec : Prop :=
  ∀ n, P1386469781439989610.a n = A016091 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1386469781439989610.correct : P1386469781439989610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016091] [A016091.P1386469781439989610.a, A016091.P1287992440763834131.a] [A020978, A020978.P7583788856405194188.a]

end A016091

/-! ## A016091.P13218456171736197507

`Δ[A025031(n)-A025007(n)]`
-/

namespace A016091.P13218456171736197507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025031 n - A025007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016091.P13218456171736197507

namespace A016091

/-- `Δ[A025031(n)-A025007(n)]` -/
def P13218456171736197507.Spec : Prop :=
  ∀ n, P13218456171736197507.a n = A016091 n

end A016091

/-! ## A016091.P12631275067397259896

`(A016092(n)+A016075(n))/2`
-/

namespace A016091.P12631275067397259896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016092 n + A016075 n : ℚ) / 2

end

end A016091.P12631275067397259896

namespace A016091

/-- `(A016092(n)+A016075(n))/2` -/
def P12631275067397259896.Spec : Prop :=
  ∀ n, P12631275067397259896.a n = (A016091 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12631275067397259896.correct : P12631275067397259896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016091] [A016091.P12631275067397259896.a, A016091.P1287992440763834131.a] [A016075, A016075.P3746278437214922692.a, A016092, A016092.P7247468160926463278.a]

end A016091

/-! ## A016091.P10265023399492764748

`2*A016092(n)-A016093(n)`
-/

namespace A016091.P10265023399492764748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016092 n - A016093 n

end

end A016091.P10265023399492764748

namespace A016091

/-- `2*A016092(n)-A016093(n)` -/
def P10265023399492764748.Spec : Prop :=
  ∀ n, P10265023399492764748.a n = A016091 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10265023399492764748.correct : P10265023399492764748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016091] [A016091.P10265023399492764748.a, A016091.P1287992440763834131.a] [A016092, A016092.P7247468160926463278.a, A016093, A016093.P10427901554248386448.a]

end A016091

/-! ## A016091.P9901664351969941156

`2*A028162(n)-A028155(n)`
-/

namespace A016091.P9901664351969941156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028162 n - A028155 n

end

end A016091.P9901664351969941156

namespace A016091

/-- `2*A028162(n)-A028155(n)` -/
def P9901664351969941156.Spec : Prop :=
  ∀ n, P9901664351969941156.a n = A016091 n

end A016091

/-! ## A016091.P15180221934624199988

`2*A028214(n)-A028210(n)`
-/

namespace A016091.P15180221934624199988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028214 n - A028210 n

end

end A016091.P15180221934624199988

namespace A016091

/-- `2*A028214(n)-A028210(n)` -/
def P15180221934624199988.Spec : Prop :=
  ∀ n, P15180221934624199988.a n = A016091 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15180221934624199988.correct : P15180221934624199988.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016091] [A016091.P15180221934624199988.a, A016091.P1287992440763834131.a] [A028210, A028210.P1955904657294203338.a, A028214, A028214.P12842155142514489788.a]

end A016091

/-! ## A016091.P7272318432520558511

`2*A028217(n)-A028212(n)`
-/

namespace A016091.P7272318432520558511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028217 n - A028212 n

end

end A016091.P7272318432520558511

namespace A016091

/-- `2*A028217(n)-A028212(n)` -/
def P7272318432520558511.Spec : Prop :=
  ∀ n, P7272318432520558511.a n = A016091 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7272318432520558511.correct : P7272318432520558511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016091] [A016091.P7272318432520558511.a, A016091.P1287992440763834131.a] [A028212, A028212.P546716606322109463.a, A028217, A028217.P8628126247521870589.a, A020983, A020983.P1877655808977654242.a]

end A016091

/-! ## A016091.P4976831105858366536

`A020980(n+1)-A020978(n+1)`
-/

namespace A016091.P4976831105858366536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020980 (n + 1) - A020978 (n + 1)

end

end A016091.P4976831105858366536

namespace A016091

/-- `A020980(n+1)-A020978(n+1)` -/
def P4976831105858366536.Spec : Prop :=
  ∀ n, P4976831105858366536.a n = A016091 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4976831105858366536.correct : P4976831105858366536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016091] [A016091.P4976831105858366536.a, A016091.P1287992440763834131.a] [A020978, A020978.P7583788856405194188.a, A020980, A020980.P9511233741445216713.a]

end A016091

/-! ## A016091.P14648035823039065842

`A020983(n+1)-A020980(n+1)`
-/

namespace A016091.P14648035823039065842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020983 (n + 1) - A020980 (n + 1)

end

end A016091.P14648035823039065842

namespace A016091

/-- `A020983(n+1)-A020980(n+1)` -/
def P14648035823039065842.Spec : Prop :=
  ∀ n, P14648035823039065842.a n = A016091 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14648035823039065842.correct : P14648035823039065842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016091] [A016091.P14648035823039065842.a, A016091.P1287992440763834131.a] [A020980, A020980.P9511233741445216713.a, A020983, A020983.P1877655808977654242.a]

end A016091

/-!
# A016092: Expansion of 1/((1-8*x)*(1-9*x)*(1-11*x)*(1-12*x)).

The programs for A016092, the canonical program `A016092.P7247468160926463278` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016092 has offset 0).

The definition of A016092 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016092.P7247468160926463278

`23*a(n-1)-132*a(n-2)+9^(n+1)-8^(n+1)` with `a(0)=1, a(1)=40`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016092

/-- `23*a(n-1)-132*a(n-2)+9^(n+1)-8^(n+1)` -/
def P7247468160926463278.Spec : Prop :=
  ∀ n, P7247468160926463278.a n = A016092 n

theorem P7247468160926463278.correct : P7247468160926463278.Spec := by
  intro n
  simp only [A016092]

end A016092

/-! ## A016092.P1671698986797182089

`A020978(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A016092.P1671698986797182089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020978 n + 11 * a (n - 1)

end

end A016092.P1671698986797182089

namespace A016092

/-- `A020978(n)+11*a(n-1)` -/
def P1671698986797182089.Spec : Prop :=
  ∀ n, P1671698986797182089.a n = A016092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1671698986797182089.correct : P1671698986797182089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016092] [A016092.P1671698986797182089.a, A016092.P7247468160926463278.a] [A020978, A020978.P7583788856405194188.a]

end A016092

/-! ## A016092.P10559541080065630185

`Δ[A024778(n)-A024772(n)]`
-/

namespace A016092.P10559541080065630185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024778 n - A024772 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016092.P10559541080065630185

namespace A016092

/-- `Δ[A024778(n)-A024772(n)]` -/
def P10559541080065630185.Spec : Prop :=
  ∀ n, P10559541080065630185.a n = A016092 n

end A016092

/-! ## A016092.P305830843537929775

`2*A016091(n)-A016075(n)`
-/

namespace A016092.P305830843537929775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016091 n - A016075 n

end

end A016092.P305830843537929775

namespace A016092

/-- `2*A016091(n)-A016075(n)` -/
def P305830843537929775.Spec : Prop :=
  ∀ n, P305830843537929775.a n = A016092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P305830843537929775.correct : P305830843537929775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016092] [A016092.P305830843537929775.a, A016092.P7247468160926463278.a] [A016075, A016075.P3746278437214922692.a, A016091, A016091.P1287992440763834131.a]

end A016092

/-! ## A016092.P10234258905449443916

`(A016094(n)+A016075(n))/2`
-/

namespace A016092.P10234258905449443916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016094 n + A016075 n : ℚ) / 2

end

end A016092.P10234258905449443916

namespace A016092

/-- `(A016094(n)+A016075(n))/2` -/
def P10234258905449443916.Spec : Prop :=
  ∀ n, P10234258905449443916.a n = (A016092 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10234258905449443916.correct : P10234258905449443916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016092] [A016092.P10234258905449443916.a, A016092.P7247468160926463278.a] [A016075, A016075.P3746278437214922692.a, A016094, A016094.P3583084386443143259.a]

end A016092

/-! ## A016092.P12821943199156086474

`(A016093(n)+A016091(n))/2`
-/

namespace A016092.P12821943199156086474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016093 n + A016091 n : ℚ) / 2

end

end A016092.P12821943199156086474

namespace A016092

/-- `(A016093(n)+A016091(n))/2` -/
def P12821943199156086474.Spec : Prop :=
  ∀ n, P12821943199156086474.a n = (A016092 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12821943199156086474.correct : P12821943199156086474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016092] [A016092.P12821943199156086474.a, A016092.P7247468160926463278.a] [A016091, A016091.P1287992440763834131.a, A016093, A016093.P10427901554248386448.a]

end A016092

/-! ## A016092.P15172237724127933838

`2*A016093(n)-A016094(n)`
-/

namespace A016092.P15172237724127933838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016093 n - A016094 n

end

end A016092.P15172237724127933838

namespace A016092

/-- `2*A016093(n)-A016094(n)` -/
def P15172237724127933838.Spec : Prop :=
  ∀ n, P15172237724127933838.a n = A016092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15172237724127933838.correct : P15172237724127933838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016092] [A016092.P15172237724127933838.a, A016092.P7247468160926463278.a] [A016093, A016093.P10427901554248386448.a, A016094, A016094.P3583084386443143259.a]

end A016092

/-! ## A016092.P8755783925279423353

`2*A028215(n)-A028211(n)`
-/

namespace A016092.P8755783925279423353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028215 n - A028211 n

end

end A016092.P8755783925279423353

namespace A016092

/-- `2*A028215(n)-A028211(n)` -/
def P8755783925279423353.Spec : Prop :=
  ∀ n, P8755783925279423353.a n = A016092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8755783925279423353.correct : P8755783925279423353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016092] [A016092.P8755783925279423353.a, A016092.P7247468160926463278.a] [A028211, A028211.P10447906100485110187.a, A028215, A028215.P6533713413062877434.a]

end A016092

/-! ## A016092.P6752446682099466635

`2*A028224(n)-A028221(n)`
-/

namespace A016092.P6752446682099466635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028224 n - A028221 n

end

end A016092.P6752446682099466635

namespace A016092

/-- `2*A028224(n)-A028221(n)` -/
def P6752446682099466635.Spec : Prop :=
  ∀ n, P6752446682099466635.a n = A016092 n

end A016092

/-! ## A016092.P5732313684096055279

`2*A028227(n)-A028224(n)`
-/

namespace A016092.P5732313684096055279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028227 n - A028224 n

end

end A016092.P5732313684096055279

namespace A016092

/-- `2*A028227(n)-A028224(n)` -/
def P5732313684096055279.Spec : Prop :=
  ∀ n, P5732313684096055279.a n = A016092 n

end A016092

/-!
# A016093: Expansion of 1/((1-8*x)*(1-10*x)*(1-11*x)*(1-12*x)).

The programs for A016093, the canonical program `A016093.P10427901554248386448` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016093 has offset 0).

The definition of A016093 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016093.P10427901554248386448

`23*a(n-1)-132*a(n-2)+5*10^n-4*8^n` with `a(0)=1, a(1)=41`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016093

/-- `23*a(n-1)-132*a(n-2)+5*10^n-4*8^n` -/
def P10427901554248386448.Spec : Prop :=
  ∀ n, P10427901554248386448.a n = A016093 n

theorem P10427901554248386448.correct : P10427901554248386448.Spec := by
  intro n
  simp only [A016093]

end A016093

/-! ## A016093.P5533576825844876598

`Δ[A025008(n)-A025007(n)]`
-/

namespace A016093.P5533576825844876598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025008 n - A025007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016093.P5533576825844876598

namespace A016093

/-- `Δ[A025008(n)-A025007(n)]` -/
def P5533576825844876598.Spec : Prop :=
  ∀ n, P5533576825844876598.a n = A016093 n

end A016093

/-! ## A016093.P11605088014840379793

`2*A016092(n)-A016091(n)`
-/

namespace A016093.P11605088014840379793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016092 n - A016091 n

end

end A016093.P11605088014840379793

namespace A016093

/-- `2*A016092(n)-A016091(n)` -/
def P11605088014840379793.Spec : Prop :=
  ∀ n, P11605088014840379793.a n = A016093 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11605088014840379793.correct : P11605088014840379793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016093] [A016093.P11605088014840379793.a, A016093.P10427901554248386448.a] [A016091, A016091.P1287992440763834131.a, A016092, A016092.P7247468160926463278.a]

end A016093

/-! ## A016093.P9838609660744412004

`2*A028164(n)-A028158(n)`
-/

namespace A016093.P9838609660744412004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028164 n - A028158 n

end

end A016093.P9838609660744412004

namespace A016093

/-- `2*A028164(n)-A028158(n)` -/
def P9838609660744412004.Spec : Prop :=
  ∀ n, P9838609660744412004.a n = A016093 n

end A016093

/-! ## A016093.P14839918428278074764

`2*A028199(n)-A028194(n)`
-/

namespace A016093.P14839918428278074764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028199 n - A028194 n

end

end A016093.P14839918428278074764

namespace A016093

/-- `2*A028199(n)-A028194(n)` -/
def P14839918428278074764.Spec : Prop :=
  ∀ n, P14839918428278074764.a n = A016093 n

end A016093

/-! ## A016093.P4694131646610335210

`2*A028219(n)-A028215(n)`
-/

namespace A016093.P4694131646610335210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028219 n - A028215 n

end

end A016093.P4694131646610335210

namespace A016093

/-- `2*A028219(n)-A028215(n)` -/
def P4694131646610335210.Spec : Prop :=
  ∀ n, P4694131646610335210.a n = A016093 n

end A016093

/-! ## A016093.P5888501369003779209

`A020980(n+1)-A020979(n+1)`
-/

namespace A016093.P5888501369003779209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020980 (n + 1) - A020979 (n + 1)

end

end A016093.P5888501369003779209

namespace A016093

/-- `A020980(n+1)-A020979(n+1)` -/
def P5888501369003779209.Spec : Prop :=
  ∀ n, P5888501369003779209.a n = A016093 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5888501369003779209.correct : P5888501369003779209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016093] [A016093.P5888501369003779209.a, A016093.P10427901554248386448.a] [A020979, A020979.P9921577355019025596.a, A020980, A020980.P9511233741445216713.a]

end A016093

/-! ## A016093.P7389221562990593042

`A020981(n+1)-A020980(n+1)`
-/

namespace A016093.P7389221562990593042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020981 (n + 1) - A020980 (n + 1)

end

end A016093.P7389221562990593042

namespace A016093

/-- `A020981(n+1)-A020980(n+1)` -/
def P7389221562990593042.Spec : Prop :=
  ∀ n, P7389221562990593042.a n = A016093 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7389221562990593042.correct : P7389221562990593042.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016093] [A016093.P7389221562990593042.a, A016093.P10427901554248386448.a] [A020980, A020980.P9511233741445216713.a, A020981, A020981.P481391324345930960.a]

end A016093

/-! ## A016093.P11905313289056346672

`(A020981(n+1)-A020979(n+1))/2`
-/

namespace A016093.P11905313289056346672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020981 (n + 1) - A020979 (n + 1) : ℚ) / 2

end

end A016093.P11905313289056346672

namespace A016093

/-- `(A020981(n+1)-A020979(n+1))/2` -/
def P11905313289056346672.Spec : Prop :=
  ∀ n, P11905313289056346672.a n = (A016093 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11905313289056346672.correct : P11905313289056346672.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016093] [A016093.P11905313289056346672.a, A016093.P10427901554248386448.a] [A020979, A020979.P9921577355019025596.a, A020981, A020981.P481391324345930960.a]

end A016093

/-! ## A016093.P11587783021645867482

`10*a(n-1)+A020981(n)+A000007(n)` with `a(0)=1`
-/

namespace A016093.P11587783021645867482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + (A020981 n + A000007 n)

end

end A016093.P11587783021645867482

namespace A016093

/-- `10*a(n-1)+A020981(n)+A000007(n)` -/
def P11587783021645867482.Spec : Prop :=
  ∀ n, P11587783021645867482.a n = A016093 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11587783021645867482.correct : P11587783021645867482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016093] [A016093.P11587783021645867482.a, A016093.P10427901554248386448.a] [A000007, A000007.P6599383543502402472.a, A020981, A020981.P481391324345930960.a]

end A016093

/-!
# A016094: Expansion of 1/((1-9*x)*(1-10*x)*(1-11*x)*(1-12*x)).

The programs for A016094, the canonical program `A016094.P3583084386443143259` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016094 has offset 0).

The definition of A016094 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016094.P3583084386443143259

`23*a(n-1)-132*a(n-2)+10^(n+1)-9^(n+1)` with `a(0)=1, a(1)=42`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016094

/-- `23*a(n-1)-132*a(n-2)+10^(n+1)-9^(n+1)` -/
def P3583084386443143259.Spec : Prop :=
  ∀ n, P3583084386443143259.a n = A016094 n

theorem P3583084386443143259.correct : P3583084386443143259.Spec := by
  intro n
  simp only [A016094]

end A016094

/-! ## A016094.P9438291314493094435

`Δ[A025031(n)-A025009(n)]`
-/

namespace A016094.P9438291314493094435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025031 n - A025009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016094.P9438291314493094435

namespace A016094

/-- `Δ[A025031(n)-A025009(n)]` -/
def P9438291314493094435.Spec : Prop :=
  ∀ n, P9438291314493094435.a n = A016094 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9438291314493094435.correct : P9438291314493094435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016094] [A016094.P9438291314493094435.f1, A016094.P9438291314493094435.a, A016094.P3583084386443143259.a] [A025009, A025009.P12734742941306305801.f1, A025009.P12734742941306305801.a, A025031, A025031.P6300144614068062351.a, A016263, A016263.P7684716094559499683.a, A020982, A020982.P14037398491337518063.a]

end A016094

/-! ## A016094.P15611948983446872229

`2*A016092(n)-A016075(n)`
-/

namespace A016094.P15611948983446872229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016092 n - A016075 n

end

end A016094.P15611948983446872229

namespace A016094

/-- `2*A016092(n)-A016075(n)` -/
def P15611948983446872229.Spec : Prop :=
  ∀ n, P15611948983446872229.a n = A016094 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15611948983446872229.correct : P15611948983446872229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016094] [A016094.P15611948983446872229.a, A016094.P3583084386443143259.a] [A016075, A016075.P3746278437214922692.a, A016092, A016092.P7247468160926463278.a]

end A016094

/-! ## A016094.P5664474794159502198

`2*A016093(n)-A016092(n)`
-/

namespace A016094.P5664474794159502198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016093 n - A016092 n

end

end A016094.P5664474794159502198

namespace A016094

/-- `2*A016093(n)-A016092(n)` -/
def P5664474794159502198.Spec : Prop :=
  ∀ n, P5664474794159502198.a n = A016094 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5664474794159502198.correct : P5664474794159502198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016094] [A016094.P5664474794159502198.a, A016094.P3583084386443143259.a] [A016092, A016092.P7247468160926463278.a, A016093, A016093.P10427901554248386448.a]

end A016094

/-! ## A016094.P17357511573304125713

`2*A028219(n)-A028216(n)`
-/

namespace A016094.P17357511573304125713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028219 n - A028216 n

end

end A016094.P17357511573304125713

namespace A016094

/-- `2*A028219(n)-A028216(n)` -/
def P17357511573304125713.Spec : Prop :=
  ∀ n, P17357511573304125713.a n = A016094 n

end A016094

/-! ## A016094.P10106226417634719325

`A020983(n+1)-A020982(n+1)`
-/

namespace A016094.P10106226417634719325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020983 (n + 1) - A020982 (n + 1)

end

end A016094.P10106226417634719325

namespace A016094

/-- `A020983(n+1)-A020982(n+1)` -/
def P10106226417634719325.Spec : Prop :=
  ∀ n, P10106226417634719325.a n = A016094 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10106226417634719325.correct : P10106226417634719325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016094] [A016094.P10106226417634719325.a, A016094.P3583084386443143259.a] [A020982, A020982.P14037398491337518063.a, A020983, A020983.P1877655808977654242.a]

end A016094

/-! ## A016094.P3884447700154172291

`A020984(n+1)-A020983(n+1)`
-/

namespace A016094.P3884447700154172291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020984 (n + 1) - A020983 (n + 1)

end

end A016094.P3884447700154172291

namespace A016094

/-- `A020984(n+1)-A020983(n+1)` -/
def P3884447700154172291.Spec : Prop :=
  ∀ n, P3884447700154172291.a n = A016094 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3884447700154172291.correct : P3884447700154172291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016094] [A016094.P3884447700154172291.a, A016094.P3583084386443143259.a] [A020983, A020983.P1877655808977654242.a, A020984, A020984.P15929729813084616417.a]

end A016094

/-! ## A016094.P8409339893942282872

`(A020984(n+1)-A020982(n+1))/2`
-/

namespace A016094.P8409339893942282872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020984 (n + 1) - A020982 (n + 1) : ℚ) / 2

end

end A016094.P8409339893942282872

namespace A016094

/-- `(A020984(n+1)-A020982(n+1))/2` -/
def P8409339893942282872.Spec : Prop :=
  ∀ n, P8409339893942282872.a n = (A016094 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P8409339893942282872.correct : P8409339893942282872.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016094] [A016094.P8409339893942282872.a, A016094.P3583084386443143259.a] [A020982, A020982.P14037398491337518063.a, A020984, A020984.P15929729813084616417.a]

end A016094

/-! ## A016094.P17954220226429720468

`A016091(n)+A016093(n)-A016075(n)`
-/

namespace A016094.P17954220226429720468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016091 n + (A016093 n - A016075 n)

end

end A016094.P17954220226429720468

namespace A016094

/-- `A016091(n)+A016093(n)-A016075(n)` -/
def P17954220226429720468.Spec : Prop :=
  ∀ n, P17954220226429720468.a n = A016094 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17954220226429720468.correct : P17954220226429720468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016094] [A016094.P17954220226429720468.a, A016094.P3583084386443143259.a] [A016075, A016075.P3746278437214922692.a, A016091, A016091.P1287992440763834131.a, A016093, A016093.P10427901554248386448.a]

end A016094

/-! ## A016094.P1284556256820573395

`A016092(n)+A016093(n)-A016091(n)`
-/

namespace A016094.P1284556256820573395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016092 n + (A016093 n - A016091 n)

end

end A016094.P1284556256820573395

namespace A016094

/-- `A016092(n)+A016093(n)-A016091(n)` -/
def P1284556256820573395.Spec : Prop :=
  ∀ n, P1284556256820573395.a n = A016094 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1284556256820573395.correct : P1284556256820573395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016094] [A016094.P1284556256820573395.a, A016094.P3583084386443143259.a] [A016091, A016091.P1287992440763834131.a, A016092, A016092.P7247468160926463278.a, A016093, A016093.P10427901554248386448.a]

end A016094

/-!
# A016095: Triangular array T(n,k) read by rows, where T(n,k) = coefficient of x^n*y^k in 1/(1-x-y-(x+y)^2).

The programs for A016095, the canonical program `A016095.P11942965357993844135` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016095 has offset 0).

The definition of A016095 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016095.P16928591760035989860

`T(n-1,k)+T(n-1,k-1)+T(n-2,k)+2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1`
-/

namespace A016095.P16928591760035989860
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n + 2 * SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A016095.P16928591760035989860

namespace A016095

/-- `T(n-1,k)+T(n-1,k-1)+T(n-2,k)+2*T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P16928591760035989860.Spec : Prop :=
  ∀ n, (P16928591760035989860.a n : ℤ) = A016095 n

end A016095

/-! ## A016095.P11942965357993844135

`A000045(row(n)+1)*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A016095

/-- `A000045(row(n)+1)*C(row(n), col(n))` -/
def P11942965357993844135.Spec : Prop :=
  ∀ n, P11942965357993844135.a n = A016095 n

theorem P11942965357993844135.correct : P11942965357993844135.Spec := by
  intro n
  simp only [A016095]

end A016095

/-! ## A016095.P18322488069235966722

`T(n-1,k)+T(n-1,k-1)+T(row(n)-2, col(n)-2)+T(n-2,k)+2*T(n-2,k-1)` with `a(0)=1`
-/

namespace A016095.P18322488069235966722
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) + SequenceMachineLib.triUp2 a n + 2 * SequenceMachineLib.triUp2Left a n)

end

end A016095.P18322488069235966722

namespace A016095

/-- `T(n-1,k)+T(n-1,k-1)+T(row(n)-2, col(n)-2)+T(n-2,k)+2*T(n-2,k-1)` -/
def P18322488069235966722.Spec : Prop :=
  ∀ n, (P18322488069235966722.a n : ℤ) = A016095 n

end A016095

/-! ## A016095.P8312352926488822374

`T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)+T(n-1,k)+T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1`
-/

namespace A016095.P8312352926488822374
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2Left a n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2))

end

end A016095.P8312352926488822374

namespace A016095

/-- `T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)+T(n-1,k)+T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P8312352926488822374.Spec : Prop :=
  ∀ n, (P8312352926488822374.a n : ℤ) = A016095 n

end A016095

/-! ## A016095.P2098082150585718269

`A131410(n+1)*C(row(n), col(n))`
-/

namespace A016095.P2098082150585718269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131410 (n + 1) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A016095.P2098082150585718269

namespace A016095

/-- `A131410(n+1)*C(row(n), col(n))` -/
def P2098082150585718269.Spec : Prop :=
  ∀ n, P2098082150585718269.a n = A016095 n

end A016095

/-! ## A016095.P3843543431123263838

`A007318(n)*A131410(n+1)`
-/

namespace A016095.P3843543431123263838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A131410 (n + 1)

end

end A016095.P3843543431123263838

namespace A016095

/-- `A007318(n)*A131410(n+1)` -/
def P3843543431123263838.Spec : Prop :=
  ∀ n, P3843543431123263838.a n = A016095 n

end A016095

/-! ## A016095.P8738849498965442860

`A007318(n)*A000045(∑[char[∑[n]]])`
-/

namespace A016095.P8738849498965442860
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A000045 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016095.P8738849498965442860

namespace A016095

/-- `A007318(n)*A000045(∑[char[∑[n]]])` -/
def P8738849498965442860.Spec : Prop :=
  ∀ n, P8738849498965442860.a n = A016095 n

end A016095

/-! ## A016095.P10424668909474238369

`A000045(row(n)+1)*A007318(n)`
-/

namespace A016095.P10424668909474238369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.triRow n + 1) * A007318 n

end

end A016095.P10424668909474238369

namespace A016095

/-- `A000045(row(n)+1)*A007318(n)` -/
def P10424668909474238369.Spec : Prop :=
  ∀ n, P10424668909474238369.a n = A016095 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P10424668909474238369.correct : P10424668909474238369.Spec := by
  sequence_tactic Tactics.offset_window_closers [A016095] [A016095.P10424668909474238369.a, A016095.P11942965357993844135.a] []

end A016095

/-! ## A016095.P1123541230096165291

`A007318(n)*A036355(A057944(n))`
-/

namespace A016095.P1123541230096165291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A036355 (A057944 n).toNat

end

end A016095.P1123541230096165291

namespace A016095

/-- `A007318(n)*A036355(A057944(n))` -/
def P1123541230096165291.Spec : Prop :=
  ∀ n, P1123541230096165291.a n = A016095 n

end A016095

/-! ## A016095.P5684332613358796584

`A007318(n)*A123231(A131507(n))`
-/

namespace A016095.P5684332613358796584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A123231 (A131507 n).toNat

end

end A016095.P5684332613358796584

namespace A016095

/-- `A007318(n)*A123231(A131507(n))` -/
def P5684332613358796584.Spec : Prop :=
  ∀ n, P5684332613358796584.a n = A016095 n

end A016095

/-! ## A016095.P15594502762042771933

`(A014473(n)+1)*A000045(A002024(n+1))`
-/

namespace A016095.P15594502762042771933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A000045 (A002024 (n + 1)).toNat

end

end A016095.P15594502762042771933

namespace A016095

/-- `(A014473(n)+1)*A000045(A002024(n+1))` -/
def P15594502762042771933.Spec : Prop :=
  ∀ n, P15594502762042771933.a n = A016095 n

end A016095

/-! ## A016095.P14601827641507110917

`A007318(n)*A212804(A002024(n+1)+1)`
-/

namespace A016095.P14601827641507110917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A212804 (A002024 (n + 1) + 1).toNat

end

end A016095.P14601827641507110917

namespace A016095

/-- `A007318(n)*A212804(A002024(n+1)+1)` -/
def P14601827641507110917.Spec : Prop :=
  ∀ n, P14601827641507110917.a n = A016095 n

end A016095

/-! ## A016095.P16594886541734045800

`A000045(A007401(n+1)-n)*A007318(n)`
-/

namespace A016095.P16594886541734045800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A007401 (n + 1) - (n : ℤ)).toNat * A007318 n

end

end A016095.P16594886541734045800

namespace A016095

/-- `A000045(A007401(n+1)-n)*A007318(n)` -/
def P16594886541734045800.Spec : Prop :=
  ∀ n, P16594886541734045800.a n = A016095 n

end A016095

/-! ## A016095.P1788039133253655683

`ceil(A134059(n)/3)*A000045(A002024(n+1))`
-/

namespace A016095.P1788039133253655683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A000045 (A002024 (n + 1)).toNat

end

end A016095.P1788039133253655683

namespace A016095

/-- `ceil(A134059(n)/3)*A000045(A002024(n+1))` -/
def P1788039133253655683.Spec : Prop :=
  ∀ n, P1788039133253655683.a n = A016095 n

end A016095

/-! ## A016095.P5739160104374416613

`ceil(A134059(n)/3)*A000045(A003056(n)+1)`
-/

namespace A016095.P5739160104374416613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A000045 (A003056 n + 1).toNat

end

end A016095.P5739160104374416613

namespace A016095

/-- `ceil(A134059(n)/3)*A000045(A003056(n)+1)` -/
def P5739160104374416613.Spec : Prop :=
  ∀ n, P5739160104374416613.a n = A016095 n

end A016095

/-! ## A016095.P15075095160938496635

`ceil(A135087(n)/4)*A000045(A002024(n+1))`
-/

namespace A016095.P15075095160938496635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135087 n : ℚ) / 4⌉ * A000045 (A002024 (n + 1)).toNat

end

end A016095.P15075095160938496635

namespace A016095

/-- `ceil(A135087(n)/4)*A000045(A002024(n+1))` -/
def P15075095160938496635.Spec : Prop :=
  ∀ n, P15075095160938496635.a n = A016095 n

end A016095

/-! ## A016095.P2204248239894380846

`ceil(A135089(n)/5)*A000045(A002024(n+1))`
-/

namespace A016095.P2204248239894380846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135089 n : ℚ) / 5⌉ * A000045 (A002024 (n + 1)).toNat

end

end A016095.P2204248239894380846

namespace A016095

/-- `ceil(A135089(n)/5)*A000045(A002024(n+1))` -/
def P2204248239894380846.Spec : Prop :=
  ∀ n, P2204248239894380846.a n = A016095 n

end A016095

/-! ## A016095.P1305649361427508363

`A134059(A028310(n))/3*A000045(A002024(n+1))`
-/

namespace A016095.P1305649361427508363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A000045 (A002024 (n + 1)).toNat : ℚ)

end

end A016095.P1305649361427508363

namespace A016095

/-- `A134059(A028310(n))/3*A000045(A002024(n+1))` -/
def P1305649361427508363.Spec : Prop :=
  ∀ n, P1305649361427508363.a n = (A016095 n : ℚ)

end A016095

/-! ## A016095.P11447936131121023728

`(A285118(n)+A285116(n))*A000045(A002024(n+1))`
-/

namespace A016095.P11447936131121023728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A000045 (A002024 (n + 1)).toNat

end

end A016095.P11447936131121023728

namespace A016095

/-- `(A285118(n)+A285116(n))*A000045(A002024(n+1))` -/
def P11447936131121023728.Spec : Prop :=
  ∀ n, P11447936131121023728.a n = A016095 n

end A016095

/-! ## A016095.P8763297692523659026

`A007318(n)*A094436(A025581(n)+n)`
-/

namespace A016095.P8763297692523659026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A094436 (A025581 n + (n : ℤ)).toNat

end

end A016095.P8763297692523659026

namespace A016095

/-- `A007318(n)*A094436(A025581(n)+n)` -/
def P8763297692523659026.Spec : Prop :=
  ∀ n, P8763297692523659026.a n = A016095 n

end A016095

/-!
# A016096: a(n+1) = a(n) + sum of its digits, with a(1) = 9.

The programs for A016096, the canonical program `A016096.P6894083767046586145` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016096 has offset 1).

The definition of A016096 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016096.P6894083767046586145

`A062028(a(n-1))` with `a(0)=9`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A016096

/-- `A062028(a(n-1))` -/
def P6894083767046586145.Spec : Prop :=
  ∀ n, P6894083767046586145.a n = A016096 (n + 1)

theorem P6894083767046586145.correct : P6894083767046586145.Spec := by
  intro n
  simp only [A016096, Nat.add_sub_cancel]

end A016096

/-! ## A016096.P16984618424564768600

`A160931(a(n-1)-1)+1` with `a(0)=9`
-/

namespace A016096.P16984618424564768600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  A160931 (a (n - 1) - 1).toNat + 1

end

end A016096.P16984618424564768600

namespace A016096

/-- `A160931(a(n-1)-1)+1` -/
def P16984618424564768600.Spec : Prop :=
  ∀ n, P16984618424564768600.a n = A016096 (n + 1)

end A016096

/-! ## A016096.P2168171095397611430

`A160939(a(n-1)+1)-1` with `a(0)=9`
-/

namespace A016096.P2168171095397611430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  A160939 (a (n - 1) + 1).toNat - 1

end

end A016096.P2168171095397611430

namespace A016096

/-- `A160939(a(n-1)+1)-1` -/
def P2168171095397611430.Spec : Prop :=
  ∀ n, P2168171095397611430.a n = A016096 (n + 1)

end A016096

/-! ## A016096.P18151995988733813393

`A007953(a(n-1))+a(n-1)` with `a(0)=9`
-/

namespace A016096.P18151995988733813393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  A007953 (a (n - 1)).toNat + a (n - 1)

end

end A016096.P18151995988733813393

namespace A016096

/-- `A007953(a(n-1))+a(n-1)` -/
def P18151995988733813393.Spec : Prop :=
  ∀ n, P18151995988733813393.a n = A016096 (n + 1)

end A016096

/-! ## A016096.P17332911820351701856

`eq[9, A036233(n+1)]+1`
-/

namespace A016096.P17332911820351701856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036233 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A016096.P17332911820351701856

namespace A016096

/-- `eq[9, A036233(n+1)]+1` -/
def P17332911820351701856.Spec : Prop :=
  ∀ n, (P17332911820351701856.a n : ℤ) = A016096 (n + 1)

end A016096

/-! ## A016096.P14052493798376003276

`record[A181761(A028242(n)+1)]`
-/

namespace A016096.P14052493798376003276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181761 (A028242 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016096.P14052493798376003276

namespace A016096

/-- `record[A181761(A028242(n)+1)]` -/
def P14052493798376003276.Spec : Prop :=
  ∀ n, P14052493798376003276.a n = A016096 (n + 1)

end A016096

/-! ## A016096.P6984105158521188568

`record[A181761(A106249(n)+1)]`
-/

namespace A016096.P6984105158521188568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181761 (A106249 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016096.P6984105158521188568

namespace A016096

/-- `record[A181761(A106249(n)+1)]` -/
def P6984105158521188568.Spec : Prop :=
  ∀ n, P6984105158521188568.a n = A016096 (n + 1)

end A016096

/-! ## A016096.P9831384784170743183

`record[A181761(A106249(A165754(n)))]`
-/

namespace A016096.P9831384784170743183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181761 (A106249 (A165754 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016096.P9831384784170743183

namespace A016096

/-- `record[A181761(A106249(A165754(n)))]` -/
def P9831384784170743183.Spec : Prop :=
  ∀ n, P9831384784170743183.a n = A016096 (n + 1)

end A016096

/-! ## A016096.P1428200853830357365

`record[A181761(A153152(A292576(n+1)))]`
-/

namespace A016096.P1428200853830357365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181761 (A153152 (A292576 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016096.P1428200853830357365

namespace A016096

/-- `record[A181761(A153152(A292576(n+1)))]` -/
def P1428200853830357365.Spec : Prop :=
  ∀ n, P1428200853830357365.a n = A016096 (n + 1)

end A016096

/-! ## A016096.P5016290586735639812

`abs(record[Δ[A181761(n+1)]])`
-/

namespace A016096.P5016290586735639812
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181761 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A016096.P5016290586735639812

namespace A016096

/-- `abs(record[Δ[A181761(n+1)]])` -/
def P5016290586735639812.Spec : Prop :=
  ∀ n, P5016290586735639812.a n = A016096 (n + 1)

end A016096

/-! ## A016096.P8606504922788697761

`record[A181761(A165754(n)+1)]`
-/

namespace A016096.P8606504922788697761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181761 (A165754 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016096.P8606504922788697761

namespace A016096

/-- `record[A181761(A165754(n)+1)]` -/
def P8606504922788697761.Spec : Prop :=
  ∀ n, P8606504922788697761.a n = A016096 (n + 1)

end A016096

/-!
# A016098: Number of crossing set partitions of {1,2,...,n}.

The programs for A016098, the canonical program `A016098.P1495864246209069602` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016098 has offset 0).

The definition of A016098 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016098.P1495864246209069602

`A000110(n)-A000108(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A016098

/-- `A000110(n)-A000108(n)` -/
def P1495864246209069602.Spec : Prop :=
  ∀ n, P1495864246209069602.a n = A016098 n

theorem P1495864246209069602.correct : P1495864246209069602.Spec := by
  intro n
  simp only [A016098]

end A016098

/-! ## A016098.P16229130119616237519

`∑{#}[n, C(n, #)*A247491(#)]`
-/

namespace A016098.P16229130119616237519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A247491 k

end

end A016098.P16229130119616237519

namespace A016098

/-- `∑{#}[n, C(n, #)*A247491(#)]` -/
def P16229130119616237519.Spec : Prop :=
  ∀ n, P16229130119616237519.a n = A016098 n

end A016098

/-! ## A016098.P15209378693911734456

`A000110(n)-∑{#}[n, C(n, #)²]/(n+1)`
-/

namespace A016098.P15209378693911734456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000110 n : ℚ) - ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2 : ℕ) : ℚ) / (n + 1 : ℚ)

end

end A016098.P15209378693911734456

namespace A016098

/-- `A000110(n)-∑{#}[n, C(n, #)²]/(n+1)` -/
def P15209378693911734456.Spec : Prop :=
  ∀ n, P15209378693911734456.a n = (A016098 n : ℚ)

end A016098

/-! ## A016098.P6123026529488521502

`A247494(n)+A247491(n)`
-/

namespace A016098.P6123026529488521502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247494 n + A247491 n

end

end A016098.P6123026529488521502

namespace A016098

/-- `A247494(n)+A247491(n)` -/
def P6123026529488521502.Spec : Prop :=
  ∀ n, P6123026529488521502.a n = A016098 n

/-- Found by the tactic `unfold_references`. -/
theorem P6123026529488521502.correct : P6123026529488521502.Spec := by
  intro n
  simp only [A016098, Nat.add_sub_cancel, A016098.P6123026529488521502.a, A016098.P1495864246209069602.a, A000108, A000108.P17551949696095299361.a, A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A247491, A247491.P5670175357708063769.a, A247494, A247494.P1483494344126608208.a, A000296, A000296.P2064178811544797702.f1, A000296.P2064178811544797702.a, A005043, A005043.P11838040305800302990.a, A001006, A001006.P11199602840237397285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A016098

/-! ## A016098.P1604549887392577254

`A000110(n)-abs(A168491(n))`
-/

namespace A016098.P1604549887392577254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n - |A168491 n|

end

end A016098.P1604549887392577254

namespace A016098

/-- `A000110(n)-abs(A168491(n))` -/
def P1604549887392577254.Spec : Prop :=
  ∀ n, P1604549887392577254.a n = A016098 n

end A016098

/-! ## A016098.P6352135944953878649

`abs(A292935(n))-A000108(n)`
-/

namespace A016098.P6352135944953878649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A292935 n| - A000108 n

end

end A016098.P6352135944953878649

namespace A016098

/-- `abs(A292935(n))-A000108(n)` -/
def P6352135944953878649.Spec : Prop :=
  ∀ n, P6352135944953878649.a n = A016098 n

end A016098

/-! ## A016098.P18212212993587680846

`A011971(∑[n])-A000108(n)`
-/

namespace A016098.P18212212993587680846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (∑ j ∈ Finset.range (n + 1), f1 j) - A000108 n

end

end A016098.P18212212993587680846

namespace A016098

/-- `A011971(∑[n])-A000108(n)` -/
def P18212212993587680846.Spec : Prop :=
  ∀ n, P18212212993587680846.a n = A016098 n

end A016098

/-! ## A016098.P18055231004060547969

`A095149(∑[n])-A000108(n)`
-/

namespace A016098.P18055231004060547969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (∑ j ∈ Finset.range (n + 1), f1 j) - A000108 n

end

end A016098.P18055231004060547969

namespace A016098

/-- `A095149(∑[n])-A000108(n)` -/
def P18055231004060547969.Spec : Prop :=
  ∀ n, P18055231004060547969.a n = A016098 n

end A016098

/-! ## A016098.P13211634917397236136

`A108087(∑[n])-A000108(n)`
-/

namespace A016098.P13211634917397236136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108087 (∑ j ∈ Finset.range (n + 1), f1 j) - A000108 n

end

end A016098.P13211634917397236136

namespace A016098

/-- `A108087(∑[n])-A000108(n)` -/
def P13211634917397236136.Spec : Prop :=
  ∀ n, P13211634917397236136.a n = A016098 n

end A016098

/-! ## A016098.P4430435708784440610

`A123081(∑[n])-A000108(n)`
-/

namespace A016098.P4430435708784440610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123081 (∑ j ∈ Finset.range (n + 1), f1 j) - A000108 n

end

end A016098.P4430435708784440610

namespace A016098

/-- `A123081(∑[n])-A000108(n)` -/
def P4430435708784440610.Spec : Prop :=
  ∀ n, P4430435708784440610.a n = A016098 n

end A016098

/-!
# A016099: Inverse of 2090th cyclotomic polynomial.

The programs for A016099, there is no canonical definition to state claims against.
-/

/-! ## A016099.P18425772547393636894

`(-1)^n*A015054(n)`
-/

namespace A016099.P18425772547393636894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015054 n

end

end A016099.P18425772547393636894

/-! ## A016099.P4893473031938081040

`A015054(n)*A033999(n)`
-/

namespace A016099.P4893473031938081040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015054 n * A033999 n

end

end A016099.P4893473031938081040

/-! ## A016099.P15853605086155058084

`A015054(n)/A033999(n)^A004767(n)`
-/

namespace A016099.P15853605086155058084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015054 n : ℚ) / (A033999 n : ℚ) ^ (A004767 n : ℤ)

end

end A016099.P15853605086155058084

/-! ## A016099.P2942849406792764032

`A016359(A055964(n))`
-/

namespace A016099.P2942849406792764032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016359 (A055964 n).toNat

end

end A016099.P2942849406792764032

