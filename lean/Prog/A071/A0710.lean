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
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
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
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A071000: Numbers m such that the denominator of Sum_{k=1..m} 1/gcd(m,k) equals m.

The programs for A071000, the canonical program `A071000.P4044688624235870522` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071000 has offset 1).

The definition of A071000 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071000.P4044688624235870522

`comp[A070999(n+1)-1]+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A071000

/-- `comp[A070999(n+1)-1]+1` -/
def P4044688624235870522.Spec : Prop :=
  ∀ n, (P4044688624235870522.a n : ℤ) = A071000 (n + 1)

theorem P4044688624235870522.correct : P4044688624235870522.Spec := by
  intro n
  simp only [A071000, Nat.add_sub_cancel]

end A071000

/-! ## A071000.P11790522267646155775

`record[A333696(1+n)]`
-/

namespace A071000.P11790522267646155775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333696 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A071000.P11790522267646155775

namespace A071000

/-- `record[A333696(1+n)]` -/
def P11790522267646155775.Spec : Prop :=
  ∀ n, P11790522267646155775.a n = A071000 (n + 1)

end A071000

/-! ## A071000.P16205346343472763790

`lt[n, A333696(n+1)]+1`
-/

namespace A071000.P16205346343472763790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333696 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A071000.P16205346343472763790

namespace A071000

/-- `lt[n, A333696(n+1)]+1` -/
def P16205346343472763790.Spec : Prop :=
  ∀ n, (P16205346343472763790.a n : ℤ) = A071000 (n + 1)

end A071000

/-! ## A071000.P7050210751576339125

`eq[1, gcd(n, A057660(abs(1-n)+1))]`
-/

namespace A071000.P7050210751576339125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A057660 (|1 - (n : ℤ)| + 1).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A071000.P7050210751576339125

namespace A071000

/-- `eq[1, gcd(n, A057660(abs(1-n)+1))]` -/
def P7050210751576339125.Spec : Prop :=
  ∀ n, (P7050210751576339125.a n : ℤ) = A071000 (n + 1)

end A071000

/-! ## A071000.P7606345892442087512

`eq[1, gcd(n+1, A057660(n+1))]+1`
-/

namespace A071000.P7606345892442087512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A057660 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A071000.P7606345892442087512

namespace A071000

/-- `eq[1, gcd(n+1, A057660(n+1))]+1` -/
def P7606345892442087512.Spec : Prop :=
  ∀ n, (P7606345892442087512.a n : ℤ) = A071000 (n + 1)

end A071000

/-! ## A071000.P12623439530036969440

`eq[n, A333696(A028310(n))]`
-/

namespace A071000.P12623439530036969440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333696 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A071000.P12623439530036969440

namespace A071000

/-- `eq[n, A333696(A028310(n))]` -/
def P12623439530036969440.Spec : Prop :=
  ∀ n, (P12623439530036969440.a n : ℤ) = A071000 (n + 1)

end A071000

/-! ## A071000.P14289938674694838878

`record[(n+1)/gcd(A061019(n+1), A086148(n+1))]`
-/

namespace A071000.P14289938674694838878
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (A061019 (n + 1)) (A086148 (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A071000.P14289938674694838878

namespace A071000

/-- `record[(n+1)/gcd(A061019(n+1), A086148(n+1))]` -/
def P14289938674694838878.Spec : Prop :=
  ∀ n, P14289938674694838878.a n = (A071000 (n + 1) : ℚ)

end A071000

/-! ## A071000.P4040441160666382893

`record[sqrt(A294650((n+1)²))]`
-/

namespace A071000.P4040441160666382893
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A294650 ((n + 1) ^ 2) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A071000.P4040441160666382893

namespace A071000

/-- `record[sqrt(A294650((n+1)²))]` -/
def P4040441160666382893.Spec : Prop :=
  ∀ n, P4040441160666382893.a n = (A071000 (n + 1) : ℝ)

end A071000

/-! ## A071000.P14545037437170818129

`sqrt(record[A294650(n^ceil(atan(n)))])`
-/

namespace A071000.P14545037437170818129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294650 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌈Real.arctan (n : ℝ)⌉ : ℤ))).toNat

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A071000.P14545037437170818129

namespace A071000

/-- `sqrt(record[A294650(n^ceil(atan(n)))])` -/
def P14545037437170818129.Spec : Prop :=
  ∀ n, P14545037437170818129.a n = (A071000 (n + 1) : ℝ)

end A071000

/-! ## A071000.P549811911688079435

`A000188(record[A294650((n+1)²)])`
-/

namespace A071000.P549811911688079435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294650 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A071000.P549811911688079435

namespace A071000

/-- `A000188(record[A294650((n+1)²)])` -/
def P549811911688079435.Spec : Prop :=
  ∀ n, P549811911688079435.a n = A071000 (n + 1)

end A071000

/-!
# A071001: Binary expansion of Gamma(3/4).

The programs for A071001, there is no canonical definition to state claims against.
-/

/-! ## A071001.P7524040578270373050

`A010060(A183407(n+1)+A007088(n))`
-/

namespace A071001.P7524040578270373050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A183407 (n + 1) + A007088 n).toNat

end

end A071001.P7524040578270373050

/-! ## A071001.P15685059537375138377

`A004601(or(A062964(n+1), A278454(3*n+5)))`
-/

namespace A071001.P15685059537375138377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004601 (Int.lor (A062964 (n + 1)) (A278454 (3 * n + 5))).toNat

end

end A071001.P15685059537375138377

/-! ## A071001.P15891451978638804475

`A286419(A168659(2*n+3)+A005381(2*(n+1)))`
-/

namespace A071001.P15891451978638804475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286419 (A168659 (2 * n + 3) + A005381 (2 * (n + 1))).toNat

end

end A071001.P15891451978638804475

/-! ## A071001.P5674613237227189588

`A273665(∑[A393594(n+1)+2])%2`
-/

namespace A071001.P5674613237227189588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393594 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273665 (∑ j ∈ Finset.range (n + 1), f1 j).toNat) 2

end

end A071001.P5674613237227189588

/-! ## A071001.P17728871266377654285

`A194677(A172442(n+2))`
-/

namespace A071001.P17728871266377654285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194677 (A172442 (n + 2)).toNat

end

end A071001.P17728871266377654285

/-!
# A071002: Binary expansion of Gamma(1/4).

The programs for A071002, there is no canonical definition to state claims against.
-/

/-! ## A071002.P4057689592323129120

`A055088(A016012(n+1)*A053277(n))`
-/

namespace A071002.P4057689592323129120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055088 (A016012 (n + 1) * A053277 n).toNat

end

end A071002.P4057689592323129120

/-!
# A071004: Binary expansion of AGM(1,sqrt(2)) where AGM(x,y) denotes the arithmetic-geometric mean of (x,y).

The programs for A071004, there is no canonical definition to state claims against.
-/

/-! ## A071004.P962262943530994779

`A284391(A112798(2*(n+2))^A286364(n+1))`
-/

namespace A071004.P962262943530994779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284391 (SequenceMachineLib.roundAway ((A112798 (2 * (n + 2)) : ℚ) ^ (A286364 (n + 1) : ℤ))).toNat

end

end A071004.P962262943530994779

/-! ## A071004.P14536073262896317624

`char[A049310(A384544(n+1))+n]`
-/

namespace A071004.P14536073262896317624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 (A384544 (n + 1)).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A071004.P14536073262896317624

/-! ## A071004.P6968401006198320637

`A071028(A286350(n)%∑[A153037(n)])`
-/

namespace A071004.P6968401006198320637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153037 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071028 (Int.tmod (A286350 n) (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A071004.P6968401006198320637

/-! ## A071004.P15697410423293293250

`A010060(or(A004912(n+1), A103032(n+1)))`
-/

namespace A071004.P15697410423293293250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Int.lor (A004912 (n + 1)) (A103032 (n + 1))).toNat

end

end A071004.P15697410423293293250

/-! ## A071004.P4834344846777781761

`and(A001222(2*n+5), A109571(A000040(n+1)))`
-/

namespace A071004.P4834344846777781761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001222 (2 * n + 5)) (A109571 (A000040 (n + 1)).toNat)

end

end A071004.P4834344846777781761

/-!
# A071005: Binary expansion of Pi/3 (A019670).

The programs for A071005, the canonical program `A071005.P15843254188629186847` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071005 has offset 1).

The definition of A071005 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071005.P15843254188629186847

`floor(2^n*π/3)%2`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071005

/-- `floor(2^n*π/3)%2` -/
def P15843254188629186847.Spec : Prop :=
  ∀ n, P15843254188629186847.a n = A071005 (n + 1)

theorem P15843254188629186847.correct : P15843254188629186847.Spec := by
  intro n
  simp only [A071005, Nat.add_sub_cancel]

end A071005

/-! ## A071005.P10623341299673597579

`and(char[A378865(3*n+4)], A304714(2*n+5))`
-/

namespace A071005.P10623341299673597579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378865 (3 * n + 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A304714 (2 * n + 5))

end

end A071005.P10623341299673597579

namespace A071005

/-- `and(char[A378865(3*n+4)], A304714(2*n+5))` -/
def P10623341299673597579.Spec : Prop :=
  ∀ n, P10623341299673597579.a n = A071005 (n + 1)

end A071005

/-! ## A071005.P1813945106407261118

`A340988(and(A325678(3*n+2), A325683(3*(n+1))))`
-/

namespace A071005.P1813945106407261118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340988 ((Int.land (A325678 (3 * n + 2)) (A325683 (3 * (n + 1)))).toNat + 91)

end

end A071005.P1813945106407261118

namespace A071005

/-- `A340988(and(A325678(3*n+2), A325683(3*(n+1))))` -/
def P1813945106407261118.Spec : Prop :=
  ∀ n, P1813945106407261118.a n = A071005 (n + 1)

end A071005

/-! ## A071005.P14978045845401001798

`A151933(A129576(A079965(n)))^n`
-/

namespace A071005.P14978045845401001798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 (A129576 (A079965 n).toNat).toNat ^ n

end

end A071005.P14978045845401001798

namespace A071005

/-- `A151933(A129576(A079965(n)))^n` -/
def P14978045845401001798.Spec : Prop :=
  ∀ n, P14978045845401001798.a n = A071005 (n + 1)

end A071005

/-!
# A071006: Number of positive solutions to the Diophantine equation x^2+y^3=n^2 with y <= x.

The programs for A071006, there is no canonical definition to state claims against.
-/

/-! ## A071006.P5434265063885563141

`A372692(A372665(2*n+1))%A372644(n+1)`
-/

namespace A071006.P5434265063885563141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372692 (A372665 (2 * n + 1)).toNat) (A372644 (n + 1))

end

end A071006.P5434265063885563141

/-! ## A071006.P15561103410265691115

`A340428(n)%A372644(n+1)`
-/

namespace A071006.P15561103410265691115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340428 n) (A372644 (n + 1))

end

end A071006.P15561103410265691115

/-! ## A071006.P18096108360842293802

`A275220(n+1)%A372644(n+1)`
-/

namespace A071006.P18096108360842293802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A275220 (n + 1)) (A372644 (n + 1))

end

end A071006.P18096108360842293802

/-! ## A071006.P17188730828457979241

`A055641(A047550(n+1)*A123223(n))`
-/

namespace A071006.P17188730828457979241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A047550 (n + 1) * A123223 n).toNat

end

end A071006.P17188730828457979241

/-! ## A071006.P14580104728625350142

`A157686(A373954(3*n+1)+A215366(2*n+3))`
-/

namespace A071006.P14580104728625350142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157686 (A373954 (3 * n + 1) + A215366 (2 * n + 3)).toNat

end

end A071006.P14580104728625350142

/-!
# A071007: Number of permutations in the symmetric group S_n such that the maximal cycle has length exactly 3.

The programs for A071007, the canonical program `A071007.P3643576512482097279` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071007 has offset 0).

The definition of A071007 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071007.P3643576512482097279

`A057693(n)-A000085(n)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A071007

/-- `A057693(n)-A000085(n)` -/
def P3643576512482097279.Spec : Prop :=
  ∀ n, P3643576512482097279.a n = A071007 n

theorem P3643576512482097279.correct : P3643576512482097279.Spec := by
  intro n
  simp only [A071007]

end A071007

/-! ## A071007.P17540713344645848908

`∑{#}[n, C(n, #)*A211880(#)]`
-/

namespace A071007.P17540713344645848908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A211880 k

end

end A071007.P17540713344645848908

namespace A071007

/-- `∑{#}[n, C(n, #)*A211880(#)]` -/
def P17540713344645848908.Spec : Prop :=
  ∀ n, P17540713344645848908.a n = A071007 n

end A071007

/-! ## A071007.P8782321650958121216

`A057693(n)-A099020(∑[n])`
-/

namespace A071007.P8782321650958121216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057693 n - A099020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A071007.P8782321650958121216

namespace A071007

/-- `A057693(n)-A099020(∑[n])` -/
def P8782321650958121216.Spec : Prop :=
  ∀ n, P8782321650958121216.a n = A071007 n

end A071007

/-! ## A071007.P13232231360200811752

`∑{#}[n, C(n, #)*A055814(#)]-A000085(n)`
-/

namespace A071007.P13232231360200811752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A055814 k - A000085 n

end

end A071007.P13232231360200811752

namespace A071007

/-- `∑{#}[n, C(n, #)*A055814(#)]-A000085(n)` -/
def P13232231360200811752.Spec : Prop :=
  ∀ n, P13232231360200811752.a n = A071007 n

end A071007

/-! ## A071007.P8283419874140326933

`A126074(A152949(n+1))%A000266(n)`
-/

namespace A071007.P8283419874140326933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126074 (A152949 (n + 1)).toNat) (A000266 n)

end

end A071007.P8283419874140326933

namespace A071007

/-- `A126074(A152949(n+1))%A000266(n)` -/
def P8283419874140326933.Spec : Prop :=
  ∀ n, P8283419874140326933.a n = A071007 n

end A071007

/-! ## A071007.P13251163829757944201

`A000142(n)-(A202364(n)+A000085(n))`
-/

namespace A071007.P13251163829757944201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - (A202364 n + A000085 n)

end

end A071007.P13251163829757944201

namespace A071007

/-- `A000142(n)-(A202364(n)+A000085(n))` -/
def P13251163829757944201.Spec : Prop :=
  ∀ n, P13251163829757944201.a n = A071007 n

end A071007

/-! ## A071007.P305880802703360771

`A057693(n)-A182222(∑[n])`
-/

namespace A071007.P305880802703360771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057693 n - A182222 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A071007.P305880802703360771

namespace A071007

/-- `A057693(n)-A182222(∑[n])` -/
def P305880802703360771.Spec : Prop :=
  ∀ n, P305880802703360771.a n = A071007 n

end A071007

/-!
# A071008: Numbers k such that uphi(uphi(k)) = k/2.

The programs for A071008, there is no canonical definition to state claims against.
-/

/-! ## A071008.P9944500809958146376

`A139251(A020565(n)+1)`
-/

namespace A071008.P9944500809958146376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139251 (A020565 n + 1).toNat

end

end A071008.P9944500809958146376

/-!
# A071009: Number of solutions (x,y,z,u,v,w) to x+y+z = u+v+w, 0<=x,y,z,u,v,w<=n-1, x>=y>=z, u>=v>=w.

The programs for A071009, the canonical program `A071009.P9032048680026295031` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071009 has offset 1).

The definition of A071009 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071009.P9032048680026295031

`ogf((1+x+5x^2+8x^3+5x^4+x^5+x^6)/(1-3x+x^2+4x^3-2x^4-2x^5-2x^6+4x^7+x^8-3x^9+x^10))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071009

/-- `ogf((1+x+5x^2+8x^3+5x^4+x^5+x^6)/(1-3x+x^2+4x^3-2x^4-2x^5-2x^6+4x^7+x^8-3x^9+x^10))` -/
def P9032048680026295031.Spec : Prop :=
  ∀ n, P9032048680026295031.a n = A071009 (n + 1)

theorem P9032048680026295031.correct : P9032048680026295031.Spec := by
  intro n
  simp only [A071009, Nat.add_sub_cancel]

end A071009

/-! ## A071009.P12863411525661533855

`A203293(n+1)-(∑[∑[or(1, n)]+1]+1)`
-/

namespace A071009.P12863411525661533855
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203293 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ)

end

end A071009.P12863411525661533855

namespace A071009

/-- `A203293(n+1)-(∑[∑[or(1, n)]+1]+1)` -/
def P12863411525661533855.Spec : Prop :=
  ∀ n, P12863411525661533855.a n = A071009 (n + 1)

end A071009

/-! ## A071009.P9645308765610341181

`A203293(n+1)-A203292(n+1)`
-/

namespace A071009.P9645308765610341181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203293 (n + 1) - A203292 (n + 1)

end

end A071009.P9645308765610341181

namespace A071009

/-- `A203293(n+1)-A203292(n+1)` -/
def P9645308765610341181.Spec : Prop :=
  ∀ n, P9645308765610341181.a n = A071009 (n + 1)

end A071009

/-! ## A071009.P15231600555444698783

`A203293(n+1)-(∑[A000982(n+1)+2]-n)`
-/

namespace A071009.P15231600555444698783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203293 (n + 1) - (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ))

end

end A071009.P15231600555444698783

namespace A071009

/-- `A203293(n+1)-(∑[A000982(n+1)+2]-n)` -/
def P15231600555444698783.Spec : Prop :=
  ∀ n, P15231600555444698783.a n = A071009 (n + 1)

end A071009

/-! ## A071009.P12765503712125143325

`A203293(n+1)-∑[A061925(A028310(n)+1)]`
-/

namespace A071009.P12765503712125143325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061925 (A028310 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203293 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071009.P12765503712125143325

namespace A071009

/-- `A203293(n+1)-∑[A061925(A028310(n)+1)]` -/
def P12765503712125143325.Spec : Prop :=
  ∀ n, P12765503712125143325.a n = A071009 (n + 1)

end A071009

/-! ## A071009.P3806294296986218419

`A203293(n+1)-∑[A000982(A028310(n)+1)+1]`
-/

namespace A071009.P3806294296986218419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 (A028310 n + 1).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203293 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071009.P3806294296986218419

namespace A071009

/-- `A203293(n+1)-∑[A000982(A028310(n)+1)+1]` -/
def P3806294296986218419.Spec : Prop :=
  ∀ n, P3806294296986218419.a n = A071009 (n + 1)

end A071009

/-! ## A071009.P8375550887856192419

`A203293(n+1)-∑[A080036(A008619(n²))]`
-/

namespace A071009.P8375550887856192419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080036 (A008619 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203293 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071009.P8375550887856192419

namespace A071009

/-- `A203293(n+1)-∑[A080036(A008619(n²))]` -/
def P8375550887856192419.Spec : Prop :=
  ∀ n, P8375550887856192419.a n = A071009 (n + 1)

end A071009

/-! ## A071009.P10990532595565572259

`A203293(n+1)-∑[A123108(n²)+n+2]`
-/

namespace A071009.P10990532595565572259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (n ^ 2) + (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203293 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071009.P10990532595565572259

namespace A071009

/-- `A203293(n+1)-∑[A123108(n²)+n+2]` -/
def P10990532595565572259.Spec : Prop :=
  ∀ n, P10990532595565572259.a n = A071009 (n + 1)

end A071009

/-! ## A071009.P1696607260394283501

`A203293(n+1)-A203291(∑[n+1]+2)`
-/

namespace A071009.P1696607260394283501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203293 (n + 1) - A203291 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A071009.P1696607260394283501

namespace A071009

/-- `A203293(n+1)-A203291(∑[n+1]+2)` -/
def P1696607260394283501.Spec : Prop :=
  ∀ n, P1696607260394283501.a n = A071009 (n + 1)

end A071009

/-! ## A071009.P6245502163779270321

`A203291(A167614(n+1))-A203292(n+1)`
-/

namespace A071009.P6245502163779270321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203291 (A167614 (n + 1)).toNat - A203292 (n + 1)

end

end A071009.P6245502163779270321

namespace A071009

/-- `A203291(A167614(n+1))-A203292(n+1)` -/
def P6245502163779270321.Spec : Prop :=
  ∀ n, P6245502163779270321.a n = A071009 (n + 1)

end A071009

/-!
# A071010: Sigma(k)/4 when k is not a sum of 2 squares.

The programs for A071010, the canonical program `A071010.P2654454229242897100` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071010 has offset 1).

The definition of A071010 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022544, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A071010.P2654454229242897100

`A000203(A022544(n+1))/4`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A071010

/-- `A000203(A022544(n+1))/4` -/
def P2654454229242897100.Spec : Prop :=
  ∀ n, P2654454229242897100.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P17876287043099295081

`∑{d}[A022544(1+n), #/4]`
-/

namespace A071010.P17876287043099295081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022544 (1 + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℚ) / 4

end

end A071010.P17876287043099295081

namespace A071010

/-- `∑{d}[A022544(1+n), #/4]` -/
def P17876287043099295081.Spec : Prop :=
  ∀ n, P17876287043099295081.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P4157905143584643665

`A000203(comp[row(n)²+col(n)²])/4`
-/

namespace A071010.P4157905143584643665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n ^ 2 + SequenceMachineLib.triCol n ^ 2

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 4

end

end A071010.P4157905143584643665

namespace A071010

/-- `A000203(comp[row(n)²+col(n)²])/4` -/
def P4157905143584643665.Spec : Prop :=
  ∀ n, P4157905143584643665.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P7392240940090879695

`A000203(comp[A163547(n)])/4`
-/

namespace A071010.P7392240940090879695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163547 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) : ℚ) / 4

end

end A071010.P7392240940090879695

namespace A071010

/-- `A000203(comp[A163547(n)])/4` -/
def P7392240940090879695.Spec : Prop :=
  ∀ n, P7392240940090879695.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P7039916638375913509

`A000203(eq[0, A229062(n)])/4`
-/

namespace A071010.P7039916638375913509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229062 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 4

end

end A071010.P7039916638375913509

namespace A071010

/-- `A000203(eq[0, A229062(n)])/4` -/
def P7039916638375913509.Spec : Prop :=
  ∀ n, P7039916638375913509.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P14427805984084687258

`A000203(comp[A163531(n)])/4`
-/

namespace A071010.P14427805984084687258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163531 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) : ℚ) / 4

end

end A071010.P14427805984084687258

namespace A071010

/-- `A000203(comp[A163531(n)])/4` -/
def P14427805984084687258.Spec : Prop :=
  ∀ n, P14427805984084687258.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P14669995141802898287

`A000203(comp[A069011(n)])/4`
-/

namespace A071010.P14669995141802898287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069011 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) : ℚ) / 4

end

end A071010.P14669995141802898287

namespace A071010

/-- `A000203(comp[A069011(n)])/4` -/
def P14669995141802898287.Spec : Prop :=
  ∀ n, P14669995141802898287.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P3426225403610390694

`A000203(eq[0, A000161(n)])/4`
-/

namespace A071010.P3426225403610390694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 4

end

end A071010.P3426225403610390694

namespace A071010

/-- `A000203(eq[0, A000161(n)])/4` -/
def P3426225403610390694.Spec : Prop :=
  ∀ n, P3426225403610390694.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P14208748012487493832

`A000203(eq[0, A000925(n)])/4`
-/

namespace A071010.P14208748012487493832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 4

end

end A071010.P14208748012487493832

namespace A071010

/-- `A000203(eq[0, A000925(n)])/4` -/
def P14208748012487493832.Spec : Prop :=
  ∀ n, P14208748012487493832.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P7594583475908036406

`A000203(eq[0, A004018(n)])/4`
-/

namespace A071010.P7594583475908036406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 4

end

end A071010.P7594583475908036406

namespace A071010

/-- `A000203(eq[0, A004018(n)])/4` -/
def P7594583475908036406.Spec : Prop :=
  ∀ n, P7594583475908036406.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P9516155497855719380

`A000203(eq[0, A104794(n)])/4`
-/

namespace A071010.P9516155497855719380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104794 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 4

end

end A071010.P9516155497855719380

namespace A071010

/-- `A000203(eq[0, A104794(n)])/4` -/
def P9516155497855719380.Spec : Prop :=
  ∀ n, P9516155497855719380.a n = (A071010 (n + 1) : ℚ)

end A071010

/-! ## A071010.P13956170628884913697

`A000203(eq[0, A330574(n)])/4`
-/

namespace A071010.P13956170628884913697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330574 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 4

end

end A071010.P13956170628884913697

namespace A071010

/-- `A000203(eq[0, A330574(n)])/4` -/
def P13956170628884913697.Spec : Prop :=
  ∀ n, P13956170628884913697.a n = (A071010 (n + 1) : ℚ)

end A071010

/-!
# A071011: Numbers n such that n is a sum of 2 squares (i.e., n is in A001481(k)) and sigma(n) == 0 (mod 4).

The programs for A071011, the canonical program `A071011.P15902829894463259350` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071011 has offset 1).

The definition of A071011 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1046 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071011.P8113575867585170846

`filter[A248150(n+1), A229062(#)]`
-/

namespace A071011.P8113575867585170846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A071011.P8113575867585170846

namespace A071011

/-- `filter[A248150(n+1), A229062(#)]` -/
def P8113575867585170846.Spec : Prop :=
  ∀ n, P8113575867585170846.a n = A071011 (n + 1)

end A071011

/-! ## A071011.P10819225290738164172

`filter[A248150(n+1), A353814(#)]`
-/

namespace A071011.P10819225290738164172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A071011.P10819225290738164172

namespace A071011

/-- `filter[A248150(n+1), A353814(#)]` -/
def P10819225290738164172.Spec : Prop :=
  ∀ n, P10819225290738164172.a n = A071011 (n + 1)

end A071011

/-! ## A071011.P5905849117418725754

`∩[A000404(n+1), A248150(n+1)]`
-/

namespace A071011.P5905849117418725754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A071011.P5905849117418725754

namespace A071011

/-- `∩[A000404(n+1), A248150(n+1)]` -/
def P5905849117418725754.Spec : Prop :=
  ∀ n, (P5905849117418725754.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P9159475658722731234

`∩[A000415(n+1), A248150(n+1)]`
-/

namespace A071011.P9159475658722731234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000415 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A071011.P9159475658722731234

namespace A071011

/-- `∩[A000415(n+1), A248150(n+1)]` -/
def P9159475658722731234.Spec : Prop :=
  ∀ n, (P9159475658722731234.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P15902829894463259350

`∩[A001481(n+1), A248150(n+1)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A071011

/-- `∩[A001481(n+1), A248150(n+1)]` -/
def P15902829894463259350.Spec : Prop :=
  ∀ n, (P15902829894463259350.a n : ℤ) = A071011 (n + 1)

theorem P15902829894463259350.correct : P15902829894463259350.Spec := by
  intro n
  simp only [A071011, Nat.add_sub_cancel]

end A071011

/-! ## A071011.P12898591387013391983

`∩[A001983(n+1), A248150(n+1)]`
-/

namespace A071011.P12898591387013391983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A071011.P12898591387013391983

namespace A071011

/-- `∩[A001983(n+1), A248150(n+1)]` -/
def P12898591387013391983.Spec : Prop :=
  ∀ n, (P12898591387013391983.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P17602157353570854000

`∩[A004431(n+1), A248150(n+1)]`
-/

namespace A071011.P17602157353570854000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A071011.P17602157353570854000

namespace A071011

/-- `∩[A004431(n+1), A248150(n+1)]` -/
def P17602157353570854000.Spec : Prop :=
  ∀ n, (P17602157353570854000.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P7157518909934381073

`∩[A007692(n+1), A248150(n+1)]`
-/

namespace A071011.P7157518909934381073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007692 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A071011.P7157518909934381073

namespace A071011

/-- `∩[A007692(n+1), A248150(n+1)]` -/
def P7157518909934381073.Spec : Prop :=
  ∀ n, (P7157518909934381073.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P10455656243374659170

`∩[A024508(n+1), A248150(n+1)]`
-/

namespace A071011.P10455656243374659170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024508 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A071011.P10455656243374659170

namespace A071011

/-- `∩[A024508(n+1), A248150(n+1)]` -/
def P10455656243374659170.Spec : Prop :=
  ∀ n, (P10455656243374659170.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P2835448470631658367

`∩[A085989(n+1), A248150(n+1)]`
-/

namespace A071011.P2835448470631658367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A071011.P2835448470631658367

namespace A071011

/-- `∩[A085989(n+1), A248150(n+1)]` -/
def P2835448470631658367.Spec : Prop :=
  ∀ n, (P2835448470631658367.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P7463453314567891024

`∩[A118882(n+1), A248150(n+1)]`
-/

namespace A071011.P7463453314567891024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118882 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A071011.P7463453314567891024

namespace A071011

/-- `∩[A118882(n+1), A248150(n+1)]` -/
def P7463453314567891024.Spec : Prop :=
  ∀ n, (P7463453314567891024.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P15987316403927438437

`eq[2, A160380(A004018(n))]`
-/

namespace A071011.P15987316403927438437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160380 (A004018 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A071011.P15987316403927438437

namespace A071011

/-- `eq[2, A160380(A004018(n))]` -/
def P15987316403927438437.Spec : Prop :=
  ∀ n, (P15987316403927438437.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P12241266979980123935

`eq[A157928(n), A330167(A004018(n))]`
-/

namespace A071011.P12241266979980123935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330167 (A004018 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A071011.P12241266979980123935

namespace A071011

/-- `eq[A157928(n), A330167(A004018(n))]` -/
def P12241266979980123935.Spec : Prop :=
  ∀ n, (P12241266979980123935.a n : ℤ) = A071011 (n + 1)

end A071011

/-! ## A071011.P143863085803070125

`eq[0, A225245(A342154(n))]`
-/

namespace A071011.P143863085803070125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225245 (A342154 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A071011.P143863085803070125

namespace A071011

/-- `eq[0, A225245(A342154(n))]` -/
def P143863085803070125.Spec : Prop :=
  ∀ n, (P143863085803070125.a n : ℤ) = A071011 (n + 1)

end A071011

/-!
# A071012: a(1)=1, a(n) is the smallest number >= a(n-1) such that the simple continued fraction for S(n) = 1/a(1) + 1/a(2) + ... + 1/a(n) contains exactly n elements.

The programs for A071012, there is no canonical definition to state claims against.
-/

/-! ## A071012.P16100831170482296130

`A354742(A132033(n+1))`
-/

namespace A071012.P16100831170482296130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354742 (A132033 (n + 1)).toNat

end

end A071012.P16100831170482296130

/-! ## A071012.P7930905304163320336

`record[A354742(A355366(n+5))]`
-/

namespace A071012.P7930905304163320336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354742 (A355366 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A071012.P7930905304163320336

/-! ## A071012.P16807091398612511812

`A354742(A032951(n+1))`
-/

namespace A071012.P16807091398612511812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354742 (A032951 (n + 1)).toNat

end

end A071012.P16807091398612511812

/-! ## A071012.P10753854691411359213

`A354742(A032950(n+1))`
-/

namespace A071012.P10753854691411359213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354742 (A032950 (n + 1)).toNat

end

end A071012.P10753854691411359213

/-! ## A071012.P14823458046914477416

`A354742(A077168(n))`
-/

namespace A071012.P14823458046914477416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354742 (A077168 n).toNat

end

end A071012.P14823458046914477416

/-!
# A071013: a(0)=1, a(n) is the smallest number > a(n-1) such that the simple continued fraction for S(n)=1/a(0)+1/a(1)+...+1/a(n) contains exactly 2n elements.

The programs for A071013, there is no canonical definition to state claims against.
-/

/-! ## A071013.P8382686788256874471

`A126571(A134055(n)+A046746(n))`
-/

namespace A071013.P8382686788256874471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126571 (A134055 n + A046746 n).toNat

end

end A071013.P8382686788256874471

/-! ## A071013.P8425308154172261479

`xor(A128716(n+1), A253092(A000142(n)))`
-/

namespace A071013.P8425308154172261479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A128716 (n + 1)) (A253092 (A000142 n).toNat)

end

end A071013.P8425308154172261479

/-!
# A071014: Binomial transform of A002487.

The programs for A071014, there is no canonical definition to state claims against.
-/

/-! ## A071014.P12518387441899820431

`A000006(or(n², A121654(n+1)))`
-/

namespace A071014.P12518387441899820431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (Int.lor (n ^ 2 : ℤ) (A121654 (n + 1))).toNat

end

end A071014.P12518387441899820431

/-! ## A071014.P6326395677320549816

`∑[∑[A003056(A111160(n+2))-n]]`
-/

namespace A071014.P6326395677320549816
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A111160 (n + 2)).toNat - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071014.P6326395677320549816

/-! ## A071014.P542978648806160097

`∑[A324769(or(a(n-1)+1, n-1))]` with `a(0)=1`
-/

namespace A071014.P542978648806160097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A324769 (Int.lor (f1 (n - 1) + 1) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071014.P542978648806160097

/-!
# A071015: Inverse binomial transform of A002487.

The programs for A071015, the canonical program `A071015.P13257150073999607484` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071015 has offset 1).

The definition of A071015 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 271 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071015.P13257150073999607484

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A007729(#)]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071015

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A007729(#)]` -/
def P13257150073999607484.Spec : Prop :=
  ∀ n, P13257150073999607484.a n = (A071015 (n + 1) : ℚ)

end A071015

/-!
# A071016: Stirling_2 transform of A002487.

The programs for A071016, there is no canonical definition to state claims against.
-/

/-! ## A071016.P4034870031548812501

`A390395(A391985(n))`
-/

namespace A071016.P4034870031548812501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390395 (A391985 n).toNat

end

end A071016.P4034870031548812501

/-! ## A071016.P16562569900664406994

`∑[∑[A076885(A391168(n))]]`
-/

namespace A071016.P16562569900664406994
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076885 (A391168 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071016.P16562569900664406994

/-!
# A071017: Moebius transform of A002487.

The programs for A071017, the canonical program `A071017.P7489268746479520871` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071017 has offset 0).

The definition of A071017 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071017.P7489268746479520871

`∑{d}[n+1, A007427(#)*A071018((n+1)/#-1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A071017

/-- `∑{d}[n+1, A007427(#)*A071018((n+1)/#-1)]` -/
def P7489268746479520871.Spec : Prop :=
  ∀ n, P7489268746479520871.a n = A071017 n

theorem P7489268746479520871.correct : P7489268746479520871.Spec := by
  intro n
  simp only [A071017]

end A071017

/-!
# A071018: Inverse Moebius transform of A002487.

The programs for A071018, the canonical program `A071018.P12734946586284091472` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071018 has offset 0).

The definition of A071018 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071018.P12734946586284091472

`∑{d}[n+1, A007306(A025480(#)+1)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A071018

/-- `∑{d}[n+1, A007306(A025480(#)+1)]` -/
def P12734946586284091472.Spec : Prop :=
  ∀ n, P12734946586284091472.a n = A071018 n

theorem P12734946586284091472.correct : P12734946586284091472.Spec := by
  intro n
  simp only [A071018]

end A071018

/-! ## A071018.P14927651573673502870

`∑{d}[n+1, A000005(#)*A071017((n+1)/#-1)]`
-/

namespace A071018.P14927651573673502870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A071017 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A071018.P14927651573673502870

namespace A071018

/-- `∑{d}[n+1, A000005(#)*A071017((n+1)/#-1)]` -/
def P14927651573673502870.Spec : Prop :=
  ∀ n, P14927651573673502870.a n = A071018 n

end A071018

/-! ## A071018.P17212649983455602309

`∑{d}[1+n, A002487(#+1)]`
-/

namespace A071018.P17212649983455602309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002487 (d + 1)

end

end A071018.P17212649983455602309

namespace A071018

/-- `∑{d}[1+n, A002487(#+1)]` -/
def P17212649983455602309.Spec : Prop :=
  ∀ n, P17212649983455602309.a n = A071018 n

end A071018

/-! ## A071018.P15501369236617680910

`∑{d}[n+1, A007306(A003602(#+1))]`
-/

namespace A071018.P15501369236617680910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007306 (A003602 (d + 1)).toNat

end

end A071018.P15501369236617680910

namespace A071018

/-- `∑{d}[n+1, A007306(A003602(#+1))]` -/
def P15501369236617680910.Spec : Prop :=
  ∀ n, P15501369236617680910.a n = A071018 n

end A071018

/-! ## A071018.P13311288937286676031

`∑{d}[n+1, A020650(A231550(#))]`
-/

namespace A071018.P13311288937286676031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A020650 (A231550 d).toNat

end

end A071018.P13311288937286676031

namespace A071018

/-- `∑{d}[n+1, A020650(A231550(#))]` -/
def P13311288937286676031.Spec : Prop :=
  ∀ n, P13311288937286676031.a n = A071018 n

end A071018

/-! ## A071018.P8884373958846280867

`∑{d}[n+1, A020651(A153153(#))]`
-/

namespace A071018.P8884373958846280867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A020651 (A153153 d).toNat

end

end A071018.P8884373958846280867

namespace A071018

/-- `∑{d}[n+1, A020651(A153153(#))]` -/
def P8884373958846280867.Spec : Prop :=
  ∀ n, P8884373958846280867.a n = A071018 n

end A071018

/-! ## A071018.P18271407795865313266

`∑{d}[n+1, A277872(A000695(#))]`
-/

namespace A071018.P18271407795865313266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A277872 (A000695 d).toNat

end

end A071018.P18271407795865313266

namespace A071018

/-- `∑{d}[n+1, A277872(A000695(#))]` -/
def P18271407795865313266.Spec : Prop :=
  ∀ n, P18271407795865313266.a n = A071018 n

end A071018

/-!
# A071019: Euler transform of A002487.

The programs for A071019, there is no canonical definition to state claims against.
-/

/-! ## A071019.P12997472165026828580

`A151991(A209405(n))-A237113(n+2)`
-/

namespace A071019.P12997472165026828580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151991 (A209405 n).toNat - A237113 (n + 2)

end

end A071019.P12997472165026828580

/-!
# A071020: Square array T(i,j) = Bernoulli(2i)*Bernoulli(2j) read by antidiagonals: numerators.

The programs for A071020, there is no canonical definition to state claims against.
-/

/-! ## A071020.P13103343269105351139

`∑{digits}[A064989(A160708(n+1)), A290099(#)]`
-/

namespace A071020.P13103343269105351139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A160708 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A290099 x).sum

end

end A071020.P13103343269105351139

/-! ## A071020.P220188140390290147

`or(A062378(n+1), A162511(A036565(n)))`
-/

namespace A071020.P220188140390290147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A062378 (n + 1)) (A162511 (A036565 n).toNat)

end

end A071020.P220188140390290147

/-! ## A071020.P7131879686040118282

`or(A098841(n+1), A162511(A036565(n)))`
-/

namespace A071020.P7131879686040118282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A098841 (n + 1)) (A162511 (A036565 n).toNat)

end

end A071020.P7131879686040118282

/-! ## A071020.P2712337206476663950

`A257098(A164454(n+4)-A078477(n+3))`
-/

namespace A071020.P2712337206476663950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257098 (A164454 (n + 4) - A078477 (n + 3)).toNat

end

end A071020.P2712337206476663950

/-! ## A071020.P7925386764828920354

`(-1)^∑[A210714(2*(n+1))]`
-/

namespace A071020.P7925386764828920354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210714 (2 * (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A071020.P7925386764828920354

/-!
# A071021: Square array T(i,j) = Bernoulli(2i)*Bernoulli(2j) read by antidiagonals: denominators.

The programs for A071021, there is no canonical definition to state claims against.
-/

/-! ## A071021.P5224305267669928561

`∏{e}[A108090(n+1), A002445(#)]`
-/

namespace A071021.P5224305267669928561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A002445 (Nat.factorization (f1 n).natAbs p)

end

end A071021.P5224305267669928561

/-!
# A071023: Triangle read by rows giving successive states of cellular automaton generated by "Rule 78".

The programs for A071023, the canonical program `A071023.P6322582569678896231` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071023 has offset 0).

The definition of A071023 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071023.P11142499020739589535

`C(T(n-1,k-1), col(n)*T(n-1,k))` with `a(0)=1`
-/

namespace A071023.P11142499020739589535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n)

end

end A071023.P11142499020739589535

namespace A071023

/-- `C(T(n-1,k-1), col(n)*T(n-1,k))` -/
def P11142499020739589535.Spec : Prop :=
  ∀ n, (P11142499020739589535.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P4676032049025383181

`C(T(n-1,k-1), col(n)^T(n-1,k))` with `a(0)=1`
-/

namespace A071023.P4676032049025383181
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triCol n ^ SequenceMachineLib.triUp a n)

end

end A071023.P4676032049025383181

namespace A071023

/-- `C(T(n-1,k-1), col(n)^T(n-1,k))` -/
def P4676032049025383181.Spec : Prop :=
  ∀ n, (P4676032049025383181.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P2575713971552837841

`C(T(n-1,k-1), C(col(n), T(n-1,k)))` with `a(0)=1`
-/

namespace A071023.P2575713971552837841
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triUpLeft a n) (Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triUp a n))

end

end A071023.P2575713971552837841

namespace A071023

/-- `C(T(n-1,k-1), C(col(n), T(n-1,k)))` -/
def P2575713971552837841.Spec : Prop :=
  ∀ n, (P2575713971552837841.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P6322582569678896231

`T(T(n-1,k-1), col(n)*T(n-1,k))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071023

/-- `T(T(n-1,k-1), col(n)*T(n-1,k))` -/
def P6322582569678896231.Spec : Prop :=
  ∀ n, (P6322582569678896231.a n : ℤ) = A071023 n

theorem P6322582569678896231.correct : P6322582569678896231.Spec := by
  intro n
  simp only [A071023]

end A071023

/-! ## A071023.P3738150714014557814

`T(n-2,k)^T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A071023.P3738150714014557814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  SequenceMachineLib.triUp2 a n ^ SequenceMachineLib.triUp a n

end

end A071023.P3738150714014557814

namespace A071023

/-- `T(n-2,k)^T(n-1,k)` -/
def P3738150714014557814.Spec : Prop :=
  ∀ n, (P3738150714014557814.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P12203073629903730658

`T(n-2,k)^T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A071023.P12203073629903730658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  SequenceMachineLib.triUp2 a n ^ SequenceMachineLib.triUp2Left a n

end

end A071023.P12203073629903730658

namespace A071023

/-- `T(n-2,k)^T(n-2,k-1)` -/
def P12203073629903730658.Spec : Prop :=
  ∀ n, (P12203073629903730658.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P99432279207675104

`C(T(n-2,k), T(n-1,k))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A071023.P99432279207675104
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  Nat.choose (SequenceMachineLib.triUp2 a n) (SequenceMachineLib.triUp a n)

end

end A071023.P99432279207675104

namespace A071023

/-- `C(T(n-2,k), T(n-1,k))` -/
def P99432279207675104.Spec : Prop :=
  ∀ n, (P99432279207675104.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P4824479223887559855

`C(gcd(col(n), T(n-1,k)), col(n))` with `a(0)=1`
-/

namespace A071023.P4824479223887559855
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (Nat.gcd (SequenceMachineLib.triCol n) (SequenceMachineLib.triUp a n)) (SequenceMachineLib.triCol n)

end

end A071023.P4824479223887559855

namespace A071023

/-- `C(gcd(col(n), T(n-1,k)), col(n))` -/
def P4824479223887559855.Spec : Prop :=
  ∀ n, (P4824479223887559855.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P16898668705641436487

`T(1, col(n)*T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A071023.P16898668705641436487
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n : ℤ)

end

end A071023.P16898668705641436487

namespace A071023

/-- `T(1, col(n)*T(n-1,k))` -/
def P16898668705641436487.Spec : Prop :=
  ∀ n, (P16898668705641436487.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P7613037001663413182

`T(T(T(n-1,k), col(n)), T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A071023.P7613037001663413182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUp a n : ℕ) : ℤ) (SequenceMachineLib.triCol n : ℤ) : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ)

end

end A071023.P7613037001663413182

namespace A071023

/-- `T(T(T(n-1,k), col(n)), T(n-1,k))` -/
def P7613037001663413182.Spec : Prop :=
  ∀ n, (P7613037001663413182.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P16149580103691703503

`(T(n-2,k)-1)*T(n-1,k)+1` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A071023.P16149580103691703503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  (SequenceMachineLib.triUp2 a n - 1) * SequenceMachineLib.triUp a n + 1

end

end A071023.P16149580103691703503

namespace A071023

/-- `(T(n-2,k)-1)*T(n-1,k)+1` -/
def P16149580103691703503.Spec : Prop :=
  ∀ n, P16149580103691703503.a n = A071023 n

end A071023

/-! ## A071023.P6785486337084368712

`1-(1-T(n-2,k))*T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A071023.P6785486337084368712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp2 a n) * SequenceMachineLib.triUp a n

end

end A071023.P6785486337084368712

namespace A071023

/-- `1-(1-T(n-2,k))*T(n-1,k)` -/
def P6785486337084368712.Spec : Prop :=
  ∀ n, P6785486337084368712.a n = A071023 n

end A071023

/-! ## A071023.P16442538141207577244

`(T(n-2,k)-1)*T(n-2,k-1)+1` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A071023.P16442538141207577244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  (SequenceMachineLib.triUp2 a n - 1) * SequenceMachineLib.triUp2Left a n + 1

end

end A071023.P16442538141207577244

namespace A071023

/-- `(T(n-2,k)-1)*T(n-2,k-1)+1` -/
def P16442538141207577244.Spec : Prop :=
  ∀ n, P16442538141207577244.a n = A071023 n

end A071023

/-! ## A071023.P12134688067470997975

`1-(1-T(n-2,k))*T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A071023.P12134688067470997975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp2 a n) * SequenceMachineLib.triUp2Left a n

end

end A071023.P12134688067470997975

namespace A071023

/-- `1-(1-T(n-2,k))*T(n-2,k-1)` -/
def P12134688067470997975.Spec : Prop :=
  ∀ n, P12134688067470997975.a n = A071023 n

end A071023

/-! ## A071023.P12612552784797701413

`1-(T(n,k-1)+(col(n)-2)*T(n-1,k-1))*T(n-1,k)` with `a(0)=1`
-/

namespace A071023.P12612552784797701413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triLeft a n + ((SequenceMachineLib.triCol n : ℤ) - 2) * SequenceMachineLib.triUpLeft a n) * SequenceMachineLib.triUp a n

end

end A071023.P12612552784797701413

namespace A071023

/-- `1-(T(n,k-1)+(col(n)-2)*T(n-1,k-1))*T(n-1,k)` -/
def P12612552784797701413.Spec : Prop :=
  ∀ n, P12612552784797701413.a n = A071023 n

end A071023

/-! ## A071023.P14912754410315786736

`1-(T(n,k-1)-(2-col(n))*T(n-1,k-1))*T(n-1,k)` with `a(0)=1`
-/

namespace A071023.P14912754410315786736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triLeft a n - (2 - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUpLeft a n) * SequenceMachineLib.triUp a n

end

end A071023.P14912754410315786736

namespace A071023

/-- `1-(T(n,k-1)-(2-col(n))*T(n-1,k-1))*T(n-1,k)` -/
def P14912754410315786736.Spec : Prop :=
  ∀ n, P14912754410315786736.a n = A071023 n

end A071023

/-! ## A071023.P12578860288067859941

`1-(T(n-1,k)+(col(n)-2)*T(n-1,k-1))*T(n-2,k-1)` with `a(0)=1`
-/

namespace A071023.P12578860288067859941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triUp a n + ((SequenceMachineLib.triCol n : ℤ) - 2) * SequenceMachineLib.triUpLeft a n) * SequenceMachineLib.triUp2Left a n

end

end A071023.P12578860288067859941

namespace A071023

/-- `1-(T(n-1,k)+(col(n)-2)*T(n-1,k-1))*T(n-2,k-1)` -/
def P12578860288067859941.Spec : Prop :=
  ∀ n, P12578860288067859941.a n = A071023 n

end A071023

/-! ## A071023.P9723756313702209433

`1-(T(n-1,k)-(2-col(n))*T(n-1,k-1))*T(n-2,k-1)` with `a(0)=1`
-/

namespace A071023.P9723756313702209433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triUp a n - (2 - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUpLeft a n) * SequenceMachineLib.triUp2Left a n

end

end A071023.P9723756313702209433

namespace A071023

/-- `1-(T(n-1,k)-(2-col(n))*T(n-1,k-1))*T(n-2,k-1)` -/
def P9723756313702209433.Spec : Prop :=
  ∀ n, P9723756313702209433.a n = A071023 n

end A071023

/-! ## A071023.P431893643334514266

`T(T(n-1,k+1), T((row(n)-1)*T(n-1,k), T(n-1,k-1)+1))` with `a(0)=1`
-/

namespace A071023.P431893643334514266
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triAt a (((SequenceMachineLib.triRow n : ℤ) - 1) * ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) (SequenceMachineLib.triUpLeft a n + 1 : ℤ) : ℕ) : ℤ)

end

end A071023.P431893643334514266

namespace A071023

/-- `T(T(n-1,k+1), T((row(n)-1)*T(n-1,k), T(n-1,k-1)+1))` -/
def P431893643334514266.Spec : Prop :=
  ∀ n, (P431893643334514266.a n : ℤ) = A071023 n

end A071023

/-! ## A071023.P2724226021138953085

`T(T(T(n-1,k+1), T(n-1,k)), T(row(n)-1, T(n-1,k-1)+1))` with `a(0)=1`
-/

namespace A071023.P2724226021138953085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) : ℕ) : ℤ) ((SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (SequenceMachineLib.triUpLeft a n + 1 : ℤ) : ℕ) : ℤ)

end

end A071023.P2724226021138953085

namespace A071023

/-- `T(T(T(n-1,k+1), T(n-1,k)), T(row(n)-1, T(n-1,k-1)+1))` -/
def P2724226021138953085.Spec : Prop :=
  ∀ n, (P2724226021138953085.a n : ℤ) = A071023 n

end A071023

/-!
# A071024: Triangle read by rows giving successive states of cellular automaton generated by "Rule 92".

The programs for A071024, the canonical program `A071024.P7380406885495338911` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071024 has offset 0).

The definition of A071024 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071024.P7380406885495338911

`1-T(n-1,k+1)*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071024

/-- `1-T(n-1,k+1)*T(n-1,k-1)` -/
def P7380406885495338911.Spec : Prop :=
  ∀ n, P7380406885495338911.a n = A071024 n

theorem P7380406885495338911.correct : P7380406885495338911.Spec := by
  intro n
  simp only [A071024]

end A071024

/-! ## A071024.P12517539270161891123

`1-T(n-1,k+1)*T(n,k-1)` with `a(0)=1`
-/

namespace A071024.P12517539270161891123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triUpRight a n * SequenceMachineLib.triLeft a n

end

end A071024.P12517539270161891123

namespace A071024

/-- `1-T(n-1,k+1)*T(n,k-1)` -/
def P12517539270161891123.Spec : Prop :=
  ∀ n, P12517539270161891123.a n = A071024 n

end A071024

/-! ## A071024.P15881968329747561133

`(1-T(n-1,k+1))^T(n-1,k-1)` with `a(0)=1`
-/

namespace A071024.P15881968329747561133
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (1 - SequenceMachineLib.triUpRight a n) ^ (SequenceMachineLib.triUpLeft a n)

end

end A071024.P15881968329747561133

namespace A071024

/-- `(1-T(n-1,k+1))^T(n-1,k-1)` -/
def P15881968329747561133.Spec : Prop :=
  ∀ n, P15881968329747561133.a n = (A071024 n : ℝ)

end A071024

/-! ## A071024.P3724032012943810507

`1-lcm(T(n-1,k+1), T(n-1,k-1))` with `a(0)=1`
-/

namespace A071024.P3724032012943810507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (Int.lcm (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUpLeft a n) : ℤ)

end

end A071024.P3724032012943810507

namespace A071024

/-- `1-lcm(T(n-1,k+1), T(n-1,k-1))` -/
def P3724032012943810507.Spec : Prop :=
  ∀ n, P3724032012943810507.a n = A071024 n

end A071024

/-! ## A071024.P2872133958970946352

`1-and(T(n-1,k+1), T(n-1,k-1))` with `a(0)=1`
-/

namespace A071024.P2872133958970946352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - Int.land (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUpLeft a n)

end

end A071024.P2872133958970946352

namespace A071024

/-- `1-and(T(n-1,k+1), T(n-1,k-1))` -/
def P2872133958970946352.Spec : Prop :=
  ∀ n, P2872133958970946352.a n = A071024 n

end A071024

/-! ## A071024.P13171867174672257218

`xor(1, T(n-1,k+1)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A071024.P13171867174672257218
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 1 (SequenceMachineLib.triUpRight a n * SequenceMachineLib.triUpLeft a n)

end

end A071024.P13171867174672257218

namespace A071024

/-- `xor(1, T(n-1,k+1)*T(n-1,k-1))` -/
def P13171867174672257218.Spec : Prop :=
  ∀ n, (P13171867174672257218.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P3497529151419129841

`∑{e}[5-T(n-1,k-1), #]` with `a(0)=2, a(1)=3`
-/

namespace A071024.P3497529151419129841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  5 - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A071024.P3497529151419129841

namespace A071024

/-- `∑{e}[5-T(n-1,k-1), #]` -/
def P3497529151419129841.Spec : Prop :=
  ∀ n, (P3497529151419129841.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P5433300713400186500

`C(1-T(n-1,k-1), T(n-1,k+1))` with `a(0)=1, a(1)=1`
-/

namespace A071024.P5433300713400186500
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.choose (1 - ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ)).toNat (SequenceMachineLib.triUpRight a n)

end

end A071024.P5433300713400186500

namespace A071024

/-- `C(1-T(n-1,k-1), T(n-1,k+1))` -/
def P5433300713400186500.Spec : Prop :=
  ∀ n, (P5433300713400186500.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P17944900504317902364

`and(1, (T(n-1,k-1)+T(n-1,k+1))!)` with `a(0)=1`
-/

namespace A071024.P17944900504317902364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land 1 (Nat.factorial (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n))

end

end A071024.P17944900504317902364

namespace A071024

/-- `and(1, (T(n-1,k-1)+T(n-1,k+1))!)` -/
def P17944900504317902364.Spec : Prop :=
  ∀ n, (P17944900504317902364.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P14765575547491696188

`1-col(T(n-1,k-1)+T(n-1,k+1))` with `a(0)=1`
-/

namespace A071024.P14765575547491696188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triCol (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n).toNat : ℤ)

end

end A071024.P14765575547491696188

namespace A071024

/-- `1-col(T(n-1,k-1)+T(n-1,k+1))` -/
def P14765575547491696188.Spec : Prop :=
  ∀ n, P14765575547491696188.a n = A071024 n

end A071024

/-! ## A071024.P9904716906182756519

`xor(1, col(T(n-1,k-1)+T(n-1,k+1)))` with `a(0)=1`
-/

namespace A071024.P9904716906182756519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 1 (SequenceMachineLib.triCol (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n))

end

end A071024.P9904716906182756519

namespace A071024

/-- `xor(1, col(T(n-1,k-1)+T(n-1,k+1)))` -/
def P9904716906182756519.Spec : Prop :=
  ∀ n, (P9904716906182756519.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P18150067472176199250

`T(1-T(n-1,k-1), T(n-1,k+1))` with `a(0)=1, a(1)=1`
-/

namespace A071024.P18150067472176199250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a (1 - ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ)) ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ)

end

end A071024.P18150067472176199250

namespace A071024

/-- `T(1-T(n-1,k-1), T(n-1,k+1))` -/
def P18150067472176199250.Spec : Prop :=
  ∀ n, (P18150067472176199250.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P894175198519494562

`T(1, T(n-1,k-1)+T(n-1,k+1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A071024.P894175198519494562
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n : ℤ)

end

end A071024.P894175198519494562

namespace A071024

/-- `T(1, T(n-1,k-1)+T(n-1,k+1))` -/
def P894175198519494562.Spec : Prop :=
  ∀ n, (P894175198519494562.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P3799221330917246201

`T(T(n-1,k+1), 2*T(n-1,k+1)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A071024.P3799221330917246201
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUpRight a n * SequenceMachineLib.triUpLeft a n : ℤ)

end

end A071024.P3799221330917246201

namespace A071024

/-- `T(T(n-1,k+1), 2*T(n-1,k+1)*T(n-1,k-1))` -/
def P3799221330917246201.Spec : Prop :=
  ∀ n, (P3799221330917246201.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P18242835567101291721

`∑{d}[1-T(n-1,k-1), and(1, #)]` with `a(0)=2, a(1)=2`
-/

namespace A071024.P18242835567101291721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  1 - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Nat.land 1 d

end

end A071024.P18242835567101291721

namespace A071024

/-- `∑{d}[1-T(n-1,k-1), and(1, #)]` -/
def P18242835567101291721.Spec : Prop :=
  ∀ n, (P18242835567101291721.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P8847524865342638635

`T(T(T(T(n-1,k+1), 2), T(n-1,k-1)), T(n-1,k+1))` with `a(0)=1, a(1)=1`
-/

namespace A071024.P8847524865342638635
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) 2 : ℕ) : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) : ℕ) : ℤ) ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ)

end

end A071024.P8847524865342638635

namespace A071024

/-- `T(T(T(T(n-1,k+1), 2), T(n-1,k-1)), T(n-1,k+1))` -/
def P8847524865342638635.Spec : Prop :=
  ∀ n, (P8847524865342638635.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P9922768467526205356

`T(col(n), (row(n)-1)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A071024.P9922768467526205356
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) (((SequenceMachineLib.triRow n : ℤ) - 1) * ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ))

end

end A071024.P9922768467526205356

namespace A071024

/-- `T(col(n), (row(n)-1)*T(n-1,k-1))` -/
def P9922768467526205356.Spec : Prop :=
  ∀ n, (P9922768467526205356.a n : ℤ) = A071024 n

end A071024

/-! ## A071024.P1636370433994223754

`1-(T(n-1,k-1)+(T(n-2,k)-1)*T(n-1,k))*T(n-2,k-1)` with `a(0)=1`
-/

namespace A071024.P1636370433994223754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUp2 a n - 1) * SequenceMachineLib.triUp a n) * SequenceMachineLib.triUp2Left a n

end

end A071024.P1636370433994223754

namespace A071024

/-- `1-(T(n-1,k-1)+(T(n-2,k)-1)*T(n-1,k))*T(n-2,k-1)` -/
def P1636370433994223754.Spec : Prop :=
  ∀ n, P1636370433994223754.a n = A071024 n

end A071024

/-! ## A071024.P14238449129991294794

`1-(T(n-1,k-1)-(1-T(n-2,k))*T(n-1,k))*T(n-2,k-1)` with `a(0)=1`
-/

namespace A071024.P14238449129991294794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triUpLeft a n - (1 - SequenceMachineLib.triUp2 a n) * SequenceMachineLib.triUp a n) * SequenceMachineLib.triUp2Left a n

end

end A071024.P14238449129991294794

namespace A071024

/-- `1-(T(n-1,k-1)-(1-T(n-2,k))*T(n-1,k))*T(n-2,k-1)` -/
def P14238449129991294794.Spec : Prop :=
  ∀ n, P14238449129991294794.a n = A071024 n

end A071024

/-! ## A071024.P13962527360941338405

`((1-T(n-2,k))*T(n-1,k)-T(n-2,k-1))*T(n,k-1)+1` with `a(0)=1`
-/

namespace A071024.P13962527360941338405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((1 - SequenceMachineLib.triUp2 a n) * SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2Left a n) * SequenceMachineLib.triLeft a n + 1

end

end A071024.P13962527360941338405

namespace A071024

/-- `((1-T(n-2,k))*T(n-1,k)-T(n-2,k-1))*T(n,k-1)+1` -/
def P13962527360941338405.Spec : Prop :=
  ∀ n, P13962527360941338405.a n = A071024 n

end A071024

/-!
# A071025: Triangle read by rows giving successive states of cellular automaton generated by "Rule 124".

The programs for A071025, the canonical program `A071025.P15682431127192569895` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071025 has offset 0).

The definition of A071025 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071025.P1994391019549878982

`abs(T(n-1,k)-T(n-1,k-1)*T(T(n-1,k+1), T(n-1,k)))` with `a(0)=1`
-/

namespace A071025.P1994391019549878982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n)|

end

end A071025.P1994391019549878982

namespace A071025

/-- `abs(T(n-1,k)-T(n-1,k-1)*T(T(n-1,k+1), T(n-1,k)))` -/
def P1994391019549878982.Spec : Prop :=
  ∀ n, P1994391019549878982.a n = A071025 n

end A071025

/-! ## A071025.P1113395897441075843

`(T(n-1,k)-T(n-1,k-1)*T(T(n-1,k+1), T(n-1,k)))²` with `a(0)=1`
-/

namespace A071025.P1113395897441075843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n)) ^ 2

end

end A071025.P1113395897441075843

namespace A071025

/-- `(T(n-1,k)-T(n-1,k-1)*T(T(n-1,k+1), T(n-1,k)))²` -/
def P1113395897441075843.Spec : Prop :=
  ∀ n, P1113395897441075843.a n = A071025 n

end A071025

/-! ## A071025.P15085833251794539127

`1-T(T(n-1,k+1), 2*T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A071025.P15085833251794539127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (2 * SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A071025.P15085833251794539127

namespace A071025

/-- `1-T(T(n-1,k+1), 2*T(n-1,k)-T(n-1,k-1))` -/
def P15085833251794539127.Spec : Prop :=
  ∀ n, P15085833251794539127.a n = A071025 n

end A071025

/-! ## A071025.P2619552111095410721

`1-T(T(n-1,k+1)-T(n-1,k), T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A071025.P2619552111095410721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n - SequenceMachineLib.triUp a n) (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A071025.P2619552111095410721

namespace A071025

/-- `1-T(T(n-1,k+1)-T(n-1,k), T(n-1,k)-T(n-1,k-1))` -/
def P2619552111095410721.Spec : Prop :=
  ∀ n, P2619552111095410721.a n = A071025 n

end A071025

/-! ## A071025.P15682431127192569895

`T(n-1,k)+(1-(T(n-1,k+1)+1)*T(n-1,k))*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071025

/-- `T(n-1,k)+(1-(T(n-1,k+1)+1)*T(n-1,k))*T(n-1,k-1)` -/
def P15682431127192569895.Spec : Prop :=
  ∀ n, P15682431127192569895.a n = A071025 n

theorem P15682431127192569895.correct : P15682431127192569895.Spec := by
  intro n
  simp only [A071025]

end A071025

/-! ## A071025.P15089331602823969734

`T(T(n-1,k-1), (T(T(n-1,k+1), T(n-1,k-1))+T(n-1,k))*T(T(n-1,k-1), T(n-1,k)))` with `a(0)=1`
-/

namespace A071025.P15089331602823969734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) + SequenceMachineLib.triUp a n) * SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) : ℤ)

end

end A071025.P15089331602823969734

namespace A071025

/-- `T(T(n-1,k-1), (T(T(n-1,k+1), T(n-1,k-1))+T(n-1,k))*T(T(n-1,k-1), T(n-1,k)))` -/
def P15089331602823969734.Spec : Prop :=
  ∀ n, (P15089331602823969734.a n : ℤ) = A071025 n

end A071025

/-! ## A071025.P15583458885344679020

`A286484(A368932(T(n-1,k-1)+3*T(n-1,k)+2*T(n-1,k+1)))` with `a(0)=1, a(1)=1`
-/

namespace A071025.P15583458885344679020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A286484 (A368932 (SequenceMachineLib.triUpLeft a n + 3 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpRight a n).toNat).toNat

end

end A071025.P15583458885344679020

namespace A071025

/-- `A286484(A368932(T(n-1,k-1)+3*T(n-1,k)+2*T(n-1,k+1)))` -/
def P15583458885344679020.Spec : Prop :=
  ∀ n, P15583458885344679020.a n = A071025 n

end A071025

/-! ## A071025.P8206081765254957707

`A070887(row(n)*(row(n)+3)/2-col(n)+1)`
-/

namespace A071025.P8206081765254957707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070887 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ) + 1)).toNat

end

end A071025.P8206081765254957707

namespace A071025

/-- `A070887(row(n)*(row(n)+3)/2-col(n)+1)` -/
def P8206081765254957707.Spec : Prop :=
  ∀ n, P8206081765254957707.a n = A071025 n

end A071025

/-! ## A071025.P13998794158628648225

`A267355(A061885(n))`
-/

namespace A071025.P13998794158628648225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267355 (A061885 n).toNat

end

end A071025.P13998794158628648225

namespace A071025

/-- `A267355(A061885(n))` -/
def P13998794158628648225.Spec : Prop :=
  ∀ n, P13998794158628648225.a n = A071025 n

end A071025

/-!
# A071026: Triangle read by rows giving successive states of cellular automaton generated by "Rule 188".

The programs for A071026, the canonical program `A071026.P5886072490338862716` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071026 has offset 0).

The definition of A071026 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071026.P2427263916865636305

`T(n-1,k+1)^(T(n-1,k)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A071026.P2427263916865636305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpRight a n ^ (SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n)

end

end A071026.P2427263916865636305

namespace A071026

/-- `T(n-1,k+1)^(T(n-1,k)*T(n-1,k-1))` -/
def P2427263916865636305.Spec : Prop :=
  ∀ n, (P2427263916865636305.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P5886072490338862716

`gcd(T(n-1,k-1)-T(n-1,k), T(n-1,k+1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071026

/-- `gcd(T(n-1,k-1)-T(n-1,k), T(n-1,k+1))` -/
def P5886072490338862716.Spec : Prop :=
  ∀ n, (P5886072490338862716.a n : ℤ) = A071026 n

theorem P5886072490338862716.correct : P5886072490338862716.Spec := by
  intro n
  simp only [A071026]

end A071026

/-! ## A071026.P12039004976244926081

`C(T(n-1,k+1), T(n-1,k)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A071026.P12039004976244926081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n)

end

end A071026.P12039004976244926081

namespace A071026

/-- `C(T(n-1,k+1), T(n-1,k)*T(n-1,k-1))` -/
def P12039004976244926081.Spec : Prop :=
  ∀ n, (P12039004976244926081.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P4817429011272204526

`T(n-1,k+1)^lcm(T(n-1,k), T(n-1,k-1))` with `a(0)=1`
-/

namespace A071026.P4817429011272204526
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpRight a n ^ Nat.lcm (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n)

end

end A071026.P4817429011272204526

namespace A071026

/-- `T(n-1,k+1)^lcm(T(n-1,k), T(n-1,k-1))` -/
def P4817429011272204526.Spec : Prop :=
  ∀ n, (P4817429011272204526.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P5711594572578909982

`T(n-1,k+1)^and(T(n-1,k), T(n-1,k-1))` with `a(0)=1`
-/

namespace A071026.P5711594572578909982
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpRight a n ^ Nat.land (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n)

end

end A071026.P5711594572578909982

namespace A071026

/-- `T(n-1,k+1)^and(T(n-1,k), T(n-1,k-1))` -/
def P5711594572578909982.Spec : Prop :=
  ∀ n, (P5711594572578909982.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P12802205082819518485

`T(T(n-1,k+1), T(n-1,k)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A071026.P12802205082819518485
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n : ℤ)

end

end A071026.P12802205082819518485

namespace A071026

/-- `T(T(n-1,k+1), T(n-1,k)*T(n-1,k-1))` -/
def P12802205082819518485.Spec : Prop :=
  ∀ n, (P12802205082819518485.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P13481910860906135330

`T(T(n-1,k+1), T(n-1,k))^T(n-1,k-1)` with `a(0)=1`
-/

namespace A071026.P13481910860906135330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) ^ SequenceMachineLib.triUpLeft a n

end

end A071026.P13481910860906135330

namespace A071026

/-- `T(T(n-1,k+1), T(n-1,k))^T(n-1,k-1)` -/
def P13481910860906135330.Spec : Prop :=
  ∀ n, (P13481910860906135330.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P406579112608545344

`C(T(T(n-1,k+1), T(n-1,k-1)), T(n-1,k))` with `a(0)=1`
-/

namespace A071026.P406579112608545344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ)) (SequenceMachineLib.triUp a n)

end

end A071026.P406579112608545344

namespace A071026

/-- `C(T(T(n-1,k+1), T(n-1,k-1)), T(n-1,k))` -/
def P406579112608545344.Spec : Prop :=
  ∀ n, (P406579112608545344.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P1881674252854442722

`T(T(T(n-1,k+1), T(n-1,k-1)), T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A071026.P1881674252854442722
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ)

end

end A071026.P1881674252854442722

namespace A071026

/-- `T(T(T(n-1,k+1), T(n-1,k-1)), T(n-1,k))` -/
def P1881674252854442722.Spec : Prop :=
  ∀ n, (P1881674252854442722.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P12815185871930411085

`or((T(n-1,k-1)+T(n-1,k))%2, T(n-1,k+1))` with `a(0)=1`
-/

namespace A071026.P12815185871930411085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor ((SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) % 2) (SequenceMachineLib.triUpRight a n)

end

end A071026.P12815185871930411085

namespace A071026

/-- `or((T(n-1,k-1)+T(n-1,k))%2, T(n-1,k+1))` -/
def P12815185871930411085.Spec : Prop :=
  ∀ n, (P12815185871930411085.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P4217545741888538012

`(T(n-1,k+1)-1)*T(n-1,k)*T(n-1,k-1)+1` with `a(0)=1`
-/

namespace A071026.P4217545741888538012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpRight a n - 1) * SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n + 1

end

end A071026.P4217545741888538012

namespace A071026

/-- `(T(n-1,k+1)-1)*T(n-1,k)*T(n-1,k-1)+1` -/
def P4217545741888538012.Spec : Prop :=
  ∀ n, P4217545741888538012.a n = A071026 n

end A071026

/-! ## A071026.P16995001103998004958

`1-(1-T(n-1,k+1))*T(n-1,k)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A071026.P16995001103998004958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUpRight a n) * SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n

end

end A071026.P16995001103998004958

namespace A071026

/-- `1-(1-T(n-1,k+1))*T(n-1,k)*T(n-1,k-1)` -/
def P16995001103998004958.Spec : Prop :=
  ∀ n, P16995001103998004958.a n = A071026 n

end A071026

/-! ## A071026.P13034276976394453520

`(T(n-1,k+1)-1)*T(n-1,k-1)*T(n-2,k-1)+1` with `a(0)=1`
-/

namespace A071026.P13034276976394453520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpRight a n - 1) * SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triUp2Left a n + 1

end

end A071026.P13034276976394453520

namespace A071026

/-- `(T(n-1,k+1)-1)*T(n-1,k-1)*T(n-2,k-1)+1` -/
def P13034276976394453520.Spec : Prop :=
  ∀ n, P13034276976394453520.a n = A071026 n

end A071026

/-! ## A071026.P16062991788879300681

`1-(1-T(n-1,k+1))*T(n-1,k-1)*T(n-2,k-1)` with `a(0)=1`
-/

namespace A071026.P16062991788879300681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUpRight a n) * SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triUp2Left a n

end

end A071026.P16062991788879300681

namespace A071026

/-- `1-(1-T(n-1,k+1))*T(n-1,k-1)*T(n-2,k-1)` -/
def P16062991788879300681.Spec : Prop :=
  ∀ n, P16062991788879300681.a n = A071026 n

end A071026

/-! ## A071026.P4630701433199046679

`T(row(n)-1, (T(n-1,k-1)+col(n))*T(n-1,k))` with `a(0)=1`
-/

namespace A071026.P4630701433199046679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triCol n) * SequenceMachineLib.triUp a n : ℤ)

end

end A071026.P4630701433199046679

namespace A071026

/-- `T(row(n)-1, (T(n-1,k-1)+col(n))*T(n-1,k))` -/
def P4630701433199046679.Spec : Prop :=
  ∀ n, (P4630701433199046679.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P9176704824372182243

`T((col(n)-row(n))*T(n-1,k-1), T(n-1,k+1))+T(n-1,k+1)` with `a(0)=1`
-/

namespace A071026.P9176704824372182243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) * ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ)) ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) + SequenceMachineLib.triUpRight a n

end

end A071026.P9176704824372182243

namespace A071026

/-- `T((col(n)-row(n))*T(n-1,k-1), T(n-1,k+1))+T(n-1,k+1)` -/
def P9176704824372182243.Spec : Prop :=
  ∀ n, (P9176704824372182243.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P8257985865585087625

`T(T(n-1,k+1), T(row(n)-1, col(n)-T(n-1,k)))` with `a(0)=1`
-/

namespace A071026.P8257985865585087625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) : ℕ) : ℤ)

end

end A071026.P8257985865585087625

namespace A071026

/-- `T(T(n-1,k+1), T(row(n)-1, col(n)-T(n-1,k)))` -/
def P8257985865585087625.Spec : Prop :=
  ∀ n, (P8257985865585087625.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P14109136645866520930

`T(T(n-1,k+1), T(n-1,k-1))+T(1, col(n)-row(n))` with `a(0)=1`
-/

namespace A071026.P14109136645866520930
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) + SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A071026.P14109136645866520930

namespace A071026

/-- `T(T(n-1,k+1), T(n-1,k-1))+T(1, col(n)-row(n))` -/
def P14109136645866520930.Spec : Prop :=
  ∀ n, (P14109136645866520930.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P1868474638125954640

`T(T(n-1,k+1), T(n-1,k-1)-T(1, col(n)-row(n)))` with `a(0)=1`
-/

namespace A071026.P1868474638125954640
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) - ((SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) : ℕ) : ℤ))

end

end A071026.P1868474638125954640

namespace A071026

/-- `T(T(n-1,k+1), T(n-1,k-1)-T(1, col(n)-row(n)))` -/
def P1868474638125954640.Spec : Prop :=
  ∀ n, (P1868474638125954640.a n : ℤ) = A071026 n

end A071026

/-! ## A071026.P2253186586131414993

`T(T(row(n)-1, T(n-1,k-1)+col(n)), T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A071026.P2253186586131414993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triCol n : ℤ) : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ)

end

end A071026.P2253186586131414993

namespace A071026

/-- `T(T(row(n)-1, T(n-1,k-1)+col(n)), T(n-1,k))` -/
def P2253186586131414993.Spec : Prop :=
  ∀ n, (P2253186586131414993.a n : ℤ) = A071026 n

end A071026

/-!
# A071027: Triangle read by rows giving successive states of cellular automaton generated by "Rule 230".

The programs for A071027, the canonical program `A071027.P14267633991690043163` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071027 has offset 0).

The definition of A071027 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071027.P10383722815233221393

`1-and(col(n), T(n-1,k))*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A071027.P10383722815233221393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 - Int.land (SequenceMachineLib.triCol n : ℤ) (SequenceMachineLib.triUp a n) * a (n - 2)

end

end A071027.P10383722815233221393

namespace A071027

/-- `1-and(col(n), T(n-1,k))*a(n-2)` -/
def P10383722815233221393.Spec : Prop :=
  ∀ n, P10383722815233221393.a n = A071027 n

end A071027

/-! ## A071027.P6072554490641360541

`T(row(n)-1, (col(n)-(T(n-1,k)+1))*T(n-1,k-1))` with `a(0)=1`
-/

namespace A071027.P6072554490641360541
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triUp a n + 1 : ℤ)) * ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ))

end

end A071027.P6072554490641360541

namespace A071027

/-- `T(row(n)-1, (col(n)-(T(n-1,k)+1))*T(n-1,k-1))` -/
def P6072554490641360541.Spec : Prop :=
  ∀ n, (P6072554490641360541.a n : ℤ) = A071027 n

end A071027

/-! ## A071027.P304490843437899656

`T(row(n)-1, (col(n)-2)*T(n-1,k)*T(n-1,k-1))` with `a(0)=1`
-/

namespace A071027.P304490843437899656
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) (((SequenceMachineLib.triCol n : ℤ) - 2) * ((SequenceMachineLib.triUp a n : ℕ) : ℤ) * ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ))

end

end A071027.P304490843437899656

namespace A071027

/-- `T(row(n)-1, (col(n)-2)*T(n-1,k)*T(n-1,k-1))` -/
def P304490843437899656.Spec : Prop :=
  ∀ n, (P304490843437899656.a n : ℤ) = A071027 n

end A071027

/-! ## A071027.P3711518071900514984

`(T(row(n)-1, col(n)-2)-1)*T(n-1,k)*T(n-2,k-1)+1` with `a(0)=1`
-/

namespace A071027.P3711518071900514984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triCol n : ℤ) - 2) - 1) * SequenceMachineLib.triUp a n * SequenceMachineLib.triUp2Left a n + 1

end

end A071027.P3711518071900514984

namespace A071027

/-- `(T(row(n)-1, col(n)-2)-1)*T(n-1,k)*T(n-2,k-1)+1` -/
def P3711518071900514984.Spec : Prop :=
  ∀ n, P3711518071900514984.a n = A071027 n

end A071027

/-! ## A071027.P8481418703791642289

`1-(1-T(row(n)-1, col(n)-2))*T(n-1,k)*T(n-2,k-1)` with `a(0)=1`
-/

namespace A071027.P8481418703791642289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triCol n : ℤ) - 2)) * SequenceMachineLib.triUp a n * SequenceMachineLib.triUp2Left a n

end

end A071027.P8481418703791642289

namespace A071027

/-- `1-(1-T(row(n)-1, col(n)-2))*T(n-1,k)*T(n-2,k-1)` -/
def P8481418703791642289.Spec : Prop :=
  ∀ n, P8481418703791642289.a n = A071027 n

end A071027

/-! ## A071027.P14267633991690043163

`char[(∏{p}[A139600(n+1), #]-1)%2+n]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A071027

/-- `char[(∏{p}[A139600(n+1), #]-1)%2+n]` -/
def P14267633991690043163.Spec : Prop :=
  ∀ n, (P14267633991690043163.a n : ℤ) = A071027 n

theorem P14267633991690043163.correct : P14267633991690043163.Spec := by
  intro n
  simp only [A071027]

end A071027

/-! ## A071027.P249060525142709380

`A000035(or(A002260(n+1), A057059(n+2)))`
-/

namespace A071027.P249060525142709380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (Int.lor (A002260 (n + 1)) (A057059 (n + 2))).toNat

end

end A071027.P249060525142709380

namespace A071027

/-- `A000035(or(A002260(n+1), A057059(n+2)))` -/
def P249060525142709380.Spec : Prop :=
  ∀ n, P249060525142709380.a n = A071027 n

end A071027

/-! ## A071027.P4457415754758995926

`A071026(A061579(n))`
-/

namespace A071027.P4457415754758995926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071026 (A061579 n).toNat

end

end A071027.P4457415754758995926

namespace A071027

/-- `A071026(A061579(n))` -/
def P4457415754758995926.Spec : Prop :=
  ∀ n, P4457415754758995926.a n = A071027 n

end A071027

/-! ## A071027.P14617116174000278500

`A106465(A083362(n+1))`
-/

namespace A071027.P14617116174000278500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106465 (A083362 (n + 1)).toNat

end

end A071027.P14617116174000278500

namespace A071027

/-- `A106465(A083362(n+1))` -/
def P14617116174000278500.Spec : Prop :=
  ∀ n, P14617116174000278500.a n = A071027 n

end A071027

/-! ## A071027.P6727959363070291493

`A267853(A063656(n))`
-/

namespace A071027.P6727959363070291493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267853 (A063656 n).toNat

end

end A071027.P6727959363070291493

namespace A071027

/-- `A267853(A063656(n))` -/
def P6727959363070291493.Spec : Prop :=
  ∀ n, P6727959363070291493.a n = A071027 n

end A071027

/-! ## A071027.P10049914048550539516

`A071041(A063656(n+1)-1)`
-/

namespace A071027.P10049914048550539516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071041 (A063656 (n + 1) - 1).toNat

end

end A071027.P10049914048550539516

namespace A071027

/-- `A071041(A063656(n+1)-1)` -/
def P10049914048550539516.Spec : Prop :=
  ∀ n, P10049914048550539516.a n = A071027 n

end A071027

/-! ## A071027.P2421568034981234056

`A230135((n+1)*A060510(n))`
-/

namespace A071027.P2421568034981234056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230135 ((n + 1 : ℤ) * A060510 n).toNat

end

end A071027.P2421568034981234056

namespace A071027

/-- `A230135((n+1)*A060510(n))` -/
def P2421568034981234056.Spec : Prop :=
  ∀ n, P2421568034981234056.a n = A071027 n

end A071027

/-! ## A071027.P18201041542536131001

`A376583(A230135(n+1)+n+1)`
-/

namespace A071027.P18201041542536131001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376583 (A230135 (n + 1) + (n + 1 : ℤ)).toNat

end

end A071027.P18201041542536131001

namespace A071027

/-- `A376583(A230135(n+1)+n+1)` -/
def P18201041542536131001.Spec : Prop :=
  ∀ n, P18201041542536131001.a n = A071027 n

end A071027

/-!
# A071028: Triangle read by rows giving successive states of cellular automaton generated by "Rule 50".

The programs for A071028, the canonical program `A071028.P9767808195763007383` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071028 has offset 0).

The definition of A071028 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071028.P9767808195763007383

`(1+(-1)^A028392(n))/2`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A071028

/-- `(1+(-1)^A028392(n))/2` -/
def P9767808195763007383.Spec : Prop :=
  ∀ n, P9767808195763007383.a n = (A071028 n : ℚ)

end A071028

/-! ## A071028.P2329694681138196664

`(1+(-1)^∑{#}[floor(n/2)-1, floor((n-(#+1))/(#+1))])/2`
-/

namespace A071028.P2329694681138196664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (-1 : ℚ) ^ (∑ k ∈ Finset.range (f1 n + 1).toNat, ⌊((n : ℤ) - (k + 1 : ℤ) : ℚ) / (k + 1 : ℚ)⌋ : ℤ)) / 2

end

end A071028.P2329694681138196664

namespace A071028

/-- `(1+(-1)^∑{#}[floor(n/2)-1, floor((n-(#+1))/(#+1))])/2` -/
def P2329694681138196664.Spec : Prop :=
  ∀ n, P2329694681138196664.a n = (A071028 n : ℚ)

end A071028

/-! ## A071028.P1625022034588871128

`comp[∑[2*n]]%2`
-/

namespace A071028.P1625022034588871128
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2

end

end A071028.P1625022034588871128

namespace A071028

/-- `comp[∑[2*n]]%2` -/
def P1625022034588871128.Spec : Prop :=
  ∀ n, (P1625022034588871128.a n : ℤ) = A071028 n

end A071028

/-! ## A071028.P3291822981633141741

`and(1, comp[∑[2*n]])`
-/

namespace A071028.P3291822981633141741
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A071028.P3291822981633141741

namespace A071028

/-- `and(1, comp[∑[2*n]])` -/
def P3291822981633141741.Spec : Prop :=
  ∀ n, (P3291822981633141741.a n : ℤ) = A071028 n

end A071028

/-! ## A071028.P3396849046802334232

`char[comp[n+comp[∑[n]]]]`
-/

namespace A071028.P3396849046802334232
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A071028.P3396849046802334232

namespace A071028

/-- `char[comp[n+comp[∑[n]]]]` -/
def P3396849046802334232.Spec : Prop :=
  ∀ n, (P3396849046802334232.a n : ℤ) = A071028 n

end A071028

/-! ## A071028.P413407594968862617

`log2(gcd(2, n-floor(sqrt(n))))`
-/

namespace A071028.P413407594968862617
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 ((n : ℤ) - (Nat.sqrt n : ℤ)) : ℝ)

end

end A071028.P413407594968862617

namespace A071028

/-- `log2(gcd(2, n-floor(sqrt(n))))` -/
def P413407594968862617.Spec : Prop :=
  ∀ n, P413407594968862617.a n = (A071028 n : ℝ)

end A071028

/-! ## A071028.P10420633649407850979

`(comp[n²+n]%2)²`
-/

namespace A071028.P10420633649407850979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2) ^ 2

end

end A071028.P10420633649407850979

namespace A071028

/-- `(comp[n²+n]%2)²` -/
def P10420633649407850979.Spec : Prop :=
  ∀ n, (P10420633649407850979.a n : ℤ) = A071028 n

end A071028

/-! ## A071028.P12749878871041417715

`and(1, comp[n²+n])²`
-/

namespace A071028.P12749878871041417715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ 2

end

end A071028.P12749878871041417715

namespace A071028

/-- `and(1, comp[n²+n])²` -/
def P12749878871041417715.Spec : Prop :=
  ∀ n, (P12749878871041417715.a n : ℤ) = A071028 n

end A071028

/-! ## A071028.P1300014883054386256

`(comp[n*(n+1)]%2)^3`
-/

namespace A071028.P1300014883054386256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2) ^ 3

end

end A071028.P1300014883054386256

namespace A071028

/-- `(comp[n*(n+1)]%2)^3` -/
def P1300014883054386256.Spec : Prop :=
  ∀ n, (P1300014883054386256.a n : ℤ) = A071028 n

end A071028

/-! ## A071028.P5711482086488594590

`and(1, comp[n*(n+1)])^3`
-/

namespace A071028.P5711482086488594590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ 3

end

end A071028.P5711482086488594590

namespace A071028

/-- `and(1, comp[n*(n+1)])^3` -/
def P5711482086488594590.Spec : Prop :=
  ∀ n, (P5711482086488594590.a n : ℤ) = A071028 n

end A071028

/-! ## A071028.P6150948040937696370

`char[n²]+1-a(n-1)` with `a(0)=1`
-/

namespace A071028.P6150948040937696370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (1 - a (n - 1))

end

end A071028.P6150948040937696370

namespace A071028

/-- `char[n²]+1-a(n-1)` -/
def P6150948040937696370.Spec : Prop :=
  ∀ n, P6150948040937696370.a n = A071028 n

end A071028

/-! ## A071028.P3125017010518220260

`1-(a(n-1)-char[n²])` with `a(0)=1`
-/

namespace A071028.P3125017010518220260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (a (n - 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A071028.P3125017010518220260

namespace A071028

/-- `1-(a(n-1)-char[n²])` -/
def P3125017010518220260.Spec : Prop :=
  ∀ n, P3125017010518220260.a n = A071028 n

end A071028

/-! ## A071028.P686059462166480209

`1-A397086(n)`
-/

namespace A071028.P686059462166480209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A397086 n

end

end A071028.P686059462166480209

namespace A071028

/-- `1-A397086(n)` -/
def P686059462166480209.Spec : Prop :=
  ∀ n, P686059462166480209.a n = A071028 n

end A071028

/-! ## A071028.P1762016253032452872

`1-∑[A397085(n)]`
-/

namespace A071028.P1762016253032452872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397085 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071028.P1762016253032452872

namespace A071028

/-- `1-∑[A397085(n)]` -/
def P1762016253032452872.Spec : Prop :=
  ∀ n, P1762016253032452872.a n = A071028 n

end A071028

/-! ## A071028.P15370080686596674010

`1-char[A195437(n)]`
-/

namespace A071028.P15370080686596674010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195437 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A071028.P15370080686596674010

namespace A071028

/-- `1-char[A195437(n)]` -/
def P15370080686596674010.Spec : Prop :=
  ∀ n, P15370080686596674010.a n = A071028 n

end A071028

/-! ## A071028.P2012099329867854994

`gcd(2, A028391(n))-1`
-/

namespace A071028.P2012099329867854994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A028391 n) : ℤ) - 1

end

end A071028.P2012099329867854994

namespace A071028

/-- `gcd(2, A028391(n))-1` -/
def P2012099329867854994.Spec : Prop :=
  ∀ n, P2012099329867854994.a n = A071028 n

end A071028

/-! ## A071028.P12885106038490625941

`A010052(n*a(n-1))` with `a(0)=1`
-/

namespace A071028.P12885106038490625941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010052 ((n : ℤ) * a (n - 1)).toNat

end

end A071028.P12885106038490625941

namespace A071028

/-- `A010052(n*a(n-1))` -/
def P12885106038490625941.Spec : Prop :=
  ∀ n, P12885106038490625941.a n = A071028 n

end A071028

/-! ## A071028.P15473730416080822411

`A070886(n*a(n-1))` with `a(0)=1`
-/

namespace A071028.P15473730416080822411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A070886 ((n : ℤ) * a (n - 1)).toNat

end

end A071028.P15473730416080822411

namespace A071028

/-- `A070886(n*a(n-1))` -/
def P15473730416080822411.Spec : Prop :=
  ∀ n, P15473730416080822411.a n = A071028 n

end A071028

/-! ## A071028.P14148540049772709902

`A059841(A028391(n))`
-/

namespace A071028.P14148540049772709902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A028391 n).toNat

end

end A071028.P14148540049772709902

namespace A071028

/-- `A059841(A028391(n))` -/
def P14148540049772709902.Spec : Prop :=
  ∀ n, P14148540049772709902.a n = A071028 n

end A071028

/-! ## A071028.P5354971518643074876

`A003985(A133825(n))`
-/

namespace A071028.P5354971518643074876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003985 (A133825 n).toNat

end

end A071028.P5354971518643074876

namespace A071028

/-- `A003985(A133825(n))` -/
def P5354971518643074876.Spec : Prop :=
  ∀ n, P5354971518643074876.a n = A071028 n

end A071028

/-!
# A071029: Triangle read by rows giving successive states of cellular automaton generated by "Rule 22".

The programs for A071029, the canonical program `A071029.P18335059563736865083` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071029 has offset 0).

The definition of A071029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071029.P18211756150005541113

`A249133(2*(floor(n/4)+ceil(n/4)))`
-/

namespace A071029.P18211756150005541113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249133 (2 * (⌊(n : ℚ) / 4⌋ + ⌈(n : ℚ) / 4⌉)).toNat

end

end A071029.P18211756150005541113

namespace A071029

/-- `A249133(2*(floor(n/4)+ceil(n/4)))` -/
def P18211756150005541113.Spec : Prop :=
  ∀ n, P18211756150005541113.a n = A071029 n

end A071029

/-! ## A071029.P3808172449820098227

`A071030(n)*A071035(n)`
-/

namespace A071029.P3808172449820098227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071030 n * A071035 n

end

end A071029.P3808172449820098227

namespace A071029

/-- `A071030(n)*A071035(n)` -/
def P3808172449820098227.Spec : Prop :=
  ∀ n, P3808172449820098227.a n = A071029 n

end A071029

/-! ## A071029.P14438345840107649048

`A071030(n)*A249133(n)`
-/

namespace A071029.P14438345840107649048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071030 n * A249133 n

end

end A071029.P14438345840107649048

namespace A071029

/-- `A071030(n)*A249133(n)` -/
def P14438345840107649048.Spec : Prop :=
  ∀ n, P14438345840107649048.a n = A071029 n

end A071029

/-! ## A071029.P18335059563736865083

`A070886(or(n, A021913(n)))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A071029

/-- `A070886(or(n, A021913(n)))` -/
def P18335059563736865083.Spec : Prop :=
  ∀ n, P18335059563736865083.a n = A071029 n

theorem P18335059563736865083.correct : P18335059563736865083.Spec := by
  intro n
  simp only [A071029]

end A071029

/-! ## A071029.P14560366948470718015

`A211226(A161983(n))%2`
-/

namespace A071029.P14560366948470718015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211226 (A161983 n).toNat) 2

end

end A071029.P14560366948470718015

namespace A071029

/-- `A211226(A161983(n))%2` -/
def P14560366948470718015.Spec : Prop :=
  ∀ n, P14560366948470718015.a n = A071029 n

end A071029

/-! ## A071029.P1522244874699538124

`and(A058294(A071035(n)+n), A071035(n))`
-/

namespace A071029.P1522244874699538124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A058294 (A071035 n + (n : ℤ)).toNat) (A071035 n)

end

end A071029.P1522244874699538124

namespace A071029

/-- `and(A058294(A071035(n)+n), A071035(n))` -/
def P1522244874699538124.Spec : Prop :=
  ∀ n, P1522244874699538124.a n = A071029 n

end A071029

/-! ## A071029.P17863185048682932018

`and(A058294(n+1), A071035(n))`
-/

namespace A071029.P17863185048682932018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A058294 (n + 1)) (A071035 n)

end

end A071029.P17863185048682932018

namespace A071029

/-- `and(A058294(n+1), A071035(n))` -/
def P17863185048682932018.Spec : Prop :=
  ∀ n, P17863185048682932018.a n = A071029 n

end A071029

/-! ## A071029.P1867085213765530507

`and(A071030(n), A140751(n))`
-/

namespace A071029.P1867085213765530507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A071030 n) (A140751 n)

end

end A071029.P1867085213765530507

namespace A071029

/-- `and(A071030(n), A140751(n))` -/
def P1867085213765530507.Spec : Prop :=
  ∀ n, P1867085213765530507.a n = A071029 n

end A071029

/-! ## A071029.P12674410931214658349

`and(A071041(n), A140751(n))`
-/

namespace A071029.P12674410931214658349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A071041 n) (A140751 n)

end

end A071029.P12674410931214658349

namespace A071029

/-- `and(A071041(n), A140751(n))` -/
def P12674410931214658349.Spec : Prop :=
  ∀ n, P12674410931214658349.a n = A071029 n

end A071029

/-! ## A071029.P12518893421422378365

`A162246(n)%2`
-/

namespace A071029.P12518893421422378365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A162246 n) 2

end

end A071029.P12518893421422378365

namespace A071029

/-- `A162246(n)%2` -/
def P12518893421422378365.Spec : Prop :=
  ∀ n, P12518893421422378365.a n = A071029 n

end A071029

/-!
# A071030: Triangle read by rows giving successive states of cellular automaton generated by "Rule 54".

The programs for A071030, the canonical program `A071030.P1767641529844725810` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071030 has offset 0).

The definition of A071030 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071030.P1767641529844725810

`(∑[∑[n+1]]+floor(sqrt(n)))%2`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071030

/-- `(∑[∑[n+1]]+floor(sqrt(n)))%2` -/
def P1767641529844725810.Spec : Prop :=
  ∀ n, (P1767641529844725810.a n : ℤ) = A071030 n

theorem P1767641529844725810.correct : P1767641529844725810.Spec := by
  intro n
  simp only [A071030]

end A071030

/-! ## A071030.P6398754919081089424

`1-(floor(sqrt(n))²+C(n+3, 3)+1)%2`
-/

namespace A071030.P6398754919081089424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((Nat.sqrt n ^ 2 + Nat.choose (n + 3) 3 + 1) % 2 : ℕ) : ℤ)

end

end A071030.P6398754919081089424

namespace A071030

/-- `1-(floor(sqrt(n))²+C(n+3, 3)+1)%2` -/
def P6398754919081089424.Spec : Prop :=
  ∀ n, P6398754919081089424.a n = A071030 n

end A071030

/-! ## A071030.P5110943520861760208

`A000035(floor(sqrt(n))+4/gcd(4, n))`
-/

namespace A071030.P5110943520861760208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (SequenceMachineLib.roundAway ((Nat.sqrt n : ℚ) + 4 / (Nat.gcd 4 n : ℚ))).toNat

end

end A071030.P5110943520861760208

namespace A071030

/-- `A000035(floor(sqrt(n))+4/gcd(4, n))` -/
def P5110943520861760208.Spec : Prop :=
  ∀ n, P5110943520861760208.a n = A071030 n

end A071030

/-! ## A071030.P2810766981103053463

`and(1, A006218(n)+∑[∑[n+1]])`
-/

namespace A071030.P2810766981103053463
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A006218 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A071030.P2810766981103053463

namespace A071030

/-- `and(1, A006218(n)+∑[∑[n+1]])` -/
def P2810766981103053463.Spec : Prop :=
  ∀ n, P2810766981103053463.a n = A071030 n

end A071030

/-! ## A071030.P18093775022659791383

`and(1, ∑[∑[A267520(n+1)+n]])`
-/

namespace A071030.P18093775022659791383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267520 (n + 1) + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A071030.P18093775022659791383

namespace A071030

/-- `and(1, ∑[∑[A267520(n+1)+n]])` -/
def P18093775022659791383.Spec : Prop :=
  ∀ n, P18093775022659791383.a n = A071030 n

end A071030

/-! ## A071030.P15863157239353733820

`((floor(sqrt(n))²-A033458(n))%2)²`
-/

namespace A071030.P15863157239353733820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((Nat.sqrt n ^ 2 : ℤ) - A033458 n) 2 ^ 2

end

end A071030.P15863157239353733820

namespace A071030

/-- `((floor(sqrt(n))²-A033458(n))%2)²` -/
def P15863157239353733820.Spec : Prop :=
  ∀ n, P15863157239353733820.a n = A071030 n

end A071030

/-! ## A071030.P15259268102798995704

`xor(A152822(n), A397086(n))`
-/

namespace A071030.P15259268102798995704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A152822 n) (A397086 n)

end

end A071030.P15259268102798995704

namespace A071030

/-- `xor(A152822(n), A397086(n))` -/
def P15259268102798995704.Spec : Prop :=
  ∀ n, P15259268102798995704.a n = A071030 n

end A071030

/-! ## A071030.P6525309054702459568

`char[eq[A166486(n), A267034(n+1)]]`
-/

namespace A071030.P6525309054702459568
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267034 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A071030.P6525309054702459568

namespace A071030

/-- `char[eq[A166486(n), A267034(n+1)]]` -/
def P6525309054702459568.Spec : Prop :=
  ∀ n, (P6525309054702459568.a n : ℤ) = A071030 n

end A071030

/-! ## A071030.P4034058050107299745

`A071037(A290562(n+1))`
-/

namespace A071030.P4034058050107299745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071037 (A290562 (n + 1)).toNat

end

end A071030.P4034058050107299745

namespace A071030

/-- `A071037(A290562(n+1))` -/
def P4034058050107299745.Spec : Prop :=
  ∀ n, P4034058050107299745.a n = A071030 n

end A071030

/-! ## A071030.P3809662300780993343

`A118111(A000034(n)+n)*A118111(n)`
-/

namespace A071030.P3809662300780993343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118111 (A000034 n + (n : ℤ)).toNat * A118111 n

end

end A071030.P3809662300780993343

namespace A071030

/-- `A118111(A000034(n)+n)*A118111(n)` -/
def P3809662300780993343.Spec : Prop :=
  ∀ n, P3809662300780993343.a n = A071030 n

end A071030

/-! ## A071030.P4363407894186531257

`and(Δ[(n+1)*A118111(n+1)], A118111(n))`
-/

namespace A071030.P4363407894186531257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A118111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (n + 1) - f1 n) (A118111 n)

end

end A071030.P4363407894186531257

namespace A071030

/-- `and(Δ[(n+1)*A118111(n+1)], A118111(n))` -/
def P4363407894186531257.Spec : Prop :=
  ∀ n, P4363407894186531257.a n = A071030 n

end A071030

/-! ## A071030.P17661838215961869304

`A204175(A047487(n+1))`
-/

namespace A071030.P17661838215961869304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204175 (A047487 (n + 1)).toNat

end

end A071030.P17661838215961869304

namespace A071030

/-- `A204175(A047487(n+1))` -/
def P17661838215961869304.Spec : Prop :=
  ∀ n, P17661838215961869304.a n = A071030 n

end A071030

/-! ## A071030.P2726422700645132674

`A204171(A047409(n+2))`
-/

namespace A071030.P2726422700645132674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204171 (A047409 (n + 2)).toNat

end

end A071030.P2726422700645132674

namespace A071030

/-- `A204171(A047409(n+2))` -/
def P2726422700645132674.Spec : Prop :=
  ∀ n, P2726422700645132674.a n = A071030 n

end A071030

/-!
# A071031: Triangle read by rows giving successive states of cellular automaton generated by "Rule 62".

The programs for A071031, there is no canonical definition to state claims against.
-/

/-! ## A071031.P8325791285755101125

`A071034(A020703(n+1)-1)`
-/

namespace A071031.P8325791285755101125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071034 (A020703 (n + 1) - 1).toNat

end

end A071031.P8325791285755101125

/-! ## A071031.P3990143686230287538

`A071034(A020703(2+n))`
-/

namespace A071031.P3990143686230287538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071034 (A020703 (2 + n)).toNat

end

end A071031.P3990143686230287538

/-! ## A071031.P17583229949002542571

`A266982(A256055(A027960(n)+2))`
-/

namespace A071031.P17583229949002542571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266982 (A256055 (A027960 n + 2).toNat).toNat

end

end A071031.P17583229949002542571

/-! ## A071031.P13574875897760478305

`A083634(A027960(n))%2`
-/

namespace A071031.P13574875897760478305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083634 (A027960 n).toNat) 2

end

end A071031.P13574875897760478305

/-! ## A071031.P14613852669063976265

`A265695(A281873(n+1)-A265695(n))`
-/

namespace A071031.P14613852669063976265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265695 (A281873 (n + 1) - A265695 n).toNat

end

end A071031.P14613852669063976265

/-!
# A071032: Triangle read by rows giving successive states of cellular automaton generated by "Rule 86".

The programs for A071032, there is no canonical definition to state claims against.
-/

/-! ## A071032.P5999933163876373752

`1-A226464(n)`
-/

namespace A071032.P5999933163876373752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A226464 n

end

end A071032.P5999933163876373752

/-! ## A071032.P2541685127305097972

`A070950(A020703(n+2))`
-/

namespace A071032.P2541685127305097972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070950 (A020703 (n + 2)).toNat

end

end A071032.P2541685127305097972

/-! ## A071032.P371397069238971336

`A000007(n*A226464(n))`
-/

namespace A071032.P371397069238971336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ((n : ℤ) * A226464 n).toNat

end

end A071032.P371397069238971336

/-! ## A071032.P5225804179731795095

`A000122(n*A226464(n))`
-/

namespace A071032.P5225804179731795095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 ((n : ℤ) * A226464 n).toNat

end

end A071032.P5225804179731795095

/-! ## A071032.P3699260061269408555

`A057428(n*A226464(n))+1`
-/

namespace A071032.P3699260061269408555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 ((n : ℤ) * A226464 n).toNat + 1

end

end A071032.P3699260061269408555

/-! ## A071032.P14437063396369620873

`A051023(A226464(n)*A327985(n+1))`
-/

namespace A071032.P14437063396369620873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051023 (A226464 n * A327985 (n + 1)).toNat

end

end A071032.P14437063396369620873

/-! ## A071032.P3470494246098876648

`A000010(A070952(n*A226464(n)))%2`
-/

namespace A071032.P3470494246098876648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A070952 ((n : ℤ) * A226464 n).toNat).toNat) 2

end

end A071032.P3470494246098876648

/-! ## A071032.P4373594601015023948

`C(A007318(n), A226464(n)+A007318(n))`
-/

namespace A071032.P4373594601015023948
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007318 n).toNat (A226464 n + A007318 n).toNat

end

end A071032.P4373594601015023948

/-! ## A071032.P5295735695151720146

`C(2, A000041(n)*A226464(n))`
-/

namespace A071032.P5295735695151720146
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A000041 n * A226464 n).toNat

end

end A071032.P5295735695151720146

/-! ## A071032.P13634379403610462625

`A000035(A226464(n)+Δ[n²])`
-/

namespace A071032.P13634379403610462625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A226464 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A071032.P13634379403610462625

/-! ## A071032.P5030033647759426439

`A027656(A000040(n+1)*A226464(n))`
-/

namespace A071032.P5030033647759426439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 (A000040 (n + 1) * A226464 n).toNat

end

end A071032.P5030033647759426439

/-! ## A071032.P12995320125796237070

`A136521(A006005(n+1)*A226464(n))`
-/

namespace A071032.P12995320125796237070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136521 (A006005 (n + 1) * A226464 n).toNat

end

end A071032.P12995320125796237070

/-! ## A071032.P8856300180230233268

`C(2, A000108(n)*A226464(n))`
-/

namespace A071032.P8856300180230233268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A000108 n * A226464 n).toNat

end

end A071032.P8856300180230233268

/-!
# A071033: a(n) = n-th state of cellular automaton generated by "Rule 94" when started with a single ON cell.

The programs for A071033, there is no canonical definition to state claims against.
-/

/-! ## A071033.P4050723064848015158

`A342040(A277954(n))`
-/

namespace A071033.P4050723064848015158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342040 (A277954 n).toNat

end

end A071033.P4050723064848015158

/-! ## A071033.P2662871031881118144

`A007088(A118101(n))`
-/

namespace A071033.P2662871031881118144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A118101 n).toNat

end

end A071033.P2662871031881118144

/-!
# A071034: Triangle read by rows giving successive states of cellular automaton generated by "Rule 118".

The programs for A071034, there is no canonical definition to state claims against.
-/

/-! ## A071034.P8545449507594152744

`A071031(A020703(n+1)-1)`
-/

namespace A071034.P8545449507594152744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071031 (A020703 (n + 1) - 1).toNat

end

end A071034.P8545449507594152744

/-! ## A071034.P12948291180855238322

`A071031(A020703(2+n))`
-/

namespace A071034.P12948291180855238322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071031 (A020703 (2 + n)).toNat

end

end A071034.P12948291180855238322

/-! ## A071034.P6789480132310988636

`A296213(A245712(3*(n+1)))+A071032(n)`
-/

namespace A071034.P6789480132310988636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296213 (A245712 (3 * (n + 1))).toNat + A071032 n

end

end A071034.P6789480132310988636

/-!
# A071035: Triangle read by rows giving successive states of cellular automaton generated by "Rule 126".

The programs for A071035, the canonical program `A071035.P10958573247618889253` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071035 has offset 0).

The definition of A071035 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9901 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071035.P7032916734317892230

`(1-A267417(n))^n`
-/

namespace A071035.P7032916734317892230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A267417 n) ^ n

end

end A071035.P7032916734317892230

namespace A071035

/-- `(1-A267417(n))^n` -/
def P7032916734317892230.Spec : Prop :=
  ∀ n, P7032916734317892230.a n = A071035 n

end A071035

/-! ## A071035.P12531641901161008536

`1-A267417(abs(1-n)+1)`
-/

namespace A071035.P12531641901161008536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A267417 (|1 - (n : ℤ)| + 1).toNat

end

end A071035.P12531641901161008536

namespace A071035

/-- `1-A267417(abs(1-n)+1)` -/
def P12531641901161008536.Spec : Prop :=
  ∀ n, P12531641901161008536.a n = A071035 n

end A071035

/-! ## A071035.P15925543679673568635

`A000007(n*A267417(n))`
-/

namespace A071035.P15925543679673568635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ((n : ℤ) * A267417 n).toNat

end

end A071035.P15925543679673568635

namespace A071035

/-- `A000007(n*A267417(n))` -/
def P15925543679673568635.Spec : Prop :=
  ∀ n, P15925543679673568635.a n = A071035 n

end A071035

/-! ## A071035.P2216104127534218796

`A000122(n*A267417(n))`
-/

namespace A071035.P2216104127534218796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 ((n : ℤ) * A267417 n).toNat

end

end A071035.P2216104127534218796

namespace A071035

/-- `A000122(n*A267417(n))` -/
def P2216104127534218796.Spec : Prop :=
  ∀ n, P2216104127534218796.a n = A071035 n

end A071035

/-! ## A071035.P6880132560739385425

`A002448(n*A267417(n))`
-/

namespace A071035.P6880132560739385425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002448 ((n : ℤ) * A267417 n).toNat

end

end A071035.P6880132560739385425

namespace A071035

/-- `A002448(n*A267417(n))` -/
def P6880132560739385425.Spec : Prop :=
  ∀ n, P6880132560739385425.a n = A071035 n

end A071035

/-! ## A071035.P14253471010660012689

`A010052(n*A267417(n))`
-/

namespace A071035.P14253471010660012689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 ((n : ℤ) * A267417 n).toNat

end

end A071035.P14253471010660012689

namespace A071035

/-- `A010052(n*A267417(n))` -/
def P14253471010660012689.Spec : Prop :=
  ∀ n, P14253471010660012689.a n = A071035 n

end A071035

/-! ## A071035.P1141705766784440161

`xor(A057427(n), A267417(n))`
-/

namespace A071035.P1141705766784440161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A057427 n) (A267417 n)

end

end A071035.P1141705766784440161

namespace A071035

/-- `xor(A057427(n), A267417(n))` -/
def P1141705766784440161.Spec : Prop :=
  ∀ n, P1141705766784440161.a n = A071035 n

end A071035

/-! ## A071035.P13746013731385976012

`1-A057427(n*A267417(n))`
-/

namespace A071035.P13746013731385976012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A057427 ((n : ℤ) * A267417 n).toNat

end

end A071035.P13746013731385976012

namespace A071035

/-- `1-A057427(n*A267417(n))` -/
def P13746013731385976012.Spec : Prop :=
  ∀ n, P13746013731385976012.a n = A071035 n

end A071035

/-! ## A071035.P192322053056273951

`A036987(2*n*A267417(n))`
-/

namespace A071035.P192322053056273951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * ((n : ℤ) * A267417 n)).toNat

end

end A071035.P192322053056273951

namespace A071035

/-- `A036987(2*n*A267417(n))` -/
def P192322053056273951.Spec : Prop :=
  ∀ n, P192322053056273951.a n = A071035 n

end A071035

/-! ## A071035.P14209347510224675601

`A267417(n%(n-A267417(n)))`
-/

namespace A071035.P14209347510224675601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267417 (Int.tmod (n : ℤ) ((n : ℤ) - A267417 n)).toNat

end

end A071035.P14209347510224675601

namespace A071035

/-- `A267417(n%(n-A267417(n)))` -/
def P14209347510224675601.Spec : Prop :=
  ∀ n, P14209347510224675601.a n = A071035 n

end A071035

/-! ## A071035.P1450063148793145228

`A036987(n)+A267442(n)-A267417(n)`
-/

namespace A071035.P1450063148793145228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n + (A267442 n - A267417 n)

end

end A071035.P1450063148793145228

namespace A071035

/-- `A036987(n)+A267442(n)-A267417(n)` -/
def P1450063148793145228.Spec : Prop :=
  ∀ n, P1450063148793145228.a n = A071035 n

end A071035

/-! ## A071035.P17654388372024242632

`A209229(n+1)+A267442(n)-A267417(n)`
-/

namespace A071035.P17654388372024242632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (n + 1) + (A267442 n - A267417 n)

end

end A071035.P17654388372024242632

namespace A071035

/-- `A209229(n+1)+A267442(n)-A267417(n)` -/
def P17654388372024242632.Spec : Prop :=
  ∀ n, P17654388372024242632.a n = A071035 n

end A071035

/-! ## A071035.P15303675133062670475

`A035263(A267417(n)+A194755(a(n-1)+1)+1)` with `a(0)=1`
-/

namespace A071035.P15303675133062670475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A035263 (A267417 n + A194755 (a (n - 1) + 1).toNat + 1).toNat

end

end A071035.P15303675133062670475

namespace A071035

/-- `A035263(A267417(n)+A194755(a(n-1)+1)+1)` -/
def P15303675133062670475.Spec : Prop :=
  ∀ n, P15303675133062670475.a n = A071035 n

end A071035

/-! ## A071035.P10958573247618889253

`A152905(comp[(n+1)²])%2`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071035

/-- `A152905(comp[(n+1)²])%2` -/
def P10958573247618889253.Spec : Prop :=
  ∀ n, P10958573247618889253.a n = A071035 n

theorem P10958573247618889253.correct : P10958573247618889253.Spec := by
  intro n
  simp only [A071035]

end A071035

/-! ## A071035.P11916616475104623479

`A036987((n*A267417(n))²)`
-/

namespace A071035.P11916616475104623479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (((n : ℤ) * A267417 n) ^ 2).toNat

end

end A071035.P11916616475104623479

namespace A071035

/-- `A036987((n*A267417(n))²)` -/
def P11916616475104623479.Spec : Prop :=
  ∀ n, P11916616475104623479.a n = A071035 n

end A071035

/-! ## A071035.P4519093792804474761

`A267417((n*A267417(n))²)`
-/

namespace A071035.P4519093792804474761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267417 (((n : ℤ) * A267417 n) ^ 2).toNat

end

end A071035.P4519093792804474761

namespace A071035

/-- `A267417((n*A267417(n))²)` -/
def P4519093792804474761.Spec : Prop :=
  ∀ n, P4519093792804474761.a n = A071035 n

end A071035

/-! ## A071035.P10275290597369032050

`A258445(n+1)%2`
-/

namespace A071035.P10275290597369032050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A258445 (n + 1)) 2

end

end A071035.P10275290597369032050

namespace A071035

/-- `A258445(n+1)%2` -/
def P10275290597369032050.Spec : Prop :=
  ∀ n, P10275290597369032050.a n = A071035 n

end A071035

/-! ## A071035.P7267255970044670992

`A000035(A258445(n+1))`
-/

namespace A071035.P7267255970044670992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A258445 (n + 1)).toNat

end

end A071035.P7267255970044670992

namespace A071035

/-- `A000035(A258445(n+1))` -/
def P7267255970044670992.Spec : Prop :=
  ∀ n, P7267255970044670992.a n = A071035 n

end A071035

/-! ## A071035.P5181979413162277326

`and(A002064(n), A258445(n+1))`
-/

namespace A071035.P5181979413162277326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002064 n) (A258445 (n + 1))

end

end A071035.P5181979413162277326

namespace A071035

/-- `and(A002064(n), A258445(n+1))` -/
def P5181979413162277326.Spec : Prop :=
  ∀ n, P5181979413162277326.a n = A071035 n

end A071035

/-! ## A071035.P1172600073123065638

`and(A006483(n), A258445(n+1))`
-/

namespace A071035.P1172600073123065638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006483 n) (A258445 (n + 1))

end

end A071035.P1172600073123065638

namespace A071035

/-- `and(A006483(n), A258445(n+1))` -/
def P1172600073123065638.Spec : Prop :=
  ∀ n, P1172600073123065638.a n = A071035 n

end A071035

/-!
# A071036: Triangle read by rows giving successive states of cellular automaton generated by "Rule 150" when started with a single ON cell.

The programs for A071036, the canonical program `A071036.P11876364306411512199` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071036 has offset 0).

The definition of A071036 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071036.P11876364306411512199

`A027907(n)%2`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071036

/-- `A027907(n)%2` -/
def P11876364306411512199.Spec : Prop :=
  ∀ n, P11876364306411512199.a n = A071036 n

theorem P11876364306411512199.correct : P11876364306411512199.Spec := by
  intro n
  simp only [A071036]

end A071036

/-! ## A071036.P465137750754765964

`A059780(n)%2`
-/

namespace A071036.P465137750754765964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059780 n) 2

end

end A071036.P465137750754765964

namespace A071036

/-- `A059780(n)%2` -/
def P465137750754765964.Spec : Prop :=
  ∀ n, P465137750754765964.a n = A071036 n

end A071036

/-! ## A071036.P8723852380096757567

`A084602(n)%2`
-/

namespace A071036.P8723852380096757567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A084602 n) 2

end

end A071036.P8723852380096757567

namespace A071036

/-- `A084602(n)%2` -/
def P8723852380096757567.Spec : Prop :=
  ∀ n, P8723852380096757567.a n = A071036 n

end A071036

/-! ## A071036.P3521664063646674501

`A272866(n)%2`
-/

namespace A071036.P3521664063646674501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A272866 n) 2

end

end A071036.P3521664063646674501

namespace A071036

/-- `A272866(n)%2` -/
def P3521664063646674501.Spec : Prop :=
  ∀ n, P3521664063646674501.a n = A071036 n

end A071036

/-! ## A071036.P5572660689723916108

`and(1, A084610(n))`
-/

namespace A071036.P5572660689723916108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A084610 n)

end

end A071036.P5572660689723916108

namespace A071036

/-- `and(1, A084610(n))` -/
def P5572660689723916108.Spec : Prop :=
  ∀ n, P5572660689723916108.a n = A071036 n

end A071036

/-! ## A071036.P12862306710094516774

`and(1, A084614(n))`
-/

namespace A071036.P12862306710094516774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A084614 n)

end

end A071036.P12862306710094516774

namespace A071036

/-- `and(1, A084614(n))` -/
def P12862306710094516774.Spec : Prop :=
  ∀ n, P12862306710094516774.a n = A071036 n

end A071036

/-! ## A071036.P18382475611293754040

`A000007(A059781(n))`
-/

namespace A071036.P18382475611293754040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A059781 n).toNat

end

end A071036.P18382475611293754040

namespace A071036

/-- `A000007(A059781(n))` -/
def P18382475611293754040.Spec : Prop :=
  ∀ n, P18382475611293754040.a n = A071036 n

end A071036

/-! ## A071036.P2553480417078386520

`A240465(A059781(n)²)`
-/

namespace A071036.P2553480417078386520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240465 (A059781 n ^ 2).toNat

end

end A071036.P2553480417078386520

namespace A071036

/-- `A240465(A059781(n)²)` -/
def P2553480417078386520.Spec : Prop :=
  ∀ n, P2553480417078386520.a n = A071036 n

end A071036

/-! ## A071036.P14683377113387945399

`and(1, A027907(A028310(n)))`
-/

namespace A071036.P14683377113387945399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A027907 (A028310 n).toNat)

end

end A071036.P14683377113387945399

namespace A071036

/-- `and(1, A027907(A028310(n)))` -/
def P14683377113387945399.Spec : Prop :=
  ∀ n, P14683377113387945399.a n = A071036 n

end A071036

/-! ## A071036.P17071892192979435601

`and(1, A027907(n)+A024701(n+1))`
-/

namespace A071036.P17071892192979435601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A027907 n + A024701 (n + 1))

end

end A071036.P17071892192979435601

namespace A071036

/-- `and(1, A027907(n)+A024701(n+1))` -/
def P17071892192979435601.Spec : Prop :=
  ∀ n, P17071892192979435601.a n = A071036 n

end A071036

/-! ## A071036.P730508730407410924

`A299398(lcm(2, A027907(n))/A027907(n))`
-/

namespace A071036.P730508730407410924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299398 (SequenceMachineLib.roundAway ((Int.lcm 2 (A027907 n) : ℚ) / (A027907 n : ℚ))).toNat

end

end A071036.P730508730407410924

namespace A071036

/-- `A299398(lcm(2, A027907(n))/A027907(n))` -/
def P730508730407410924.Spec : Prop :=
  ∀ n, P730508730407410924.a n = A071036 n

end A071036

/-! ## A071036.P11790580819566094018

`A026374(A007606(n+1)-1)%2`
-/

namespace A071036.P11790580819566094018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026374 (A007606 (n + 1) - 1).toNat) 2

end

end A071036.P11790580819566094018

namespace A071036

/-- `A026374(A007606(n+1)-1)%2` -/
def P11790580819566094018.Spec : Prop :=
  ∀ n, P11790580819566094018.a n = A071036 n

end A071036

/-! ## A071036.P908231442594712247

`A182153(2*n)%2`
-/

namespace A071036.P908231442594712247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182153 (2 * n)) 2

end

end A071036.P908231442594712247

namespace A071036

/-- `A182153(2*n)%2` -/
def P908231442594712247.Spec : Prop :=
  ∀ n, P908231442594712247.a n = A071036 n

end A071036

/-! ## A071036.P6365782307823531954

`and(1, A156918(n))`
-/

namespace A071036.P6365782307823531954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A156918 n)

end

end A071036.P6365782307823531954

namespace A071036

/-- `and(1, A156918(n))` -/
def P6365782307823531954.Spec : Prop :=
  ∀ n, P6365782307823531954.a n = A071036 n

end A071036

/-! ## A071036.P13968400432074268098

`and(1, A156890(n+1))`
-/

namespace A071036.P13968400432074268098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A156890 (n + 1))

end

end A071036.P13968400432074268098

namespace A071036

/-- `and(1, A156890(n+1))` -/
def P13968400432074268098.Spec : Prop :=
  ∀ n, P13968400432074268098.a n = A071036 n

end A071036

/-! ## A071036.P12571257355102670112

`A291845(n)%2`
-/

namespace A071036.P12571257355102670112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A291845 n) 2

end

end A071036.P12571257355102670112

namespace A071036

/-- `A291845(n)%2` -/
def P12571257355102670112.Spec : Prop :=
  ∀ n, P12571257355102670112.a n = A071036 n

end A071036

/-! ## A071036.P6361774378707207552

`A065747(n+1)%2`
-/

namespace A071036.P6361774378707207552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065747 (n + 1)) 2

end

end A071036.P6361774378707207552

namespace A071036

/-- `A065747(n+1)%2` -/
def P6361774378707207552.Spec : Prop :=
  ∀ n, P6361774378707207552.a n = A071036 n

end A071036

/-! ## A071036.P9645188194175441870

`and(A059780(n), A174692(n))`
-/

namespace A071036.P9645188194175441870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A059780 n) (A174692 n)

end

end A071036.P9645188194175441870

namespace A071036

/-- `and(A059780(n), A174692(n))` -/
def P9645188194175441870.Spec : Prop :=
  ∀ n, P9645188194175441870.a n = A071036 n

end A071036

/-! ## A071036.P3994189790163175486

`and(A027907(n), A048578(n))`
-/

namespace A071036.P3994189790163175486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A027907 n) (A048578 n)

end

end A071036.P3994189790163175486

namespace A071036

/-- `and(A027907(n), A048578(n))` -/
def P3994189790163175486.Spec : Prop :=
  ∀ n, P3994189790163175486.a n = A071036 n

end A071036

/-! ## A071036.P17864977082657666586

`and(A020737(n), A027907(n))`
-/

namespace A071036.P17864977082657666586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020737 n) (A027907 n)

end

end A071036.P17864977082657666586

namespace A071036

/-- `and(A020737(n), A027907(n))` -/
def P17864977082657666586.Spec : Prop :=
  ∀ n, P17864977082657666586.a n = A071036 n

end A071036

/-!
# A071037: Triangle read by rows giving successive states of cellular automaton generated by "Rule 158".

The programs for A071037, the canonical program `A071037.P9726721186916925675` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071037 has offset 0).

The definition of A071037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071037.P4793969078325812405

`A118111(xor(n, A071030(n)))`
-/

namespace A071037.P4793969078325812405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118111 (Int.xor (n : ℤ) (A071030 n)).toNat

end

end A071037.P4793969078325812405

namespace A071037

/-- `A118111(xor(n, A071030(n)))` -/
def P4793969078325812405.Spec : Prop :=
  ∀ n, P4793969078325812405.a n = A071037 n

end A071037

/-! ## A071037.P11189881926868990568

`A071040(A020703(n+1)-1)`
-/

namespace A071037.P11189881926868990568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071040 (A020703 (n + 1) - 1).toNat

end

end A071037.P11189881926868990568

namespace A071037

/-- `A071040(A020703(n+1)-1)` -/
def P11189881926868990568.Spec : Prop :=
  ∀ n, P11189881926868990568.a n = A071037 n

end A071037

/-! ## A071037.P9726721186916925675

`A071030(A052928(n*A071030(n+1)))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A071037

/-- `A071030(A052928(n*A071030(n+1)))` -/
def P9726721186916925675.Spec : Prop :=
  ∀ n, P9726721186916925675.a n = A071037 n

theorem P9726721186916925675.correct : P9726721186916925675.Spec := by
  intro n
  simp only [A071037]

end A071037

/-! ## A071037.P4329466924816963447

`A071040(A020703(n+2))`
-/

namespace A071037.P4329466924816963447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071040 (A020703 (n + 2)).toNat

end

end A071037.P4329466924816963447

namespace A071037

/-- `A071040(A020703(n+2))` -/
def P4329466924816963447.Spec : Prop :=
  ∀ n, P4329466924816963447.a n = A071037 n

end A071037

/-! ## A071037.P276494103586766104

`A337264(A375750(n+1))`
-/

namespace A071037.P276494103586766104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337264 (A375750 (n + 1)).toNat

end

end A071037.P276494103586766104

namespace A071037

/-- `A337264(A375750(n+1))` -/
def P276494103586766104.Spec : Prop :=
  ∀ n, P276494103586766104.a n = A071037 n

end A071037

/-!
# A071038: Triangle read by rows giving successive states of cellular automaton generated by "Rule 182".

The programs for A071038, the canonical program `A071038.P17318321795555523488` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071038 has offset 0).

The definition of A071038 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071038.P17318321795555523488

`A057427(and(A071797(1+n), A080883(n)))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071038

/-- `A057427(and(A071797(1+n), A080883(n)))` -/
def P17318321795555523488.Spec : Prop :=
  ∀ n, P17318321795555523488.a n = A071038 n

theorem P17318321795555523488.correct : P17318321795555523488.Spec := by
  intro n
  simp only [A071038]

end A071038

/-! ## A071038.P15929276063608361462

`A266754(∑[A000122(n)+1])`
-/

namespace A071038.P15929276063608361462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266754 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A071038.P15929276063608361462

namespace A071038

/-- `A266754(∑[A000122(n)+1])` -/
def P15929276063608361462.Spec : Prop :=
  ∀ n, P15929276063608361462.a n = A071038 n

end A071038

/-! ## A071038.P4613323632317724426

`1-A070886(eq[A258998(n+1), A258998(n)])`
-/

namespace A071038.P4613323632317724426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A070886 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A071038.P4613323632317724426

namespace A071038

/-- `1-A070886(eq[A258998(n+1), A258998(n)])` -/
def P4613323632317724426.Spec : Prop :=
  ∀ n, P4613323632317724426.a n = A071038 n

end A071038

/-! ## A071038.P11490871075006623756

`A219463(lt[A210521(n+1), n]+1)`
-/

namespace A071038.P11490871075006623756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210521 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219463 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A071038.P11490871075006623756

namespace A071038

/-- `A219463(lt[A210521(n+1), n]+1)` -/
def P11490871075006623756.Spec : Prop :=
  ∀ n, P11490871075006623756.a n = A071038 n

end A071038

/-! ## A071038.P15543257805882801795

`log2(gcd(2, Δ[A247642(n)]))`
-/

namespace A071038.P15543257805882801795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247642 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (f1 (n + 1) - f1 n) : ℝ)

end

end A071038.P15543257805882801795

namespace A071038

/-- `log2(gcd(2, Δ[A247642(n)]))` -/
def P15543257805882801795.Spec : Prop :=
  ∀ n, P15543257805882801795.a n = (A071038 n : ℝ)

end A071038

/-! ## A071038.P10320515817070322096

`Δ[A000035(A247642(n)+n)]²`
-/

namespace A071038.P10320515817070322096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A247642 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A071038.P10320515817070322096

namespace A071038

/-- `Δ[A000035(A247642(n)+n)]²` -/
def P10320515817070322096.Spec : Prop :=
  ∀ n, P10320515817070322096.a n = A071038 n

end A071038

/-! ## A071038.P5843089507500324252

`A000035(Δ[A000035(A247642(n))]+1)`
-/

namespace A071038.P5843089507500324252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A247642 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (f1 (n + 1) - f1 n + 1).toNat

end

end A071038.P5843089507500324252

namespace A071038

/-- `A000035(Δ[A000035(A247642(n))]+1)` -/
def P5843089507500324252.Spec : Prop :=
  ∀ n, P5843089507500324252.a n = A071038 n

end A071038

/-!
# A071040: Triangle read by rows giving successive states of cellular automaton generated by "Rule 214".

The programs for A071040, the canonical program `A071040.P15735918044442240438` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071040 has offset 0).

The definition of A071040 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071040.P12725424497412849082

`A071041(A140201(n))`
-/

namespace A071040.P12725424497412849082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071041 (A140201 n).toNat

end

end A071040.P12725424497412849082

namespace A071040

/-- `A071041(A140201(n))` -/
def P12725424497412849082.Spec : Prop :=
  ∀ n, P12725424497412849082.a n = A071040 n

end A071040

/-! ## A071040.P15735918044442240438

`A071037(A020703(n+1)-1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071040

/-- `A071037(A020703(n+1)-1)` -/
def P15735918044442240438.Spec : Prop :=
  ∀ n, P15735918044442240438.a n = A071040 n

theorem P15735918044442240438.correct : P15735918044442240438.Spec := by
  intro n
  simp only [A071040]

end A071040

/-! ## A071040.P7342565286185913398

`A071037(xor(1, n+1))`
-/

namespace A071040.P7342565286185913398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071037 (Nat.xor 1 (n + 1))

end

end A071040.P7342565286185913398

namespace A071040

/-- `A071037(xor(1, n+1))` -/
def P7342565286185913398.Spec : Prop :=
  ∀ n, P7342565286185913398.a n = A071040 n

end A071040

/-! ## A071040.P4320443377760083677

`A189301(A313435(n+1))`
-/

namespace A071040.P4320443377760083677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189301 (A313435 (n + 1)).toNat

end

end A071040.P4320443377760083677

namespace A071040

/-- `A189301(A313435(n+1))` -/
def P4320443377760083677.Spec : Prop :=
  ∀ n, P4320443377760083677.a n = A071040 n

end A071040

/-!
# A071041: Triangle read by rows giving successive states of cellular automaton generated by "Rule 246".

The programs for A071041, the canonical program `A071041.P15932926825950590640` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071041 has offset 0).

The definition of A071041 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071041.P15858290221236594867

`char[comp[A079896(1+2*n)]]`
-/

namespace A071041.P15858290221236594867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079896 (1 + 2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A071041.P15858290221236594867

namespace A071041

/-- `char[comp[A079896(1+2*n)]]` -/
def P15858290221236594867.Spec : Prop :=
  ∀ n, (P15858290221236594867.a n : ℤ) = A071041 n

end A071041

/-! ## A071041.P12924252002665939320

`and(1, gcd(comp[n²+n], A134227(n+1)))`
-/

namespace A071041.P12924252002665939320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Int.gcd (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) (A134227 (n + 1)))

end

end A071041.P12924252002665939320

namespace A071041

/-- `and(1, gcd(comp[n²+n], A134227(n+1)))` -/
def P12924252002665939320.Spec : Prop :=
  ∀ n, (P12924252002665939320.a n : ℤ) = A071041 n

end A071041

/-! ## A071041.P13159765197798856387

`(and(C(n+2, 2), comp[A028387(n)])+1)%2`
-/

namespace A071041.P13159765197798856387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land (Nat.choose (n + 2) 2) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) + 1) % 2

end

end A071041.P13159765197798856387

namespace A071041

/-- `(and(C(n+2, 2), comp[A028387(n)])+1)%2` -/
def P13159765197798856387.Spec : Prop :=
  ∀ n, (P13159765197798856387.a n : ℤ) = A071041 n

end A071041

/-! ## A071041.P13760682100799508542

`char[n+1-∑[A258998(n)+∑[n+1]]%2]`
-/

namespace A071041.P13760682100799508542
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258998 n + ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - Int.tmod (∑ j ∈ Finset.range (n + 1), f2 j) 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A071041.P13760682100799508542

namespace A071041

/-- `char[n+1-∑[A258998(n)+∑[n+1]]%2]` -/
def P13760682100799508542.Spec : Prop :=
  ∀ n, (P13760682100799508542.a n : ℤ) = A071041 n

end A071041

/-! ## A071041.P5114273483051845937

`A166486(A080883(n))`
-/

namespace A071041.P5114273483051845937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 (A080883 n).toNat

end

end A071041.P5114273483051845937

namespace A071041

/-- `A166486(A080883(n))` -/
def P5114273483051845937.Spec : Prop :=
  ∀ n, P5114273483051845937.a n = A071041 n

end A071041

/-! ## A071041.P15781672066888675508

`A118111(A159966(n))`
-/

namespace A071041.P15781672066888675508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118111 (A159966 n).toNat

end

end A071041.P15781672066888675508

namespace A071041

/-- `A118111(A159966(n))` -/
def P15781672066888675508.Spec : Prop :=
  ∀ n, P15781672066888675508.a n = A071041 n

end A071041

/-! ## A071041.P15932926825950590640

`A071040(A351782(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A071041

/-- `A071040(A351782(n+1))` -/
def P15932926825950590640.Spec : Prop :=
  ∀ n, P15932926825950590640.a n = A071041 n

theorem P15932926825950590640.correct : P15932926825950590640.Spec := by
  intro n
  simp only [A071041]

end A071041

/-! ## A071041.P11425343139816124671

`A071030(n*A133872(n))`
-/

namespace A071041.P11425343139816124671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071030 ((n : ℤ) * A133872 n).toNat

end

end A071041.P11425343139816124671

namespace A071041

/-- `A071030(n*A133872(n))` -/
def P11425343139816124671.Spec : Prop :=
  ∀ n, P11425343139816124671.a n = A071041 n

end A071041

/-! ## A071041.P13824192366733652576

`or(A071028(n), A071040(n))`
-/

namespace A071041.P13824192366733652576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A071028 n) (A071040 n)

end

end A071041.P13824192366733652576

namespace A071041

/-- `or(A071028(n), A071040(n))` -/
def P13824192366733652576.Spec : Prop :=
  ∀ n, P13824192366733652576.a n = A071041 n

end A071041

/-! ## A071041.P16676903319592849144

`A071017(Δ[A071040(n)]+1)`
-/

namespace A071041.P16676903319592849144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071017 (f1 (n + 1) - f1 n + 1).toNat

end

end A071041.P16676903319592849144

namespace A071041

/-- `A071017(Δ[A071040(n)]+1)` -/
def P16676903319592849144.Spec : Prop :=
  ∀ n, P16676903319592849144.a n = A071041 n

end A071041

/-! ## A071041.P4254111543591427741

`A071028(Δ[A071040(n)]+1)`
-/

namespace A071041.P4254111543591427741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071028 (f1 (n + 1) - f1 n + 1).toNat

end

end A071041.P4254111543591427741

namespace A071041

/-- `A071028(Δ[A071040(n)]+1)` -/
def P4254111543591427741.Spec : Prop :=
  ∀ n, P4254111543591427741.a n = A071041 n

end A071041

/-! ## A071041.P11487262879771151172

`A118111(xor(1, n+1))`
-/

namespace A071041.P11487262879771151172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118111 (Nat.xor 1 (n + 1))

end

end A071041.P11487262879771151172

namespace A071041

/-- `A118111(xor(1, n+1))` -/
def P11487262879771151172.Spec : Prop :=
  ∀ n, P11487262879771151172.a n = A071041 n

end A071041

/-!
# A071042: Number of 0's in n-th row of triangle in A070886.

The programs for A071042, the canonical program `A071042.P13851763813653764625` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071042 has offset 0).

The definition of A071042 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071042.P13851763813653764625

`n+A048967(n)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A071042

/-- `n+A048967(n)` -/
def P13851763813653764625.Spec : Prop :=
  ∀ n, P13851763813653764625.a n = A071042 n

theorem P13851763813653764625.correct : P13851763813653764625.Spec := by
  intro n
  simp only [A071042]

end A071042

/-! ## A071042.P7878263453328580596

`2*n+1-A001316(n)`
-/

namespace A071042.P7878263453328580596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - A001316 n

end

end A071042.P7878263453328580596

namespace A071042

/-- `2*n+1-A001316(n)` -/
def P7878263453328580596.Spec : Prop :=
  ∀ n, P7878263453328580596.a n = A071042 n

end A071042

/-! ## A071042.P6338527992711505497

`2*n-2^A000120(n)+1`
-/

namespace A071042.P6338527992711505497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) - (2 : ℚ) ^ (A000120 n : ℤ) + 1

end

end A071042.P6338527992711505497

namespace A071042

/-- `2*n-2^A000120(n)+1` -/
def P6338527992711505497.Spec : Prop :=
  ∀ n, P6338527992711505497.a n = (A071042 n : ℚ)

end A071042

/-! ## A071042.P851954242817260387

`2*n-a(n-a(floor(n/2)))` with `a(0)=0, a(1)=1`
-/

namespace A071042.P851954242817260387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (2 * n : ℤ) - a ((n : ℤ) - a ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A071042.P851954242817260387

namespace A071042

/-- `2*n-a(n-a(floor(n/2)))` -/
def P851954242817260387.Spec : Prop :=
  ∀ n, P851954242817260387.a n = A071042 n

end A071042

/-! ## A071042.P7160162904531807056

`Δ[n²]-2^(n-(∑[val(n+1, 2)]-val(n+1, 2)))`
-/

namespace A071042.P7160162904531807056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) - (2 : ℚ) ^ ((n : ℤ) - (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (SequenceMachineLib.valuation (n + 1) 2 : ℤ)) : ℤ)

end

end A071042.P7160162904531807056

namespace A071042

/-- `Δ[n²]-2^(n-(∑[val(n+1, 2)]-val(n+1, 2)))` -/
def P7160162904531807056.Spec : Prop :=
  ∀ n, P7160162904531807056.a n = (A071042 n : ℚ)

end A071042

/-! ## A071042.P6729917204698765525

`1-2^(n-(∑[val(n+1, 2)]-val(n+1, 2)))+n+n`
-/

namespace A071042.P6729917204698765525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (2 : ℚ) ^ ((n : ℤ) - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (SequenceMachineLib.valuation (n + 1) 2 : ℤ)) : ℤ) + (n : ℚ) + (n : ℚ)

end

end A071042.P6729917204698765525

namespace A071042

/-- `1-2^(n-(∑[val(n+1, 2)]-val(n+1, 2)))+n+n` -/
def P6729917204698765525.Spec : Prop :=
  ∀ n, P6729917204698765525.a n = (A071042 n : ℚ)

end A071042

/-! ## A071042.P9988570321267933843

`2*n-A038573(n)`
-/

namespace A071042.P9988570321267933843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A038573 n

end

end A071042.P9988570321267933843

namespace A071042

/-- `2*n-A038573(n)` -/
def P9988570321267933843.Spec : Prop :=
  ∀ n, P9988570321267933843.a n = A071042 n

end A071042

/-! ## A071042.P17864610676186352543

`Δ[n²-A006046(n)]`
-/

namespace A071042.P17864610676186352543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A006046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071042.P17864610676186352543

namespace A071042

/-- `Δ[n²-A006046(n)]` -/
def P17864610676186352543.Spec : Prop :=
  ∀ n, P17864610676186352543.a n = A071042 n

end A071042

/-! ## A071042.P14348865109310562365

`Δ[n²]-sqrt(A102376(n))`
-/

namespace A071042.P14348865109310562365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ) - Real.sqrt (A102376 n : ℝ)

end

end A071042.P14348865109310562365

namespace A071042

/-- `Δ[n²]-sqrt(A102376(n))` -/
def P14348865109310562365.Spec : Prop :=
  ∀ n, P14348865109310562365.a n = (A071042 n : ℝ)

end A071042

/-! ## A071042.P1698465794074242256

`A261366(n+1)-1+n`
-/

namespace A071042.P1698465794074242256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261366 (n + 1) - 1 + (n : ℤ)

end

end A071042.P1698465794074242256

namespace A071042

/-- `A261366(n+1)-1+n` -/
def P1698465794074242256.Spec : Prop :=
  ∀ n, P1698465794074242256.a n = A071042 n

end A071042

/-! ## A071042.P16679945469239162902

`Δ[n²]-A060632(2*n)`
-/

namespace A071042.P16679945469239162902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A060632 (2 * n)

end

end A071042.P16679945469239162902

namespace A071042

/-- `Δ[n²]-A060632(2*n)` -/
def P16679945469239162902.Spec : Prop :=
  ∀ n, P16679945469239162902.a n = A071042 n

end A071042

/-! ## A071042.P2417078414964201522

`A048967(n)-A001489(n)`
-/

namespace A071042.P2417078414964201522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048967 n - A001489 n

end

end A071042.P2417078414964201522

namespace A071042

/-- `A048967(n)-A001489(n)` -/
def P2417078414964201522.Spec : Prop :=
  ∀ n, P2417078414964201522.a n = A071042 n

/-- Found by the tactic `unfold_references`. -/
theorem P2417078414964201522.correct : P2417078414964201522.Spec := by
  intro n
  simp only [A071042, Nat.add_sub_cancel, A071042.P2417078414964201522.a, A071042.P13851763813653764625.a, A001489, A001489.P15233530513763566776.a, A048967, A048967.P3595347913858362397.a, A000120, A000120.P2816527436160941581.a, A219843, A219843.P18379057056590791838.a, A000225, A000225.P6535533121115206393.a, A001317, A001317.P8261653114070389448.a, A005187, A005187.P3874015513960485494.a, A048724, A048724.P638821554898421701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A071042

/-! ## A071042.P8228721248225363700

`2*n-A000225(A000120(n))`
-/

namespace A071042.P8228721248225363700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A000225 (A000120 n).toNat

end

end A071042.P8228721248225363700

namespace A071042

/-- `2*n-A000225(A000120(n))` -/
def P8228721248225363700.Spec : Prop :=
  ∀ n, P8228721248225363700.a n = A071042 n

end A071042

/-! ## A071042.P17528106012042400783

`2*n-A004483(A001316(n))`
-/

namespace A071042.P17528106012042400783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A004483 (A001316 n).toNat

end

end A071042.P17528106012042400783

namespace A071042

/-- `2*n-A004483(A001316(n))` -/
def P17528106012042400783.Spec : Prop :=
  ∀ n, P17528106012042400783.a n = A071042 n

end A071042

/-! ## A071042.P17067628664680944267

`2*n-A006257(A073137(n))`
-/

namespace A071042.P17067628664680944267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A006257 (A073137 n).toNat

end

end A071042.P17067628664680944267

namespace A071042

/-- `2*n-A006257(A073137(n))` -/
def P17067628664680944267.Spec : Prop :=
  ∀ n, P17067628664680944267.a n = A071042 n

end A071042

/-! ## A071042.P8412213279118453956

`2*n-A331856(A073138(n))`
-/

namespace A071042.P8412213279118453956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A331856 (A073138 n).toNat

end

end A071042.P8412213279118453956

namespace A071042

/-- `2*n-A331856(A073138(n))` -/
def P8412213279118453956.Spec : Prop :=
  ∀ n, P8412213279118453956.a n = A071042 n

end A071042

/-! ## A071042.P18425337452177670342

`A001316(n)+A064405(n)+n`
-/

namespace A071042.P18425337452177670342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n + (A064405 n + (n : ℤ))

end

end A071042.P18425337452177670342

namespace A071042

/-- `A001316(n)+A064405(n)+n` -/
def P18425337452177670342.Spec : Prop :=
  ∀ n, P18425337452177670342.a n = A071042 n

end A071042

/-! ## A071042.P10442982750232619360

`A016777(n)-(A001316(n)+n)`
-/

namespace A071042.P10442982750232619360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n - (A001316 n + (n : ℤ))

end

end A071042.P10442982750232619360

namespace A071042

/-- `A016777(n)-(A001316(n)+n)` -/
def P10442982750232619360.Spec : Prop :=
  ∀ n, P10442982750232619360.a n = A071042 n

end A071042

/-! ## A071042.P6623354926888699143

`A006046(n)+n-A267700(n)`
-/

namespace A071042.P6623354926888699143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 n + ((n : ℤ) - A267700 n)

end

end A071042.P6623354926888699143

namespace A071042

/-- `A006046(n)+n-A267700(n)` -/
def P6623354926888699143.Spec : Prop :=
  ∀ n, P6623354926888699143.a n = A071042 n

end A071042

/-! ## A071042.P11767743777744093829

`Δ[A267583(n)]-2`
-/

namespace A071042.P11767743777744093829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267583 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A071042.P11767743777744093829

namespace A071042

/-- `Δ[A267583(n)]-2` -/
def P11767743777744093829.Spec : Prop :=
  ∀ n, P11767743777744093829.a n = A071042 n

end A071042

/-!
# A071043: Number of 0's in n-th row of triangle in A071029.

The programs for A071043, the canonical program `A071043.P6466129346200666607` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071043 has offset 0).

The definition of A071043 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071043.P11341858980628220702

`Δ[A266384(abs(1-n))]`
-/

namespace A071043.P11341858980628220702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266384 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071043.P11341858980628220702

namespace A071043

/-- `Δ[A266384(abs(1-n))]` -/
def P11341858980628220702.Spec : Prop :=
  ∀ n, P11341858980628220702.a n = A071043 n

end A071043

/-! ## A071043.P4958146797183388223

`Δ[n²]-A071044(n)`
-/

namespace A071043.P4958146797183388223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A071044 n

end

end A071043.P4958146797183388223

namespace A071043

/-- `Δ[n²]-A071044(n)` -/
def P4958146797183388223.Spec : Prop :=
  ∀ n, P4958146797183388223.a n = A071043 n

end A071043

/-! ## A071043.P147500246547409076

`2*n-A071044(n%(n+1))+1`
-/

namespace A071043.P147500246547409076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A071044 (n % (n + 1)) + 1

end

end A071043.P147500246547409076

namespace A071043

/-- `2*n-A071044(n%(n+1))+1` -/
def P147500246547409076.Spec : Prop :=
  ∀ n, P147500246547409076.a n = A071043 n

end A071043

/-! ## A071043.P2411007562066765695

`A005843(n)+1-A071044(n)`
-/

namespace A071043.P2411007562066765695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A071044 n)

end

end A071043.P2411007562066765695

namespace A071043

/-- `A005843(n)+1-A071044(n)` -/
def P2411007562066765695.Spec : Prop :=
  ∀ n, P2411007562066765695.a n = A071043 n

end A071043

/-! ## A071043.P6466129346200666607

`A060632(n)+A064405(n)+n`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071043

/-- `A060632(n)+A064405(n)+n` -/
def P6466129346200666607.Spec : Prop :=
  ∀ n, P6466129346200666607.a n = A071043 n

theorem P6466129346200666607.correct : P6466129346200666607.Spec := by
  intro n
  simp only [A071043]

end A071043

/-! ## A071043.P428447320935503653

`A048967(A060632(n))+2*A048967(n)`
-/

namespace A071043.P428447320935503653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048967 (A060632 n).toNat + 2 * A048967 n

end

end A071043.P428447320935503653

namespace A071043

/-- `A048967(A060632(n))+2*A048967(n)` -/
def P428447320935503653.Spec : Prop :=
  ∀ n, P428447320935503653.a n = A071043 n

end A071043

/-! ## A071043.P12369569074229748585

`A266384(n)-A266384(A004273(n)-n)`
-/

namespace A071043.P12369569074229748585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266384 n - A266384 (A004273 n - (n : ℤ)).toNat

end

end A071043.P12369569074229748585

namespace A071043

/-- `A266384(n)-A266384(A004273(n)-n)` -/
def P12369569074229748585.Spec : Prop :=
  ∀ n, P12369569074229748585.a n = A071043 n

end A071043

/-! ## A071043.P15728892793724171901

`A000290(n+1)-(A071044(n)+A000290(n))`
-/

namespace A071043.P15728892793724171901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) - (A071044 n + A000290 n)

end

end A071043.P15728892793724171901

namespace A071043

/-- `A000290(n+1)-(A071044(n)+A000290(n))` -/
def P15728892793724171901.Spec : Prop :=
  ∀ n, P15728892793724171901.a n = A071043 n

end A071043

/-! ## A071043.P11493866447723239543

`A060632(n)+A064405(2*n)`
-/

namespace A071043.P11493866447723239543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 n + A064405 (2 * n)

end

end A071043.P11493866447723239543

namespace A071043

/-- `A060632(n)+A064405(2*n)` -/
def P11493866447723239543.Spec : Prop :=
  ∀ n, P11493866447723239543.a n = A071043 n

end A071043

/-! ## A071043.P3619735126865287819

`A249732(2*n)+A163000(n)`
-/

namespace A071043.P3619735126865287819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249732 (2 * n) + A163000 n

end

end A071043.P3619735126865287819

namespace A071043

/-- `A249732(2*n)+A163000(n)` -/
def P3619735126865287819.Spec : Prop :=
  ∀ n, P3619735126865287819.a n = A071043 n

end A071043

/-! ## A071043.P11644773456218850221

`A061898(A061898(n+1))+n-A071044(n)`
-/

namespace A071043.P11644773456218850221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061898 (A061898 (n + 1)).toNat + ((n : ℤ) - A071044 n)

end

end A071043.P11644773456218850221

namespace A071043

/-- `A061898(A061898(n+1))+n-A071044(n)` -/
def P11644773456218850221.Spec : Prop :=
  ∀ n, P11644773456218850221.a n = A071043 n

end A071043

/-!
# A071044: Number of ON cells at generation n of 1-D CA defined by Rule 22, starting with a single ON cell.

The programs for A071044, the canonical program `A071044.P797005529311355379` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071044 has offset 0).

The definition of A071044 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071044.P797005529311355379

`2*a(and(n-2, n))` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071044

/-- `2*a(and(n-2, n))` -/
def P797005529311355379.Spec : Prop :=
  ∀ n, (P797005529311355379.a n : ℤ) = A071044 n

theorem P797005529311355379.correct : P797005529311355379.Spec := by
  intro n
  simp only [A071044]

end A071044

/-! ## A071044.P6255384815207178671

`2*a(n-2^floor(log2(n)))` with `a(0)=1, a(1)=3`
-/

namespace A071044.P6255384815207178671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 2 ^ Nat.log 2 n)

end

end A071044.P6255384815207178671

namespace A071044

/-- `2*a(n-2^floor(log2(n)))` -/
def P6255384815207178671.Spec : Prop :=
  ∀ n, (P6255384815207178671.a n : ℤ) = A071044 n

end A071044

/-! ## A071044.P787727061939311609

`sqrt(A164032(1+n))`
-/

namespace A071044.P787727061939311609
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A164032 (1 + n) : ℝ)

end

end A071044.P787727061939311609

namespace A071044

/-- `sqrt(A164032(1+n))` -/
def P787727061939311609.Spec : Prop :=
  ∀ n, P787727061939311609.a n = (A071044 n : ℝ)

end A071044

/-! ## A071044.P12037542849103910331

`Δ[n²]-A071043(n)`
-/

namespace A071044.P12037542849103910331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A071043 n

end

end A071044.P12037542849103910331

namespace A071044

/-- `Δ[n²]-A071043(n)` -/
def P12037542849103910331.Spec : Prop :=
  ∀ n, P12037542849103910331.a n = A071044 n

end A071044

/-! ## A071044.P18160447887932447351

`floor(2*a(A053645(n)))` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A071044.P18160447887932447351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (A053645 n).toNat

end

end A071044.P18160447887932447351

namespace A071044

/-- `floor(2*a(A053645(n)))` -/
def P18160447887932447351.Spec : Prop :=
  ∀ n, (P18160447887932447351.a n : ℤ) = A071044 n

end A071044

/-! ## A071044.P5203703852092610695

`3^(n%2)*A060632(n)`
-/

namespace A071044.P5203703852092610695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n % 2) : ℤ) * A060632 n

end

end A071044.P5203703852092610695

namespace A071044

/-- `3^(n%2)*A060632(n)` -/
def P5203703852092610695.Spec : Prop :=
  ∀ n, P5203703852092610695.a n = A071044 n

end A071044

/-! ## A071044.P18210264433022729071

`A333219(A361145(n+1))`
-/

namespace A071044.P18210264433022729071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333219 (A361145 (n + 1)).toNat

end

end A071044.P18210264433022729071

namespace A071044

/-- `A333219(A361145(n+1))` -/
def P18210264433022729071.Spec : Prop :=
  ∀ n, P18210264433022729071.a n = A071044 n

end A071044

/-! ## A071044.P8122949207458695982

`A117973(n)-A060632(n)`
-/

namespace A071044.P8122949207458695982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117973 n - A060632 n

end

end A071044.P8122949207458695982

namespace A071044

/-- `A117973(n)-A060632(n)` -/
def P8122949207458695982.Spec : Prop :=
  ∀ n, P8122949207458695982.a n = A071044 n

end A071044

/-! ## A071044.P14279666698855524588

`A309255(n)-A064405(n)`
-/

namespace A071044.P14279666698855524588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309255 n - A064405 n

end

end A071044.P14279666698855524588

namespace A071044

/-- `A309255(n)-A064405(n)` -/
def P14279666698855524588.Spec : Prop :=
  ∀ n, P14279666698855524588.a n = A071044 n

end A071044

/-! ## A071044.P14052644245618116503

`A010684(n)*A060632(n)`
-/

namespace A071044.P14052644245618116503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A060632 n

end

end A071044.P14052644245618116503

namespace A071044

/-- `A010684(n)*A060632(n)` -/
def P14052644245618116503.Spec : Prop :=
  ∀ n, P14052644245618116503.a n = A071044 n

end A071044

/-! ## A071044.P14310646787970117102

`A160713(n)/A176059(n)`
-/

namespace A071044.P14310646787970117102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160713 n : ℚ) / (A176059 n : ℚ)

end

end A071044.P14310646787970117102

namespace A071044

/-- `A160713(n)/A176059(n)` -/
def P14310646787970117102.Spec : Prop :=
  ∀ n, P14310646787970117102.a n = (A071044 n : ℚ)

end A071044

/-! ## A071044.P11650208621420255375

`A256257(n)/A226294(n)`
-/

namespace A071044.P11650208621420255375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A256257 n : ℚ) / (A226294 n : ℚ)

end

end A071044.P11650208621420255375

namespace A071044

/-- `A256257(n)/A226294(n)` -/
def P11650208621420255375.Spec : Prop :=
  ∀ n, P11650208621420255375.a n = (A071044 n : ℚ)

end A071044

/-! ## A071044.P15682771744947599353

`or(A001316(n), A060632(n))`
-/

namespace A071044.P15682771744947599353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001316 n) (A060632 n)

end

end A071044.P15682771744947599353

namespace A071044

/-- `or(A001316(n), A060632(n))` -/
def P15682771744947599353.Spec : Prop :=
  ∀ n, P15682771744947599353.a n = A071044 n

end A071044

/-! ## A071044.P3337293541688228155

`A160745(n+1)/A176040(n)`
-/

namespace A071044.P3337293541688228155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160745 (n + 1) : ℚ) / (A176040 n : ℚ)

end

end A071044.P3337293541688228155

namespace A071044

/-- `A160745(n+1)/A176040(n)` -/
def P3337293541688228155.Spec : Prop :=
  ∀ n, P3337293541688228155.a n = (A071044 n : ℚ)

end A071044

/-! ## A071044.P265146736407712993

`(2-A033999(n))*A060632(n)`
-/

namespace A071044.P265146736407712993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A033999 n) * A060632 n

end

end A071044.P265146736407712993

namespace A071044

/-- `(2-A033999(n))*A060632(n)` -/
def P265146736407712993.Spec : Prop :=
  ∀ n, P265146736407712993.a n = A071044 n

end A071044

/-! ## A071044.P1808209436110294655

`A001316(n)/2*A010693(n)`
-/

namespace A071044.P1808209436110294655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001316 n : ℚ) / 2 * (A010693 n : ℚ)

end

end A071044.P1808209436110294655

namespace A071044

/-- `A001316(n)/2*A010693(n)` -/
def P1808209436110294655.Spec : Prop :=
  ∀ n, P1808209436110294655.a n = (A071044 n : ℚ)

end A071044

/-! ## A071044.P5259078299605998542

`A160745(n+1)%A117973(n)`
-/

namespace A071044.P5259078299605998542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A160745 (n + 1)) (A117973 n)

end

end A071044.P5259078299605998542

namespace A071044

/-- `A160745(n+1)%A117973(n)` -/
def P5259078299605998542.Spec : Prop :=
  ∀ n, P5259078299605998542.a n = A071044 n

end A071044

/-! ## A071044.P14529322998050188335

`or(A060632(2*n), A060632(n))`
-/

namespace A071044.P14529322998050188335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A060632 (2 * n)) (A060632 n)

end

end A071044.P14529322998050188335

namespace A071044

/-- `or(A060632(2*n), A060632(n))` -/
def P14529322998050188335.Spec : Prop :=
  ∀ n, P14529322998050188335.a n = A071044 n

end A071044

/-! ## A071044.P15901761533747391218

`A001316(Δ[n²])-A060632(n)`
-/

namespace A071044.P15901761533747391218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A060632 n

end

end A071044.P15901761533747391218

namespace A071044

/-- `A001316(Δ[n²])-A060632(n)` -/
def P15901761533747391218.Spec : Prop :=
  ∀ n, P15901761533747391218.a n = A071044 n

end A071044

/-! ## A071044.P13055297803290956261

`and(A151787(n+1), A160745(n+1))`
-/

namespace A071044.P13055297803290956261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A151787 (n + 1)) (A160745 (n + 1))

end

end A071044.P13055297803290956261

namespace A071044

/-- `and(A151787(n+1), A160745(n+1))` -/
def P13055297803290956261.Spec : Prop :=
  ∀ n, P13055297803290956261.a n = A071044 n

end A071044

/-!
# A071045: Number of 0's in n-th row of triangle in A071030.

The programs for A071045, the canonical program `A071045.P5706604392575141894` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071045 has offset 0).

The definition of A071045 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071045.P5706604392575141894

`(n²-1)%(2*n+1)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071045

/-- `(n²-1)%(2*n+1)` -/
def P5706604392575141894.Spec : Prop :=
  ∀ n, P5706604392575141894.a n = A071045 n

theorem P5706604392575141894.correct : P5706604392575141894.Spec := by
  intro n
  simp only [A071045]

end A071045

/-! ## A071045.P17037680596510512586

`ogf((3x^2+x^3)/(1-2x^2+x^4))`
-/

namespace A071045.P17037680596510512586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, 1] [1, 0, -2, 0, 1] n

end

end A071045.P17037680596510512586

namespace A071045

/-- `ogf((3x^2+x^3)/(1-2x^2+x^4))` -/
def P17037680596510512586.Spec : Prop :=
  ∀ n, P17037680596510512586.a n = A071045 n

end A071045

/-! ## A071045.P2585116150802157283

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=1`
-/

namespace A071045.P2585116150802157283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 3, 1] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A071045.P2585116150802157283

namespace A071045

/-- `2*a(n-2)-a(n-4)` -/
def P2585116150802157283.Spec : Prop :=
  ∀ n, P2585116150802157283.a n = A071045 n

end A071045

/-! ## A071045.P14571918498759082342

`n+((-1)^n*(2*n+1)-1)/4`
-/

namespace A071045.P14571918498759082342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) + ((-1) ^ n * (2 * n + 1 : ℤ) - 1 : ℚ) / 4

end

end A071045.P14571918498759082342

namespace A071045

/-- `n+((-1)^n*(2*n+1)-1)/4` -/
def P14571918498759082342.Spec : Prop :=
  ∀ n, P14571918498759082342.a n = (A071045 n : ℚ)

end A071045

/-! ## A071045.P12563367985021045569

`Δ[(∑[n%2]-1)*n]`
-/

namespace A071045.P12563367985021045569
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071045.P12563367985021045569

namespace A071045

/-- `Δ[(∑[n%2]-1)*n]` -/
def P12563367985021045569.Spec : Prop :=
  ∀ n, P12563367985021045569.a n = A071045 n

end A071045

/-! ## A071045.P8471484889527353534

`Δ[n*∑[and(1, n)]]-1`
-/

namespace A071045.P8471484889527353534
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A071045.P8471484889527353534

namespace A071045

/-- `Δ[n*∑[and(1, n)]]-1` -/
def P8471484889527353534.Spec : Prop :=
  ∀ n, P8471484889527353534.a n = A071045 n

end A071045

/-! ## A071045.P6044923582558964860

`Δ[gcd(n, ∑[n])]+n-1`
-/

namespace A071045.P6044923582558964860
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n : ℤ) - 1)

end

end A071045.P6044923582558964860

namespace A071045

/-- `Δ[gcd(n, ∑[n])]+n-1` -/
def P6044923582558964860.Spec : Prop :=
  ∀ n, P6044923582558964860.a n = A071045 n

end A071045

/-! ## A071045.P11357111943880947644

`Δ[lcm(2, n)]/2+n-1`
-/

namespace A071045.P11357111943880947644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / 2 + ((n : ℤ) - 1 : ℚ)

end

end A071045.P11357111943880947644

namespace A071045

/-- `Δ[lcm(2, n)]/2+n-1` -/
def P11357111943880947644.Spec : Prop :=
  ∀ n, P11357111943880947644.a n = (A071045 n : ℚ)

end A071045

/-! ## A071045.P13917415234383772335

`xor(-Δ[n*ceil(n/2)], -1)`
-/

namespace A071045.P13917415234383772335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(f1 (n + 1) - f1 n)) (-1)

end

end A071045.P13917415234383772335

namespace A071045

/-- `xor(-Δ[n*ceil(n/2)], -1)` -/
def P13917415234383772335.Spec : Prop :=
  ∀ n, P13917415234383772335.a n = A071045 n

end A071045

/-! ## A071045.P10236676769604135313

`∑[xor(1, 2-a(n-1))]` with `a(0)=0, a(1)=0`
-/

namespace A071045.P10236676769604135313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  Int.xor 1 (2 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071045.P10236676769604135313

namespace A071045

/-- `∑[xor(1, 2-a(n-1))]` -/
def P10236676769604135313.Spec : Prop :=
  ∀ n, P10236676769604135313.a n = A071045 n

end A071045

/-! ## A071045.P17194708537271318768

`floor(gcd(2*n, n²)-n/2)`
-/

namespace A071045.P17194708537271318768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.gcd (2 * n) (n ^ 2) : ℚ) - (n : ℚ) / 2⌋

end

end A071045.P17194708537271318768

namespace A071045

/-- `floor(gcd(2*n, n²)-n/2)` -/
def P17194708537271318768.Spec : Prop :=
  ∀ n, P17194708537271318768.a n = A071045 n

end A071045

/-! ## A071045.P1841412035728927845

`a(n-2)+(-1)^n+2` with `a(0)=0, a(1)=0`
-/

namespace A071045.P1841412035728927845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 2) + ((-1) ^ n + 2)

end

end A071045.P1841412035728927845

namespace A071045

/-- `a(n-2)+(-1)^n+2` -/
def P1841412035728927845.Spec : Prop :=
  ∀ n, P1841412035728927845.a n = A071045 n

end A071045

/-! ## A071045.P2422665178691916391

`n-Δ[gcd(n+2, floor((n+2)/2))]`
-/

namespace A071045.P2422665178691916391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) ⌊(n + 2 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A071045.P2422665178691916391

namespace A071045

/-- `n-Δ[gcd(n+2, floor((n+2)/2))]` -/
def P2422665178691916391.Spec : Prop :=
  ∀ n, P2422665178691916391.a n = A071045 n

end A071045

/-! ## A071045.P17560057936099364716

`∑[2-(a(n-1)-(-1)^n)]` with `a(0)=0, a(1)=0`
-/

namespace A071045.P17560057936099364716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  2 - (f1 (n - 1) - (-1) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071045.P17560057936099364716

namespace A071045

/-- `∑[2-(a(n-1)-(-1)^n)]` -/
def P17560057936099364716.Spec : Prop :=
  ∀ n, P17560057936099364716.a n = A071045 n

end A071045

/-! ## A071045.P7266946759324256008

`2*n-∑[2*n]%(2*n+1)`
-/

namespace A071045.P7266946759324256008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (((∑ j ∈ Finset.range (n + 1), f1 j) % (2 * n + 1) : ℕ) : ℤ)

end

end A071045.P7266946759324256008

namespace A071045

/-- `2*n-∑[2*n]%(2*n+1)` -/
def P7266946759324256008.Spec : Prop :=
  ∀ n, P7266946759324256008.a n = A071045 n

end A071045

/-! ## A071045.P15462723166893632644

`∑[4-a(n-1)]-a(n-1)` with `a(0)=0, a(1)=0, a(2)=3`
-/

namespace A071045.P15462723166893632644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 3] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 3] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A071045.P15462723166893632644

namespace A071045

/-- `∑[4-a(n-1)]-a(n-1)` -/
def P15462723166893632644.Spec : Prop :=
  ∀ n, P15462723166893632644.a n = A071045 n

end A071045

/-! ## A071045.P14108783830392578400

`-(-((n+1)*(n-1))%(2*n+1))`
-/

namespace A071045.P14108783830392578400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.tmod (-((n + 1 : ℤ) * ((n : ℤ) - 1))) (2 * n + 1 : ℤ)

end

end A071045.P14108783830392578400

namespace A071045

/-- `-(-((n+1)*(n-1))%(2*n+1))` -/
def P14108783830392578400.Spec : Prop :=
  ∀ n, P14108783830392578400.a n = A071045 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P14108783830392578400.correct : P14108783830392578400.Spec := by
  intro n
  simp only [A071045, Nat.add_sub_cancel, A071045.P14108783830392578400.a, A071045.P5706604392575141894.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A071045

/-! ## A071045.P10795148750692105120

`floor((lcm(n+1, 2*n)-∑[n])/(n+1))`
-/

namespace A071045.P10795148750692105120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.lcm (n + 1) (2 * n) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℚ) / (n + 1 : ℚ)⌋

end

end A071045.P10795148750692105120

namespace A071045

/-- `floor((lcm(n+1, 2*n)-∑[n])/(n+1))` -/
def P10795148750692105120.Spec : Prop :=
  ∀ n, P10795148750692105120.a n = A071045 n

end A071045

/-! ## A071045.P3247199454833537563

`((2*n+1)*and(1, n+1)+n-1)/2`
-/

namespace A071045.P3247199454833537563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * n + 1) * Nat.land 1 (n + 1) : ℤ) + ((n : ℤ) - 1) : ℚ) / 2

end

end A071045.P3247199454833537563

namespace A071045

/-- `((2*n+1)*and(1, n+1)+n-1)/2` -/
def P3247199454833537563.Spec : Prop :=
  ∀ n, P3247199454833537563.a n = (A071045 n : ℚ)

end A071045

/-! ## A071045.P173025105107613391

`a(n-3)+a(n-2)+4-a(n-1)` with `a(0)=0, a(1)=0, a(2)=3`
-/

namespace A071045.P173025105107613391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 3] fun n a =>
  a (n - 3) + a (n - 2) + 4 - a (n - 1)

end

end A071045.P173025105107613391

namespace A071045

/-- `a(n-3)+a(n-2)+4-a(n-1)` -/
def P173025105107613391.Spec : Prop :=
  ∀ n, P173025105107613391.a n = A071045 n

end A071045

/-!
# A071046: Number of 0's in n-th row of triangle in A071031, cellular automaton "rule 62".

The programs for A071046, the canonical program `A071046.P14189912899326059712` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071046 has offset 0).

The definition of A071046 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071046.P10547113419779666478

`ogf((2x^2+x^3+4x^4+x^5+x^6)/(1-x^3-x^4+x^7))`
-/

namespace A071046.P10547113419779666478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 1, 4, 1, 1] [1, 0, 0, -1, -1, 0, 0, 1] n

end

end A071046.P10547113419779666478

namespace A071046

/-- `ogf((2x^2+x^3+4x^4+x^5+x^6)/(1-x^3-x^4+x^7))` -/
def P10547113419779666478.Spec : Prop :=
  ∀ n, P10547113419779666478.a n = A071046 n

end A071046

/-! ## A071046.P14189912899326059712

`A005408(n)-A071047(n)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A071046

/-- `A005408(n)-A071047(n)` -/
def P14189912899326059712.Spec : Prop :=
  ∀ n, P14189912899326059712.a n = A071046 n

theorem P14189912899326059712.correct : P14189912899326059712.Spec := by
  intro n
  simp only [A071046]

end A071046

/-! ## A071046.P10610159258529121014

`Δ[A266813(abs(1-n))]`
-/

namespace A071046.P10610159258529121014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266813 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071046.P10610159258529121014

namespace A071046

/-- `Δ[A266813(abs(1-n))]` -/
def P10610159258529121014.Spec : Prop :=
  ∀ n, P10610159258529121014.a n = A071046 n

end A071046

/-! ## A071046.P15855530758738215239

`Δ[n²]-A071047(n)`
-/

namespace A071046.P15855530758738215239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A071047 n

end

end A071046.P15855530758738215239

namespace A071046

/-- `Δ[n²]-A071047(n)` -/
def P15855530758738215239.Spec : Prop :=
  ∀ n, P15855530758738215239.a n = A071046 n

/-- Found by the tactic `unfold_references`. -/
theorem P15855530758738215239.correct : P15855530758738215239.Spec := by
  intro n
  simp only [A071046, Nat.add_sub_cancel, A071046.P15855530758738215239.f1, A071046.P15855530758738215239.a, A071046.P14189912899326059712.a, A005408, A005408.P17437947328870227736.a, A071047, A071047.P10031969095208124587.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A071046

/-! ## A071046.P9954245977152676769

`A317439(n+1)%A071047(n)`
-/

namespace A071046.P9954245977152676769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A317439 (n + 1)) (A071047 n)

end

end A071046.P9954245977152676769

namespace A071046

/-- `A317439(n+1)%A071047(n)` -/
def P9954245977152676769.Spec : Prop :=
  ∀ n, P9954245977152676769.a n = A071046 n

end A071046

/-! ## A071046.P10046016618039546828

`A000027(2*n+1)%A071047(n)`
-/

namespace A071046.P10046016618039546828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (2 * n + 1)) (A071047 n)

end

end A071046.P10046016618039546828

namespace A071046

/-- `A000027(2*n+1)%A071047(n)` -/
def P10046016618039546828.Spec : Prop :=
  ∀ n, P10046016618039546828.a n = A071046 n

end A071046

/-! ## A071046.P6930441651136851614

`A000027(n+1)+n-A071047(n)`
-/

namespace A071046.P6930441651136851614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + ((n : ℤ) - A071047 n)

end

end A071046.P6930441651136851614

namespace A071046

/-- `A000027(n+1)+n-A071047(n)` -/
def P6930441651136851614.Spec : Prop :=
  ∀ n, P6930441651136851614.a n = A071046 n

/-- Found by the tactic `unfold_references`. -/
theorem P6930441651136851614.correct : P6930441651136851614.Spec := by
  intro n
  simp only [A071046, Nat.add_sub_cancel, A071046.P6930441651136851614.a, A071046.P14189912899326059712.a, A000027, A000027.P10331202704469894836.a, A005408, A005408.P17437947328870227736.a, A071047, A071047.P10031969095208124587.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A071046

/-! ## A071046.P13581332608839828578

`A071047(n)-A317107(A071047(n)-n)`
-/

namespace A071046.P13581332608839828578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071047 n - A317107 (A071047 n - (n : ℤ)).toNat

end

end A071046.P13581332608839828578

namespace A071046

/-- `A071047(n)-A317107(A071047(n)-n)` -/
def P13581332608839828578.Spec : Prop :=
  ∀ n, P13581332608839828578.a n = A071046 n

end A071046

/-! ## A071046.P5834002172388432101

`A071047(n)-A317439(A071047(n)-n)`
-/

namespace A071046.P5834002172388432101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071047 n - A317439 (A071047 n - (n : ℤ)).toNat

end

end A071046.P5834002172388432101

namespace A071046

/-- `A071047(n)-A317439(A071047(n)-n)` -/
def P5834002172388432101.Spec : Prop :=
  ∀ n, P5834002172388432101.a n = A071046 n

end A071046

/-! ## A071046.P14885903178984242917

`A235451(n)-A080513(A004526(n+1))`
-/

namespace A071046.P14885903178984242917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235451 n - A080513 (A004526 (n + 1)).toNat

end

end A071046.P14885903178984242917

namespace A071046

/-- `A235451(n)-A080513(A004526(n+1))` -/
def P14885903178984242917.Spec : Prop :=
  ∀ n, P14885903178984242917.a n = A071046 n

end A071046

/-! ## A071046.P2599994442919624915

`A267451(n+2)-2`
-/

namespace A071046.P2599994442919624915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267451 (n + 2) - 2

end

end A071046.P2599994442919624915

namespace A071046

/-- `A267451(n+2)-2` -/
def P2599994442919624915.Spec : Prop :=
  ∀ n, P2599994442919624915.a n = A071046 n

end A071046

/-! ## A071046.P15420259096676482913

`Δ[A267452(n+1)]-2`
-/

namespace A071046.P15420259096676482913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267452 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A071046.P15420259096676482913

namespace A071046

/-- `Δ[A267452(n+1)]-2` -/
def P15420259096676482913.Spec : Prop :=
  ∀ n, P15420259096676482913.a n = A071046 n

end A071046

/-! ## A071046.P458452297549395549

`n+3-A267453(n+2)+n`
-/

namespace A071046.P458452297549395549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - A267453 (n + 2) + (n : ℤ)

end

end A071046.P458452297549395549

namespace A071046

/-- `n+3-A267453(n+2)+n` -/
def P458452297549395549.Spec : Prop :=
  ∀ n, P458452297549395549.a n = A071046 n

end A071046

/-! ## A071046.P204601931925491407

`Δ[(n+1)²-A267454(n+1)]`
-/

namespace A071046.P204601931925491407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A267454 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071046.P204601931925491407

namespace A071046

/-- `Δ[(n+1)²-A267454(n+1)]` -/
def P204601931925491407.Spec : Prop :=
  ∀ n, P204601931925491407.a n = A071046 n

end A071046

/-! ## A071046.P11244675487858659156

`A008647(A091574(2*n))-A008647(n+3)`
-/

namespace A071046.P11244675487858659156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008647 (A091574 (2 * n)).toNat - A008647 (n + 3)

end

end A071046.P11244675487858659156

namespace A071046

/-- `A008647(A091574(2*n))-A008647(n+3)` -/
def P11244675487858659156.Spec : Prop :=
  ∀ n, P11244675487858659156.a n = A071046 n

end A071046

/-!
# A071047: Number of 1's in n-th row of triangle in A071031, cellular automaton "rule 62".

The programs for A071047, the canonical program `A071047.P10031969095208124587` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071047 has offset 0).

The definition of A071047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071047.P10031969095208124587

`ogf((1+3x+3x^2+5x^3+x^4+2x^5)/(1-x^3-x^4+x^7))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071047

/-- `ogf((1+3x+3x^2+5x^3+x^4+2x^5)/(1-x^3-x^4+x^7))` -/
def P10031969095208124587.Spec : Prop :=
  ∀ n, P10031969095208124587.a n = A071047 n

theorem P10031969095208124587.correct : P10031969095208124587.Spec := by
  intro n
  simp only [A071047]

end A071047

/-! ## A071047.P8562155599971371129

`Δ[n²]-A071046(n)`
-/

namespace A071047.P8562155599971371129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A071046 n

end

end A071047.P8562155599971371129

namespace A071047

/-- `Δ[n²]-A071046(n)` -/
def P8562155599971371129.Spec : Prop :=
  ∀ n, P8562155599971371129.a n = A071047 n

/-- Found by the tactic `unfold_references`. -/
theorem P8562155599971371129.correct : P8562155599971371129.Spec := by
  intro n
  simp only [A071047, Nat.add_sub_cancel, A071047.P8562155599971371129.f1, A071047.P8562155599971371129.a, A071047.P10031969095208124587.a, A071046, A071046.P14189912899326059712.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A071047

/-! ## A071047.P9966194194123707907

`A004773(n+1)+A004396(n)-A071046(n)`
-/

namespace A071047.P9966194194123707907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (n + 1) + (A004396 n - A071046 n)

end

end A071047.P9966194194123707907

namespace A071047

/-- `A004773(n+1)+A004396(n)-A071046(n)` -/
def P9966194194123707907.Spec : Prop :=
  ∀ n, P9966194194123707907.a n = A071047 n

end A071047

/-! ## A071047.P7925740127715489524

`A267453(2+n)-2`
-/

namespace A071047.P7925740127715489524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267453 (2 + n) - 2

end

end A071047.P7925740127715489524

namespace A071047

/-- `A267453(2+n)-2` -/
def P7925740127715489524.Spec : Prop :=
  ∀ n, P7925740127715489524.a n = A071047 n

end A071047

/-! ## A071047.P10148217821388693792

`Δ[A267454(n+1)]-2`
-/

namespace A071047.P10148217821388693792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267454 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A071047.P10148217821388693792

namespace A071047

/-- `Δ[A267454(n+1)]-2` -/
def P10148217821388693792.Spec : Prop :=
  ∀ n, P10148217821388693792.a n = A071047 n

end A071047

/-! ## A071047.P10270121589391341729

`∑[2-Δ[A267451(n+1)]]`
-/

namespace A071047.P10270121589391341729
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267451 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071047.P10270121589391341729

namespace A071047

/-- `∑[2-Δ[A267451(n+1)]]` -/
def P10270121589391341729.Spec : Prop :=
  ∀ n, P10270121589391341729.a n = A071047 n

end A071047

/-! ## A071047.P10361509851478196605

`n+3-A267451(n+2)+n`
-/

namespace A071047.P10361509851478196605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - A267451 (n + 2) + (n : ℤ)

end

end A071047.P10361509851478196605

namespace A071047

/-- `n+3-A267451(n+2)+n` -/
def P10361509851478196605.Spec : Prop :=
  ∀ n, P10361509851478196605.a n = A071047 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10361509851478196605.correct : P10361509851478196605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A071047, Nat.add_sub_cancel, A071047.P10361509851478196605.a, A071047.P10031969095208124587.a, A267451, A267451.P12065212408125967274.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 3, 3, 5, 1, 2] [1, 0, 0, -1, -1, 0, 0, 1] [1] [1, 0, 0, -1, -1, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A071047

/-! ## A071047.P8235896538073061582

`Δ[(n+1)²-A267452(n+1)]`
-/

namespace A071047.P8235896538073061582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A267452 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071047.P8235896538073061582

namespace A071047

/-- `Δ[(n+1)²-A267452(n+1)]` -/
def P8235896538073061582.Spec : Prop :=
  ∀ n, P8235896538073061582.a n = A071047 n

end A071047

/-! ## A071047.P15341109546872059042

`A267454(n+2)-(A267454(n+1)+2)`
-/

namespace A071047.P15341109546872059042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267454 (n + 2) - (A267454 (n + 1) + 2)

end

end A071047.P15341109546872059042

namespace A071047

/-- `A267454(n+2)-(A267454(n+1)+2)` -/
def P15341109546872059042.Spec : Prop :=
  ∀ n, P15341109546872059042.a n = A071047 n

end A071047

/-! ## A071047.P8898869966244932356

`A004526(gcd(3, n)+5*A004526(n+1))`
-/

namespace A071047.P8898869966244932356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 ((Nat.gcd 3 n : ℤ) + 5 * A004526 (n + 1)).toNat

end

end A071047.P8898869966244932356

namespace A071047

/-- `A004526(gcd(3, n)+5*A004526(n+1))` -/
def P8898869966244932356.Spec : Prop :=
  ∀ n, P8898869966244932356.a n = A071047 n

end A071047

/-!
# A071048: Number of 0's in n-th row of triangle in A070887.

The programs for A071048, there is no canonical definition to state claims against.
-/

/-! ## A071048.P10306008476813112154

`A246027(n)+1`
-/

namespace A071048.P10306008476813112154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246027 n + 1

end

end A071048.P10306008476813112154

/-! ## A071048.P15418314661745580539

`A265322(n)-n`
-/

namespace A071048.P15418314661745580539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265322 n - (n : ℤ)

end

end A071048.P15418314661745580539

/-! ## A071048.P15699254111898327111

`∑[1-A151931(n)]`
-/

namespace A071048.P15699254111898327111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A151931 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071048.P15699254111898327111

/-! ## A071048.P9435238105331124248

`1+n-A071049(n)`
-/

namespace A071048.P9435238105331124248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) - A071049 n

end

end A071048.P9435238105331124248

/-! ## A071048.P9656026435847205127

`(A265322(n%(n+1))+1)%(n+1)`
-/

namespace A071048.P9656026435847205127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A265322 (n % (n + 1)) + 1) (n + 1 : ℤ)

end

end A071048.P9656026435847205127

/-! ## A071048.P4624232464733851320

`n-A023443(A071049(n))`
-/

namespace A071048.P4624232464733851320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A023443 (A071049 n).toNat

end

end A071048.P4624232464733851320

/-! ## A071048.P14461841897787605373

`A265322(n)%A028310(n)`
-/

namespace A071048.P14461841897787605373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A265322 n) (A028310 n)

end

end A071048.P14461841897787605373

/-! ## A071048.P4715499230981159223

`A001478(n+1)+A265322(n)+1`
-/

namespace A071048.P4715499230981159223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A265322 n + 1)

end

end A071048.P4715499230981159223

/-! ## A071048.P6039241533291973338

`∑{digits}[A267356(n), 1-#]`
-/

namespace A071048.P6039241533291973338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267356 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - (x : ℤ)).sum

end

end A071048.P6039241533291973338

/-!
# A071049: Number of 1's in n-th generation of 1-D CA using Rule 110, started with a single 1.

The programs for A071049, there is no canonical definition to state claims against.
-/

/-! ## A071049.P14297363967229217174

`∑[A151931(n)]`
-/

namespace A071049.P14297363967229217174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151931 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071049.P14297363967229217174

/-! ## A071049.P11867572170152463922

`n-A246027(n)`
-/

namespace A071049.P11867572170152463922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A246027 n

end

end A071049.P11867572170152463922

/-! ## A071049.P16879486874797675706

`1+n-A071048(n)`
-/

namespace A071049.P16879486874797675706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) - A071048 n

end

end A071049.P16879486874797675706

/-! ## A071049.P5719327396898872896

`Δ[n²]-A265322(n)`
-/

namespace A071049.P5719327396898872896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A265322 n

end

end A071049.P5719327396898872896

/-! ## A071049.P11075186829514493154

`∑[1-Δ[A071048(abs(1-n))]]`
-/

namespace A071049.P11075186829514493154
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071048 |1 - (n : ℤ)|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071049.P11075186829514493154

/-! ## A071049.P7986977906441657167

`n+1-A265322(n%(n+1))+n`
-/

namespace A071049.P7986977906441657167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A265322 (n % (n + 1)) + (n : ℤ)

end

end A071049.P7986977906441657167

/-! ## A071049.P1232594044315224497

`n-A023443(A071048(n))`
-/

namespace A071049.P1232594044315224497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A023443 (A071048 n).toNat

end

end A071049.P1232594044315224497

/-! ## A071049.P5755809725131121217

`n-A023443(A265322(n)-n)`
-/

namespace A071049.P5755809725131121217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A023443 (A265322 n - (n : ℤ)).toNat

end

end A071049.P5755809725131121217

/-! ## A071049.P14613981547159588125

`n-(A265322(n)+A001478(n+1))`
-/

namespace A071049.P14613981547159588125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A265322 n + A001478 (n + 1))

end

end A071049.P14613981547159588125

/-! ## A071049.P17465197350932202952

`A151931(n)+a(n-1)%A004277(n)` with `a(0)=1`
-/

namespace A071049.P17465197350932202952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A151931 n + Int.tmod (a (n - 1)) (A004277 n)

end

end A071049.P17465197350932202952

/-! ## A071049.P4785250099730779584

`-A246027(n)%A224374(n+1)+n`
-/

namespace A071049.P4785250099730779584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (-A246027 n) (A224374 (n + 1)) + (n : ℤ)

end

end A071049.P4785250099730779584

/-! ## A071049.P18003825330113833560

`∑{digits}[A267356(n), #]`
-/

namespace A071049.P18003825330113833560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267356 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A071049.P18003825330113833560

/-!
# A071050: Number of 0's in n-th row of triangle in A071035.

The programs for A071050, the canonical program `A071050.P979392285191769002` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071050 has offset 0).

The definition of A071050 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071050.P979392285191769002

`Δ[A267369(abs(1-n))]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A071050

/-- `Δ[A267369(abs(1-n))]` -/
def P979392285191769002.Spec : Prop :=
  ∀ n, P979392285191769002.a n = A071050 n

theorem P979392285191769002.correct : P979392285191769002.Spec := by
  intro n
  simp only [A071050]

end A071050

/-! ## A071050.P14131998366880262023

`Δ[A267446(abs(1-n))]`
-/

namespace A071050.P14131998366880262023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267446 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071050.P14131998366880262023

namespace A071050

/-- `Δ[A267446(abs(1-n))]` -/
def P14131998366880262023.Spec : Prop :=
  ∀ n, P14131998366880262023.a n = A071050 n

end A071050

/-! ## A071050.P8373863825910727645

`Δ[n²]-A071051(n)`
-/

namespace A071050.P8373863825910727645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A071051 n

end

end A071050.P8373863825910727645

namespace A071050

/-- `Δ[n²]-A071051(n)` -/
def P8373863825910727645.Spec : Prop :=
  ∀ n, P8373863825910727645.a n = A071050 n

end A071050

/-! ## A071050.P16410991692744411004

`A267445(n)%(n+1)²`
-/

namespace A071050.P16410991692744411004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267445 n) ((n + 1) ^ 2 : ℤ)

end

end A071050.P16410991692744411004

namespace A071050

/-- `A267445(n)%(n+1)²` -/
def P16410991692744411004.Spec : Prop :=
  ∀ n, P16410991692744411004.a n = A071050 n

end A071050

/-! ## A071050.P8617802749414863844

`A004273(A048967(n))`
-/

namespace A071050.P8617802749414863844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A048967 n).toNat

end

end A071050.P8617802749414863844

namespace A071050

/-- `A004273(A048967(n))` -/
def P8617802749414863844.Spec : Prop :=
  ∀ n, P8617802749414863844.a n = A071050 n

end A071050

/-! ## A071050.P16798336810834192591

`A267445(A028310(n))`
-/

namespace A071050.P16798336810834192591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267445 (A028310 n).toNat

end

end A071050.P16798336810834192591

namespace A071050

/-- `A267445(A028310(n))` -/
def P16798336810834192591.Spec : Prop :=
  ∀ n, P16798336810834192591.a n = A071050 n

end A071050

/-! ## A071050.P2109099167537835620

`A267445(n)-A000007(n)`
-/

namespace A071050.P2109099167537835620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267445 n - A000007 n

end

end A071050.P2109099167537835620

namespace A071050

/-- `A267445(n)-A000007(n)` -/
def P2109099167537835620.Spec : Prop :=
  ∀ n, P2109099167537835620.a n = A071050 n

end A071050

/-! ## A071050.P5962438396328768215

`A043545(n)*A267445(n)`
-/

namespace A071050.P5962438396328768215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 n * A267445 n

end

end A071050.P5962438396328768215

namespace A071050

/-- `A043545(n)*A267445(n)` -/
def P5962438396328768215.Spec : Prop :=
  ∀ n, P5962438396328768215.a n = A071050 n

end A071050

/-! ## A071050.P619048905719493604

`A057427(n)*A267445(n)`
-/

namespace A071050.P619048905719493604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A267445 n

end

end A071050.P619048905719493604

namespace A071050

/-- `A057427(n)*A267445(n)` -/
def P619048905719493604.Spec : Prop :=
  ∀ n, P619048905719493604.a n = A071050 n

end A071050

/-! ## A071050.P4951796382504393363

`A157928(n)*A267445(n)`
-/

namespace A071050.P4951796382504393363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n * A267445 n

end

end A071050.P4951796382504393363

namespace A071050

/-- `A157928(n)*A267445(n)` -/
def P4951796382504393363.Spec : Prop :=
  ∀ n, P4951796382504393363.a n = A071050 n

end A071050

/-! ## A071050.P5374980648368446263

`and(A057428(n), A267445(n))`
-/

namespace A071050.P5374980648368446263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A267445 n)

end

end A071050.P5374980648368446263

namespace A071050

/-- `and(A057428(n), A267445(n))` -/
def P5374980648368446263.Spec : Prop :=
  ∀ n, P5374980648368446263.a n = A071050 n

end A071050

/-! ## A071050.P10129507539567353256

`and(A134824(n), A267445(n))`
-/

namespace A071050.P10129507539567353256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A134824 n) (A267445 n)

end

end A071050.P10129507539567353256

namespace A071050

/-- `and(A134824(n), A267445(n))` -/
def P10129507539567353256.Spec : Prop :=
  ∀ n, P10129507539567353256.a n = A071050 n

end A071050

/-! ## A071050.P6987937889968829668

`A005843(n)+1-A071051(n)`
-/

namespace A071050.P6987937889968829668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A071051 n)

end

end A071050.P6987937889968829668

namespace A071050

/-- `A005843(n)+1-A071051(n)` -/
def P6987937889968829668.Spec : Prop :=
  ∀ n, P6987937889968829668.a n = A071050 n

end A071050

/-! ## A071050.P3411738801956761364

`A267445(n)-A036987(2*n)`
-/

namespace A071050.P3411738801956761364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267445 n - A036987 (2 * n)

end

end A071050.P3411738801956761364

namespace A071050

/-- `A267445(n)-A036987(2*n)` -/
def P3411738801956761364.Spec : Prop :=
  ∀ n, P3411738801956761364.a n = A071050 n

end A071050

/-! ## A071050.P2686015532654683286

`A267445(n)-A071035(n)*A267417(n)`
-/

namespace A071050.P2686015532654683286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267445 n - A071035 n * A267417 n

end

end A071050.P2686015532654683286

namespace A071050

/-- `A267445(n)-A071035(n)*A267417(n)` -/
def P2686015532654683286.Spec : Prop :=
  ∀ n, P2686015532654683286.a n = A071050 n

end A071050

/-! ## A071050.P1854060095983945653

`A267442(2*n+1)*A267445(n)`
-/

namespace A071050.P1854060095983945653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267442 (2 * n + 1) * A267445 n

end

end A071050.P1854060095983945653

namespace A071050

/-- `A267442(2*n+1)*A267445(n)` -/
def P1854060095983945653.Spec : Prop :=
  ∀ n, P1854060095983945653.a n = A071050 n

end A071050

/-! ## A071050.P5126427945344934070

`and(A078485(n), A267445(n))`
-/

namespace A071050.P5126427945344934070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A078485 n) (A267445 n)

end

end A071050.P5126427945344934070

namespace A071050

/-- `and(A078485(n), A267445(n))` -/
def P5126427945344934070.Spec : Prop :=
  ∀ n, P5126427945344934070.a n = A071050 n

end A071050

/-! ## A071050.P681541081779589500

`and(A000225(n), A267445(n))`
-/

namespace A071050.P681541081779589500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000225 n) (A267445 n)

end

end A071050.P681541081779589500

namespace A071050

/-- `and(A000225(n), A267445(n))` -/
def P681541081779589500.Spec : Prop :=
  ∀ n, P681541081779589500.a n = A071050 n

end A071050

/-! ## A071050.P11269856068407990044

`and(A140252(n), A267445(n))`
-/

namespace A071050.P11269856068407990044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A140252 n) (A267445 n)

end

end A071050.P11269856068407990044

namespace A071050

/-- `and(A140252(n), A267445(n))` -/
def P11269856068407990044.Spec : Prop :=
  ∀ n, P11269856068407990044.a n = A071050 n

end A071050

/-! ## A071050.P9388488500712626865

`and(A267445(n), A274638(n))`
-/

namespace A071050.P9388488500712626865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A267445 n) (A274638 n)

end

end A071050.P9388488500712626865

namespace A071050

/-- `and(A267445(n), A274638(n))` -/
def P9388488500712626865.Spec : Prop :=
  ∀ n, P9388488500712626865.a n = A071050 n

end A071050

/-!
# A071051: Number of 1's in n-th row of triangle in A071035.

The programs for A071051, the canonical program `A071051.P15402444930345305541` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071051 has offset 0).

The definition of A071051 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071051.P10000009916595978047

`Δ[n²]-A071050(n)`
-/

namespace A071051.P10000009916595978047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A071050 n

end

end A071051.P10000009916595978047

namespace A071051

/-- `Δ[n²]-A071050(n)` -/
def P10000009916595978047.Spec : Prop :=
  ∀ n, P10000009916595978047.a n = A071051 n

end A071051

/-! ## A071051.P7330767400879245713

`2*n-Δ[A267446(abs(1-n))]+1`
-/

namespace A071051.P7330767400879245713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267446 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (f1 (n + 1) - f1 n) + 1

end

end A071051.P7330767400879245713

namespace A071051

/-- `2*n-Δ[A267446(abs(1-n))]+1` -/
def P7330767400879245713.Spec : Prop :=
  ∀ n, P7330767400879245713.a n = A071051 n

end A071051

/-! ## A071051.P13562551994862506980

`ceil((2*n+1)*A001316(n)/(n+1))`
-/

namespace A071051.P13562551994862506980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 * n + 1 : ℤ) * A001316 n : ℚ) / (n + 1 : ℚ)⌉

end

end A071051.P13562551994862506980

namespace A071051

/-- `ceil((2*n+1)*A001316(n)/(n+1))` -/
def P13562551994862506980.Spec : Prop :=
  ∀ n, P13562551994862506980.a n = A071051 n

end A071051

/-! ## A071051.P17079586699083523941

`A267447(n)+A000007(n)`
-/

namespace A071051.P17079586699083523941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267447 n + A000007 n

end

end A071051.P17079586699083523941

namespace A071051

/-- `A267447(n)+A000007(n)` -/
def P17079586699083523941.Spec : Prop :=
  ∀ n, P17079586699083523941.a n = A071051 n

end A071051

/-! ## A071051.P15402444930345305541

`A117973(n)-A036987(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071051

/-- `A117973(n)-A036987(n)` -/
def P15402444930345305541.Spec : Prop :=
  ∀ n, P15402444930345305541.a n = A071051 n

theorem P15402444930345305541.correct : P15402444930345305541.Spec := by
  intro n
  simp only [A071051]

end A071051

/-! ## A071051.P12323157982267847709

`or(A036987(n), A267447(n))`
-/

namespace A071051.P12323157982267847709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A036987 n) (A267447 n)

end

end A071051.P12323157982267847709

namespace A071051

/-- `or(A036987(n), A267447(n))` -/
def P12323157982267847709.Spec : Prop :=
  ∀ n, P12323157982267847709.a n = A071051 n

end A071051

/-! ## A071051.P8851045803205868307

`A267447(n)^abs(A057428(n))`
-/

namespace A071051.P8851045803205868307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267447 n : ℚ) ^ (|A057428 n| : ℤ)

end

end A071051.P8851045803205868307

namespace A071051

/-- `A267447(n)^abs(A057428(n))` -/
def P8851045803205868307.Spec : Prop :=
  ∀ n, P8851045803205868307.a n = (A071051 n : ℚ)

end A071051

/-! ## A071051.P17404803022838511675

`A005843(n)-A071050(n)+1`
-/

namespace A071051.P17404803022838511675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n - A071050 n + 1

end

end A071051.P17404803022838511675

namespace A071051

/-- `A005843(n)-A071050(n)+1` -/
def P17404803022838511675.Spec : Prop :=
  ∀ n, P17404803022838511675.a n = A071051 n

end A071051

/-! ## A071051.P14446622134731283267

`A267447(n)+A036987(2*n)`
-/

namespace A071051.P14446622134731283267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267447 n + A036987 (2 * n)

end

end A071051.P14446622134731283267

namespace A071051

/-- `A267447(n)+A036987(2*n)` -/
def P14446622134731283267.Spec : Prop :=
  ∀ n, P14446622134731283267.a n = A071051 n

end A071051

/-! ## A071051.P4235663959818161289

`2*A001316(n)-A036987(n)`
-/

namespace A071051.P4235663959818161289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001316 n - A036987 n

end

end A071051.P4235663959818161289

namespace A071051

/-- `2*A001316(n)-A036987(n)` -/
def P4235663959818161289.Spec : Prop :=
  ∀ n, P4235663959818161289.a n = A071051 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P4235663959818161289.correct : P4235663959818161289.Spec := by
  sequence_tactic Tactics.offset_window_closers [A071051] [A071051.P4235663959818161289.a, A071051.P15402444930345305541.a] []

end A071051

/-! ## A071051.P3480713278898643679

`A028310(n)+A267447(n)-n`
-/

namespace A071051.P3480713278898643679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n + (A267447 n - (n : ℤ))

end

end A071051.P3480713278898643679

namespace A071051

/-- `A028310(n)+A267447(n)-n` -/
def P3480713278898643679.Spec : Prop :=
  ∀ n, P3480713278898643679.a n = A071051 n

end A071051

/-! ## A071051.P10950112805424200095

`2*A001316(n)+A043545(n)-1`
-/

namespace A071051.P10950112805424200095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001316 n + (A043545 n - 1)

end

end A071051.P10950112805424200095

namespace A071051

/-- `2*A001316(n)+A043545(n)-1` -/
def P10950112805424200095.Spec : Prop :=
  ∀ n, P10950112805424200095.a n = A071051 n

/-- Found by the tactic `unfold_references`. -/
theorem P10950112805424200095.correct : P10950112805424200095.Spec := by
  intro n
  simp only [A071051, Nat.add_sub_cancel, A071051.P10950112805424200095.a, A071051.P15402444930345305541.a, A001316, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, A036987, A036987.P1789601236562705309.a, A043545, A043545.P6199121594405564387.a, A117973, A117973.P11230116199213534894.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A071051

/-! ## A071051.P17179823308732487873

`2*A001316(n)-A209229(n+1)`
-/

namespace A071051.P17179823308732487873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001316 n - A209229 (n + 1)

end

end A071051.P17179823308732487873

namespace A071051

/-- `2*A001316(n)-A209229(n+1)` -/
def P17179823308732487873.Spec : Prop :=
  ∀ n, P17179823308732487873.a n = A071051 n

end A071051

/-! ## A071051.P12290503930031720657

`2*A001316(n)-A255738(n+2)`
-/

namespace A071051.P12290503930031720657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001316 n - A255738 (n + 2)

end

end A071051.P12290503930031720657

namespace A071051

/-- `2*A001316(n)-A255738(n+2)` -/
def P12290503930031720657.Spec : Prop :=
  ∀ n, P12290503930031720657.a n = A071051 n

end A071051

/-! ## A071051.P18108862950152267526

`A000069(A001316(n)+1)-A036987(n)`
-/

namespace A071051.P18108862950152267526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (A001316 n + 1).toNat - A036987 n

end

end A071051.P18108862950152267526

namespace A071051

/-- `A000069(A001316(n)+1)-A036987(n)` -/
def P18108862950152267526.Spec : Prop :=
  ∀ n, P18108862950152267526.a n = A071051 n

end A071051

/-! ## A071051.P15888496493011542989

`A004273(n+1)-A004273(A048967(n))`
-/

namespace A071051.P15888496493011542989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (n + 1) - A004273 (A048967 n).toNat

end

end A071051.P15888496493011542989

namespace A071051

/-- `A004273(n+1)-A004273(A048967(n))` -/
def P15888496493011542989.Spec : Prop :=
  ∀ n, P15888496493011542989.a n = A071051 n

end A071051

/-! ## A071051.P1461831794491481772

`A048896(A048896(n))+2*A038573(n)`
-/

namespace A071051.P1461831794491481772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 (A048896 n).toNat + 2 * A038573 n

end

end A071051.P1461831794491481772

namespace A071051

/-- `A048896(A048896(n))+2*A038573(n)` -/
def P1461831794491481772.Spec : Prop :=
  ∀ n, P1461831794491481772.a n = A071051 n

end A071051

/-! ## A071051.P14583920020915823430

`A267447(n)^A001222(A129759(n+1))`
-/

namespace A071051.P14583920020915823430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267447 n : ℚ) ^ (A001222 (A129759 (n + 1)).toNat : ℤ)

end

end A071051.P14583920020915823430

namespace A071051

/-- `A267447(n)^A001222(A129759(n+1))` -/
def P14583920020915823430.Spec : Prop :=
  ∀ n, P14583920020915823430.a n = (A071051 n : ℚ)

end A071051

/-! ## A071051.P12129765555803315665

`A267447(n)+A071035(n)*A267417(n)`
-/

namespace A071051.P12129765555803315665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267447 n + A071035 n * A267417 n

end

end A071051.P12129765555803315665

namespace A071051

/-- `A267447(n)+A071035(n)*A267417(n)` -/
def P12129765555803315665.Spec : Prop :=
  ∀ n, P12129765555803315665.a n = A071051 n

end A071051

/-! ## A071051.P16284276925771272905

`A001316(∑{d}[A001316(n), #])-A036987(n)`
-/

namespace A071051.P16284276925771272905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (∑ d ∈ Nat.divisors (f1 n).natAbs, d) - A036987 n

end

end A071051.P16284276925771272905

namespace A071051

/-- `A001316(∑{d}[A001316(n), #])-A036987(n)` -/
def P16284276925771272905.Spec : Prop :=
  ∀ n, P16284276925771272905.a n = A071051 n

end A071051

/-!
# A071052: Number of 0's in n-th row of triangle in A071036 (cellular automaton "Rule 150").

The programs for A071052, the canonical program `A071052.P6277287938658001086` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071052 has offset 0).

The definition of A071052 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071052.P7026194905636175736

`Δ[A265223(abs(1-n))]`
-/

namespace A071052.P7026194905636175736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265223 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071052.P7026194905636175736

namespace A071052

/-- `Δ[A265223(abs(1-n))]` -/
def P7026194905636175736.Spec : Prop :=
  ∀ n, P7026194905636175736.a n = A071052 n

end A071052

/-! ## A071052.P10939927109485387492

`Δ[n²]-A071053(n)`
-/

namespace A071052.P10939927109485387492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A071053 n

end

end A071052.P10939927109485387492

namespace A071052

/-- `Δ[n²]-A071053(n)` -/
def P10939927109485387492.Spec : Prop :=
  ∀ n, P10939927109485387492.a n = A071052 n

/-- Found by the tactic `unfold_references`. -/
theorem P10939927109485387492.correct : P10939927109485387492.Spec := by
  intro n
  simp only [A071052, Nat.add_sub_cancel, A071052.P10939927109485387492.f1, A071052.P10939927109485387492.a, A071052.P6277287938658001086.a, A071053, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A071052

/-! ## A071052.P6095067843915038000

`Δ[n²]-sqrt(A246035(n))`
-/

namespace A071052.P6095067843915038000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ) - Real.sqrt (A246035 n : ℝ)

end

end A071052.P6095067843915038000

namespace A071052

/-- `Δ[n²]-sqrt(A246035(n))` -/
def P6095067843915038000.Spec : Prop :=
  ∀ n, P6095067843915038000.a n = (A071052 n : ℝ)

end A071052

/-! ## A071052.P16220333487114845015

`A005843(n)+1-A071053(n)`
-/

namespace A071052.P16220333487114845015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A071053 n)

end

end A071052.P16220333487114845015

namespace A071052

/-- `A005843(n)+1-A071053(n)` -/
def P16220333487114845015.Spec : Prop :=
  ∀ n, P16220333487114845015.a n = A071052 n

/-- Found by the tactic `unfold_references`. -/
theorem P16220333487114845015.correct : P16220333487114845015.Spec := by
  intro n
  simp only [A071052, Nat.add_sub_cancel, A071052.P16220333487114845015.a, A071052.P6277287938658001086.a, A005843, A005843.P3167286115683555970.a, A071053, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A071052

/-! ## A071052.P2130447299277756882

`A004277(n+1)-(A071053(n)+1)`
-/

namespace A071052.P2130447299277756882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (n + 1) - (A071053 n + 1)

end

end A071052.P2130447299277756882

namespace A071052

/-- `A004277(n+1)-(A071053(n)+1)` -/
def P2130447299277756882.Spec : Prop :=
  ∀ n, P2130447299277756882.a n = A071052 n

end A071052

/-! ## A071052.P13041860676753017005

`A005408(n+1)-(A071053(n)+2)`
-/

namespace A071052.P13041860676753017005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (n + 1) - (A071053 n + 2)

end

end A071052.P13041860676753017005

namespace A071052

/-- `A005408(n+1)-(A071053(n)+2)` -/
def P13041860676753017005.Spec : Prop :=
  ∀ n, P13041860676753017005.a n = A071052 n

/-- Found by the tactic `unfold_references`. -/
theorem P13041860676753017005.correct : P13041860676753017005.Spec := by
  intro n
  simp only [A071052, Nat.add_sub_cancel, A071052.P13041860676753017005.a, A071052.P6277287938658001086.a, A005408, A005408.P17437947328870227736.a, A071053, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A071052

/-! ## A071052.P17480409764577270220

`A000290(n+1)-(A071053(n)+A000290(n))`
-/

namespace A071052.P17480409764577270220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) - (A071053 n + A000290 n)

end

end A071052.P17480409764577270220

namespace A071052

/-- `A000290(n+1)-(A071053(n)+A000290(n))` -/
def P17480409764577270220.Spec : Prop :=
  ∀ n, P17480409764577270220.a n = A071052 n

/-- Found by the tactic `unfold_references`. -/
theorem P17480409764577270220.correct : P17480409764577270220.Spec := by
  intro n
  simp only [A071052, Nat.add_sub_cancel, A071052.P17480409764577270220.a, A071052.P6277287938658001086.a, A000290, A000290.P12206242496348924484.a, A071053, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A071052

/-! ## A071052.P9195397106907961481

`A008619(2*n)-A071053(2*n)+n`
-/

namespace A071052.P9195397106907961481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * n) - A071053 (2 * n) + (n : ℤ)

end

end A071052.P9195397106907961481

namespace A071052

/-- `A008619(2*n)-A071053(2*n)+n` -/
def P9195397106907961481.Spec : Prop :=
  ∀ n, P9195397106907961481.a n = A071052 n

end A071052

/-! ## A071052.P5785518952549923836

`A267150(2*n)-2*n`
-/

namespace A071052.P5785518952549923836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267150 (2 * n) - (2 * n : ℤ)

end

end A071052.P5785518952549923836

namespace A071052

/-- `A267150(2*n)-2*n` -/
def P5785518952549923836.Spec : Prop :=
  ∀ n, P5785518952549923836.a n = A071052 n

end A071052

/-! ## A071052.P17253544914738950812

`Δ[n²]-A267148(2*n)`
-/

namespace A071052.P17253544914738950812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A267148 (2 * n)

end

end A071052.P17253544914738950812

namespace A071052

/-- `Δ[n²]-A267148(2*n)` -/
def P17253544914738950812.Spec : Prop :=
  ∀ n, P17253544914738950812.a n = A071052 n

end A071052

/-! ## A071052.P6277287938658001086

`2*n+1-A118911(2*n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071052

/-- `2*n+1-A118911(2*n)` -/
def P6277287938658001086.Spec : Prop :=
  ∀ n, P6277287938658001086.a n = A071052 n

theorem P6277287938658001086.correct : P6277287938658001086.Spec := by
  intro n
  simp only [A071052]

end A071052

/-! ## A071052.P14332652436236130163

`A029578(2*n+1)+1-A071053(n)`
-/

namespace A071052.P14332652436236130163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (2 * n + 1) + (1 - A071053 n)

end

end A071052.P14332652436236130163

namespace A071052

/-- `A029578(2*n+1)+1-A071053(n)` -/
def P14332652436236130163.Spec : Prop :=
  ∀ n, P14332652436236130163.a n = A071052 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14332652436236130163.correct : P14332652436236130163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071052] [A071052.P14332652436236130163.a, A071052.P6277287938658001086.a] [A029578, A029578.P13296947064408646033.a, A071053, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A128973, A128973.P16940010440497344122.a]

end A071052

/-! ## A071052.P4342494209429447772

`A005843(n+1)-(A267148(2*n)+1)`
-/

namespace A071052.P4342494209429447772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) - (A267148 (2 * n) + 1)

end

end A071052.P4342494209429447772

namespace A071052

/-- `A005843(n+1)-(A267148(2*n)+1)` -/
def P4342494209429447772.Spec : Prop :=
  ∀ n, P4342494209429447772.a n = A071052 n

end A071052

/-! ## A071052.P3890750370257532600

`A052928(2*n)+1-A267148(2*n)`
-/

namespace A071052.P3890750370257532600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (2 * n) + (1 - A267148 (2 * n))

end

end A071052.P3890750370257532600

namespace A071052

/-- `A052928(2*n)+1-A267148(2*n)` -/
def P3890750370257532600.Spec : Prop :=
  ∀ n, P3890750370257532600.a n = A071052 n

end A071052

/-! ## A071052.P17874819834806056940

`A109043(2*n)+1-A267148(2*n)`
-/

namespace A071052.P17874819834806056940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109043 (2 * n) + (1 - A267148 (2 * n))

end

end A071052.P17874819834806056940

namespace A071052

/-- `A109043(2*n)+1-A267148(2*n)` -/
def P17874819834806056940.Spec : Prop :=
  ∀ n, P17874819834806056940.a n = A071052 n

end A071052

/-! ## A071052.P13020443471341318034

`A026741(2*n+1)-A026741(A071053(n))`
-/

namespace A071052.P13020443471341318034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (2 * n + 1) - A026741 (A071053 n).toNat

end

end A071052.P13020443471341318034

namespace A071052

/-- `A026741(2*n+1)-A026741(A071053(n))` -/
def P13020443471341318034.Spec : Prop :=
  ∀ n, P13020443471341318034.a n = A071052 n

end A071052

/-! ## A071052.P13513326849390918333

`A029578(2*n+1)-A029578(A071053(n))`
-/

namespace A071052.P13513326849390918333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (2 * n + 1) - A029578 (A071053 n).toNat

end

end A071052.P13513326849390918333

namespace A071052

/-- `A029578(2*n+1)-A029578(A071053(n))` -/
def P13513326849390918333.Spec : Prop :=
  ∀ n, P13513326849390918333.a n = A071052 n

end A071052

/-! ## A071052.P17323873933264462436

`A052928(2*n)-A052928(A071053(2*n))`
-/

namespace A071052.P17323873933264462436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (2 * n) - A052928 (A071053 (2 * n)).toNat

end

end A071052.P17323873933264462436

namespace A071052

/-- `A052928(2*n)-A052928(A071053(2*n))` -/
def P17323873933264462436.Spec : Prop :=
  ∀ n, P17323873933264462436.a n = A071052 n

end A071052

/-! ## A071052.P1112451992914600963

`A052928(2*n)-A052928(A267148(2*n))`
-/

namespace A071052.P1112451992914600963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (2 * n) - A052928 (A267148 (2 * n)).toNat

end

end A071052.P1112451992914600963

namespace A071052

/-- `A052928(2*n)-A052928(A267148(2*n))` -/
def P1112451992914600963.Spec : Prop :=
  ∀ n, P1112451992914600963.a n = A071052 n

end A071052

/-! ## A071052.P14205039086391605895

`2*n-A237120(2*n)`
-/

namespace A071052.P14205039086391605895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A237120 (2 * n)

end

end A071052.P14205039086391605895

namespace A071052

/-- `2*n-A237120(2*n)` -/
def P14205039086391605895.Spec : Prop :=
  ∀ n, P14205039086391605895.a n = A071052 n

/-- Found by the tactic `unfold_references`. -/
theorem P14205039086391605895.correct : P14205039086391605895.Spec := by
  intro n
  simp only [A071052, Nat.add_sub_cancel, A071052.P14205039086391605895.a, A071052.P6277287938658001086.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A237120, A237120.P7569863392014985922.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A071052

/-!
# A071053: Number of ON cells at n-th generation of 1-D CA defined by Rule 150, starting with a single ON cell at generation 0.

The programs for A071053, the canonical program `A071053.P7466836205759084270` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071053 has offset 0).

The definition of A071053 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071053.P6795940152194861717

`sqrt(A246035(n))`
-/

namespace A071053.P6795940152194861717
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A246035 n : ℝ)

end

end A071053.P6795940152194861717

namespace A071053

/-- `sqrt(A246035(n))` -/
def P6795940152194861717.Spec : Prop :=
  ∀ n, P6795940152194861717.a n = (A071053 n : ℝ)

end A071053

/-! ## A071053.P937828770160058547

`A253102(n)^(1/3)`
-/

namespace A071053.P937828770160058547
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A253102 n : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A071053.P937828770160058547

namespace A071053

/-- `A253102(n)^(1/3)` -/
def P937828770160058547.Spec : Prop :=
  ∀ n, P937828770160058547.a n = (A071053 n : ℝ)

end A071053

/-! ## A071053.P7466836205759084270

`Δ[n²]-A071052(n)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A071053

/-- `Δ[n²]-A071052(n)` -/
def P7466836205759084270.Spec : Prop :=
  ∀ n, P7466836205759084270.a n = A071053 n

theorem P7466836205759084270.correct : P7466836205759084270.Spec := by
  intro n
  simp only [A071053]

end A071053

/-! ## A071053.P18103270429833234941

`A246037(n)/A001316(n)`
-/

namespace A071053.P18103270429833234941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246037 n : ℚ) / (A001316 n : ℚ)

end

end A071053.P18103270429833234941

namespace A071053

/-- `A246037(n)/A001316(n)` -/
def P18103270429833234941.Spec : Prop :=
  ∀ n, P18103270429833234941.a n = (A071053 n : ℚ)

end A071053

/-! ## A071053.P759001300261437472

`A253102(n)/A246035(n)`
-/

namespace A071053.P759001300261437472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253102 n : ℚ) / (A246035 n : ℚ)

end

end A071053.P759001300261437472

namespace A071053

/-- `A253102(n)/A246035(n)` -/
def P759001300261437472.Spec : Prop :=
  ∀ n, P759001300261437472.a n = (A071053 n : ℚ)

end A071053

/-! ## A071053.P2254238650545167931

`gcd(A246035(n), A246037(n))`
-/

namespace A071053.P2254238650545167931
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A246035 n) (A246037 n)

end

end A071053.P2254238650545167931

namespace A071053

/-- `gcd(A246035(n), A246037(n))` -/
def P2254238650545167931.Spec : Prop :=
  ∀ n, (P2254238650545167931.a n : ℤ) = A071053 n

end A071053

/-! ## A071053.P4249681070510587194

`A267148(lcm(2, n))`
-/

namespace A071053.P4249681070510587194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267148 (Nat.lcm 2 n)

end

end A071053.P4249681070510587194

namespace A071053

/-- `A267148(lcm(2, n))` -/
def P4249681070510587194.Spec : Prop :=
  ∀ n, P4249681070510587194.a n = A071053 n

end A071053

/-! ## A071053.P16544015851068500590

`A118911(A059029(n))`
-/

namespace A071053.P16544015851068500590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118911 (A059029 n).toNat

end

end A071053.P16544015851068500590

namespace A071053

/-- `A118911(A059029(n))` -/
def P16544015851068500590.Spec : Prop :=
  ∀ n, P16544015851068500590.a n = A071053 n

end A071053

/-! ## A071053.P8899401960294168248

`A118911(2*n)`
-/

namespace A071053.P8899401960294168248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118911 (2 * n)

end

end A071053.P8899401960294168248

namespace A071053

/-- `A118911(2*n)` -/
def P8899401960294168248.Spec : Prop :=
  ∀ n, P8899401960294168248.a n = A071053 n

/-- Found by the tactic `unfold_references`. -/
theorem P8899401960294168248.correct : P8899401960294168248.Spec := by
  intro n
  simp only [A071053, Nat.add_sub_cancel, A071053.P8899401960294168248.a, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A071052, A071052.P6277287938658001086.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A071053

/-! ## A071053.P2391811087171401092

`A267148(2*n)`
-/

namespace A071053.P2391811087171401092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267148 (2 * n)

end

end A071053.P2391811087171401092

namespace A071053

/-- `A267148(2*n)` -/
def P2391811087171401092.Spec : Prop :=
  ∀ n, P2391811087171401092.a n = A071053 n

end A071053

/-! ## A071053.P7027835056127413314

`4*n+1-A267150(2*n)`
-/

namespace A071053.P7027835056127413314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) + (1 - A267150 (2 * n))

end

end A071053.P7027835056127413314

namespace A071053

/-- `4*n+1-A267150(2*n)` -/
def P7027835056127413314.Spec : Prop :=
  ∀ n, P7027835056127413314.a n = A071053 n

end A071053

/-! ## A071053.P3972463211654041239

`A246037(n)/A071044(2*n)`
-/

namespace A071053.P3972463211654041239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246037 n : ℚ) / (A071044 (2 * n) : ℚ)

end

end A071053.P3972463211654041239

namespace A071053

/-- `A246037(n)/A071044(2*n)` -/
def P3972463211654041239.Spec : Prop :=
  ∀ n, P3972463211654041239.a n = (A071053 n : ℚ)

end A071053

/-! ## A071053.P6737208596376809395

`filter[A267148(n), A000035(#)]`
-/

namespace A071053.P6737208596376809395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267148 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A071053.P6737208596376809395

namespace A071053

/-- `filter[A267148(n), A000035(#)]` -/
def P6737208596376809395.Spec : Prop :=
  ∀ n, P6737208596376809395.a n = A071053 n

end A071053

/-! ## A071053.P11631445635138149815

`A024000(A267150(2*n))+4*n`
-/

namespace A071053.P11631445635138149815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A267150 (2 * n)).toNat + (4 * n : ℤ)

end

end A071053.P11631445635138149815

namespace A071053

/-- `A024000(A267150(2*n))+4*n` -/
def P11631445635138149815.Spec : Prop :=
  ∀ n, P11631445635138149815.a n = A071053 n

end A071053

/-! ## A071053.P15956071207291075779

`A237120(2*n)+1`
-/

namespace A071053.P15956071207291075779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237120 (2 * n) + 1

end

end A071053.P15956071207291075779

namespace A071053

/-- `A237120(2*n)+1` -/
def P15956071207291075779.Spec : Prop :=
  ∀ n, P15956071207291075779.a n = A071053 n

/-- Found by the tactic `unfold_references`. -/
theorem P15956071207291075779.correct : P15956071207291075779.Spec := by
  intro n
  simp only [A071053, Nat.add_sub_cancel, A071053.P15956071207291075779.a, A071053.P7466836205759084270.f1, A071053.P7466836205759084270.a, A071052, A071052.P6277287938658001086.a, A237120, A237120.P7569863392014985922.a, A118911, A118911.P2995111785153218365.f1, A118911.P2995111785153218365.a, A128973, A128973.P16940010440497344122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A071053

/-! ## A071053.P4019187634986227434

`A004442(A237120(2*n))`
-/

namespace A071053.P4019187634986227434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A237120 (2 * n)).toNat

end

end A071053.P4019187634986227434

namespace A071053

/-- `A004442(A237120(2*n))` -/
def P4019187634986227434.Spec : Prop :=
  ∀ n, P4019187634986227434.a n = A071053 n

end A071053

/-! ## A071053.P11000599684218850242

`A000265(A246037(n))`
-/

namespace A071053.P11000599684218850242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A246037 n).toNat

end

end A071053.P11000599684218850242

namespace A071053

/-- `A000265(A246037(n))` -/
def P11000599684218850242.Spec : Prop :=
  ∀ n, P11000599684218850242.a n = A071053 n

end A071053

/-! ## A071053.P13391809449317189424

`A246037(n)/A000005(A019565(n))`
-/

namespace A071053.P13391809449317189424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246037 n : ℚ) / (A000005 (A019565 n).toNat : ℚ)

end

end A071053.P13391809449317189424

namespace A071053

/-- `A246037(n)/A000005(A019565(n))` -/
def P13391809449317189424.Spec : Prop :=
  ∀ n, P13391809449317189424.a n = (A071053 n : ℚ)

end A071053

/-!
# A071054: a(2n)=3n+1, a(2n+1)=2n+2.

The programs for A071054, the canonical program `A071054.P515666351455219736` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071054 has offset 0).

The definition of A071054 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071054.P515666351455219736

`ogf((1+3x+2x^2-x^3)/(1-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071054

/-- `ogf((1+3x+2x^2-x^3)/(1-2x^2+x^4))` -/
def P515666351455219736.Spec : Prop :=
  ∀ n, P515666351455219736.a n = A071054 n

theorem P515666351455219736.correct : P515666351455219736.Spec := by
  intro n
  simp only [A071054]

end A071054

/-! ## A071054.P14282252005453825790

`5/4*n+3/2+(n/4-1/2)*(-1)^n`
-/

namespace A071054.P14282252005453825790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 4 * (n : ℚ) + (3 : ℚ) / 2 + ((n : ℚ) / 4 - (1 : ℚ) / 2) * ((-1) ^ n : ℚ)

end

end A071054.P14282252005453825790

namespace A071054

/-- `5/4*n+3/2+(n/4-1/2)*(-1)^n` -/
def P14282252005453825790.Spec : Prop :=
  ∀ n, P14282252005453825790.a n = (A071054 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14282252005453825790.correct : P14282252005453825790.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A071054, Nat.add_sub_cancel, A071054.P14282252005453825790.a, A071054.P515666351455219736.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A071054

/-! ## A071054.P14979020919943527941

`1+gcd(floor(n/2), n)+n`
-/

namespace A071054.P14979020919943527941
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Int.gcd ⌊(n : ℚ) / 2⌋ (n : ℤ) + n

end

end A071054.P14979020919943527941

namespace A071054

/-- `1+gcd(floor(n/2), n)+n` -/
def P14979020919943527941.Spec : Prop :=
  ∀ n, (P14979020919943527941.a n : ℤ) = A071054 n

end A071054

/-! ## A071054.P3576658949247256199

`3-n%2+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A071054.P3576658949247256199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 - ((n % 2 : ℕ) : ℤ) + a (n - 2)

end

end A071054.P3576658949247256199

namespace A071054

/-- `3-n%2+a(n-2)` -/
def P3576658949247256199.Spec : Prop :=
  ∀ n, P3576658949247256199.a n = A071054 n

/-- Found by the tactic `generating_function`. -/
theorem P3576658949247256199.correct : P3576658949247256199.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A071054, Nat.add_sub_cancel, A071054.P3576658949247256199.a, A071054.P515666351455219736.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A071054

/-! ## A071054.P144423946579481648

`3-and(1, n)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A071054.P144423946579481648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 - (Nat.land 1 n : ℤ) + a (n - 2)

end

end A071054.P144423946579481648

namespace A071054

/-- `3-and(1, n)+a(n-2)` -/
def P144423946579481648.Spec : Prop :=
  ∀ n, P144423946579481648.a n = A071054 n

end A071054

/-! ## A071054.P12773990715048467123

`(3-and(1, n))*ceil(n/2)+1`
-/

namespace A071054.P12773990715048467123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (Nat.land 1 n : ℤ)) * ⌈(n : ℚ) / 2⌉ + 1

end

end A071054.P12773990715048467123

namespace A071054

/-- `(3-and(1, n))*ceil(n/2)+1` -/
def P12773990715048467123.Spec : Prop :=
  ∀ n, P12773990715048467123.a n = A071054 n

end A071054

/-! ## A071054.P1172249163857191240

`gcd(xor(1, 1+n), ∑[n])+n+1`
-/

namespace A071054.P1172249163857191240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.xor 1 (1 + n)) (∑ j ∈ Finset.range (n + 1), f1 j) + (n + 1)

end

end A071054.P1172249163857191240

namespace A071054

/-- `gcd(xor(1, 1+n), ∑[n])+n+1` -/
def P1172249163857191240.Spec : Prop :=
  ∀ n, (P1172249163857191240.a n : ℤ) = A071054 n

end A071054

/-! ## A071054.P1747139136290565331

`∑[Δ[round(n/a(n-1))]+1]` with `a(0)=1`
-/

namespace A071054.P1747139136290565331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.roundAway ((n : ℚ) / (f2 (n - 1) : ℚ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071054.P1747139136290565331

namespace A071054

/-- `∑[Δ[round(n/a(n-1))]+1]` -/
def P1747139136290565331.Spec : Prop :=
  ∀ n, P1747139136290565331.a n = A071054 n

end A071054

/-! ## A071054.P5799687493956633985

`(n-2)/or(n, -2)+n+n`
-/

namespace A071054.P5799687493956633985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ) + (n : ℚ) + (n : ℚ)

end

end A071054.P5799687493956633985

namespace A071054

/-- `(n-2)/or(n, -2)+n+n` -/
def P5799687493956633985.Spec : Prop :=
  ∀ n, P5799687493956633985.a n = (A071054 n : ℚ)

end A071054

/-! ## A071054.P77147916050416110

`∑[a(n-2)+(-1)^n]` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A071054.P77147916050416110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n f1 =>
  f1 (n - 2) + (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071054.P77147916050416110

namespace A071054

/-- `∑[a(n-2)+(-1)^n]` -/
def P77147916050416110.Spec : Prop :=
  ∀ n, P77147916050416110.a n = A071054 n

/-- Found by the tactic `keepers_merged`. -/
theorem P77147916050416110.correct : P77147916050416110.Spec := by
  sequence_tactic Tactics.keepers_merged [A071054] [A071054.P77147916050416110.f1, A071054.P77147916050416110.a, A071054.P515666351455219736.a] []

end A071054

/-! ## A071054.P10195141146368567904

`(2-n)/gcd(2, n+2)+2*n`
-/

namespace A071054.P10195141146368567904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 - (n : ℤ) : ℚ) / (Nat.gcd 2 (n + 2) : ℚ) + (2 * n : ℚ)

end

end A071054.P10195141146368567904

namespace A071054

/-- `(2-n)/gcd(2, n+2)+2*n` -/
def P10195141146368567904.Spec : Prop :=
  ∀ n, P10195141146368567904.a n = (A071054 n : ℚ)

end A071054

/-! ## A071054.P6702373254970499250

`2*a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=5`
-/

namespace A071054.P6702373254970499250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4, 5] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A071054.P6702373254970499250

namespace A071054

/-- `2*a(n-2)-a(n-4)` -/
def P6702373254970499250.Spec : Prop :=
  ∀ n, P6702373254970499250.a n = A071054 n

/-- Found by the tactic `generating_function`. -/
theorem P6702373254970499250.correct : P6702373254970499250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A071054, Nat.add_sub_cancel, A071054.P6702373254970499250.a, A071054.P515666351455219736.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A071054

/-! ## A071054.P6264834188290644780

`floor((∑[n]+(n+1)²)/a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A071054.P6264834188290644780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + (n + 1) ^ 2 : ℕ) : ℚ) / (a (n - 1) : ℚ)⌋

end

end A071054.P6264834188290644780

namespace A071054

/-- `floor((∑[n]+(n+1)²)/a(n-1))` -/
def P6264834188290644780.Spec : Prop :=
  ∀ n, P6264834188290644780.a n = A071054 n

end A071054

/-! ## A071054.P13226803925181403880

`floor(n/(a(n-1)+1-n)+1+n)` with `a(0)=1`
-/

namespace A071054.P13226803925181403880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(n : ℚ) / (a (n - 1) + (1 - (n : ℤ)) : ℚ) + 1 + (n : ℚ)⌋

end

end A071054.P13226803925181403880

namespace A071054

/-- `floor(n/(a(n-1)+1-n)+1+n)` -/
def P13226803925181403880.Spec : Prop :=
  ∀ n, P13226803925181403880.a n = A071054 n

end A071054

/-! ## A071054.P1426217709199634564

`floor(n-(n/(n-1-a(n-1))-1))` with `a(0)=1`
-/

namespace A071054.P1426217709199634564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(n : ℚ) - ((n : ℚ) / ((n : ℤ) - 1 - a (n - 1) : ℚ) - 1)⌋

end

end A071054.P1426217709199634564

namespace A071054

/-- `floor(n-(n/(n-1-a(n-1))-1))` -/
def P1426217709199634564.Spec : Prop :=
  ∀ n, P1426217709199634564.a n = A071054 n

end A071054

/-! ## A071054.P12125481075023291230

`a(n-3)+a(n-2)+5-a(n-1)` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A071054.P12125481075023291230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4] fun n a =>
  a (n - 3) + a (n - 2) + 5 - a (n - 1)

end

end A071054.P12125481075023291230

namespace A071054

/-- `a(n-3)+a(n-2)+5-a(n-1)` -/
def P12125481075023291230.Spec : Prop :=
  ∀ n, P12125481075023291230.a n = A071054 n

/-- Found by the tactic `generating_function`. -/
theorem P12125481075023291230.correct : P12125481075023291230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A071054, Nat.add_sub_cancel, A071054.P12125481075023291230.a, A071054.P515666351455219736.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A071054

/-! ## A071054.P13172176279138736568

`A047211(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A071054.P13172176279138736568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A047211 (n + 1) - a (n - 1)

end

end A071054.P13172176279138736568

namespace A071054

/-- `A047211(n+1)-a(n-1)` -/
def P13172176279138736568.Spec : Prop :=
  ∀ n, P13172176279138736568.a n = A071054 n

end A071054

/-! ## A071054.P5495195982803593768

`A081352(n)%A154708(n+1)`
-/

namespace A071054.P5495195982803593768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A081352 n) (A154708 (n + 1))

end

end A071054.P5495195982803593768

namespace A071054

/-- `A081352(n)%A154708(n+1)` -/
def P5495195982803593768.Spec : Prop :=
  ∀ n, P5495195982803593768.a n = A071054 n

end A071054

/-! ## A071054.P1664103378831614592

`A135370(n+1)%A168199(n+1)`
-/

namespace A071054.P1664103378831614592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135370 (n + 1)) (A168199 (n + 1))

end

end A071054.P1664103378831614592

namespace A071054

/-- `A135370(n+1)%A168199(n+1)` -/
def P1664103378831614592.Spec : Prop :=
  ∀ n, P1664103378831614592.a n = A071054 n

end A071054

/-! ## A071054.P7631230015714145709

`A269584(n+1)%A195019(n+1)`
-/

namespace A071054.P7631230015714145709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A269584 (n + 1)) (A195019 (n + 1))

end

end A071054.P7631230015714145709

namespace A071054

/-- `A269584(n+1)%A195019(n+1)` -/
def P7631230015714145709.Spec : Prop :=
  ∀ n, P7631230015714145709.a n = A071054 n

end A071054

/-!
# A071055: Number of 0's in n-th row of triangle in A071038.

The programs for A071055, the canonical program `A071055.P7877732468100545475` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071055 has offset 0).

The definition of A071055 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071055.P9287818334305264855

`2*(2^(n-∑[val(n+1, 2)])-1)`
-/

namespace A071055.P9287818334305264855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((2 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ) - 1)

end

end A071055.P9287818334305264855

namespace A071055

/-- `2*(2^(n-∑[val(n+1, 2)])-1)` -/
def P9287818334305264855.Spec : Prop :=
  ∀ n, P9287818334305264855.a n = (A071055 n : ℚ)

end A071055

/-! ## A071055.P7877732468100545475

`(-1)^n+gcd(2, n)*a(floor((n+1)/2)-1)+1` with `a(0)=0`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071055

/-- `(-1)^n+gcd(2, n)*a(floor((n+1)/2)-1)+1` -/
def P7877732468100545475.Spec : Prop :=
  ∀ n, P7877732468100545475.a n = A071055 n

theorem P7877732468100545475.correct : P7877732468100545475.Spec := by
  intro n
  simp only [A071055]

end A071055

/-! ## A071055.P5267257989747720658

`∑[A151930(n)]-1`
-/

namespace A071055.P5267257989747720658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151930 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A071055.P5267257989747720658

namespace A071055

/-- `∑[A151930(n)]-1` -/
def P5267257989747720658.Spec : Prop :=
  ∀ n, P5267257989747720658.a n = A071055 n

end A071055

/-! ## A071055.P6196994955469009133

`A001316(1+n)-2`
-/

namespace A071055.P6196994955469009133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (1 + n) - 2

end

end A071055.P6196994955469009133

namespace A071055

/-- `A001316(1+n)-2` -/
def P6196994955469009133.Spec : Prop :=
  ∀ n, P6196994955469009133.a n = A071055 n

end A071055

/-! ## A071055.P7164340280311916605

`2*(A048896(n)-1)`
-/

namespace A071055.P7164340280311916605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A048896 n - 1)

end

end A071055.P7164340280311916605

namespace A071055

/-- `2*(A048896(n)-1)` -/
def P7164340280311916605.Spec : Prop :=
  ∀ n, P7164340280311916605.a n = A071055 n

end A071055

/-! ## A071055.P2070293096065663539

`n-A048967(n+1)`
-/

namespace A071055.P2070293096065663539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A048967 (n + 1)

end

end A071055.P2070293096065663539

namespace A071055

/-- `n-A048967(n+1)` -/
def P2070293096065663539.Spec : Prop :=
  ∀ n, P2070293096065663539.a n = A071055 n

end A071055

/-! ## A071055.P2821287656599397467

`Δ[A267610(abs(1-n))]`
-/

namespace A071055.P2821287656599397467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267610 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071055.P2821287656599397467

namespace A071055

/-- `Δ[A267610(abs(1-n))]` -/
def P2821287656599397467.Spec : Prop :=
  ∀ n, P2821287656599397467.a n = A071055 n

end A071055

/-! ## A071055.P8838045071261493381

`Δ[n²-A171378(n)]`
-/

namespace A071055.P8838045071261493381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A171378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071055.P8838045071261493381

namespace A071055

/-- `Δ[n²-A171378(n)]` -/
def P8838045071261493381.Spec : Prop :=
  ∀ n, P8838045071261493381.a n = A071055 n

end A071055

/-! ## A071055.P13104321613672939316

`sqrt(A102376(n+1))-2`
-/

namespace A071055.P13104321613672939316
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A102376 (n + 1) : ℝ) - 2

end

end A071055.P13104321613672939316

namespace A071055

/-- `sqrt(A102376(n+1))-2` -/
def P13104321613672939316.Spec : Prop :=
  ∀ n, P13104321613672939316.a n = (A071055 n : ℝ)

end A071055

/-! ## A071055.P1066038885474980155

`Δ[A006046(n+1)]-2`
-/

namespace A071055.P1066038885474980155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A071055.P1066038885474980155

namespace A071055

/-- `Δ[A006046(n+1)]-2` -/
def P1066038885474980155.Spec : Prop :=
  ∀ n, P1066038885474980155.a n = A071055 n

end A071055

/-! ## A071055.P8003925793233330919

`2*(Δ[A193494(n)]-1)`
-/

namespace A071055.P8003925793233330919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n - 1)

end

end A071055.P8003925793233330919

namespace A071055

/-- `2*(Δ[A193494(n)]-1)` -/
def P8003925793233330919.Spec : Prop :=
  ∀ n, P8003925793233330919.a n = A071055 n

end A071055

/-! ## A071055.P14888316935737434929

`A060632(2*(n+1))-2`
-/

namespace A071055.P14888316935737434929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (2 * (n + 1)) - 2

end

end A071055.P14888316935737434929

namespace A071055

/-- `A060632(2*(n+1))-2` -/
def P14888316935737434929.Spec : Prop :=
  ∀ n, P14888316935737434929.a n = A071055 n

end A071055

/-! ## A071055.P1423666435675053892

`2^A000120(n+1)-2`
-/

namespace A071055.P1423666435675053892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000120 (n + 1) : ℤ) - 2

end

end A071055.P1423666435675053892

namespace A071055

/-- `2^A000120(n+1)-2` -/
def P1423666435675053892.Spec : Prop :=
  ∀ n, P1423666435675053892.a n = (A071055 n : ℚ)

end A071055

/-! ## A071055.P14992060877795887379

`∏[2/A006519(n+1)]-2`
-/

namespace A071055.P14992060877795887379
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A006519 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - 2

end

end A071055.P14992060877795887379

namespace A071055

/-- `∏[2/A006519(n+1)]-2` -/
def P14992060877795887379.Spec : Prop :=
  ∀ n, P14992060877795887379.a n = (A071055 n : ℚ)

end A071055

/-! ## A071055.P8036836706873030209

`A000203(2^(n-∑[val(n+1, 2)]))-1`
-/

namespace A071055.P8036836706873030209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))).toNat - 1

end

end A071055.P8036836706873030209

namespace A071055

/-- `A000203(2^(n-∑[val(n+1, 2)]))-1` -/
def P8036836706873030209.Spec : Prop :=
  ∀ n, P8036836706873030209.a n = A071055 n

end A071055

/-! ## A071055.P4959752293830719254

`Δ[A000203(lcm(n, a(n-1)+1)/n)]+a(n-1)` with `a(0)=0`
-/

namespace A071055.P4959752293830719254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A000203 (SequenceMachineLib.roundAway ((Int.lcm (n : ℤ) (f1 (n - 1) + 1) : ℚ) / (n : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  f1 (n + 1) - f1 n + a (n - 1)

end

end A071055.P4959752293830719254

namespace A071055

/-- `Δ[A000203(lcm(n, a(n-1)+1)/n)]+a(n-1)` -/
def P4959752293830719254.Spec : Prop :=
  ∀ n, P4959752293830719254.a n = A071055 n

end A071055

/-! ## A071055.P11255519793067894936

`A023889(A048896(n))`
-/

namespace A071055.P11255519793067894936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023889 (A048896 n).toNat

end

end A071055.P11255519793067894936

namespace A071055

/-- `A023889(A048896(n))` -/
def P11255519793067894936.Spec : Prop :=
  ∀ n, P11255519793067894936.a n = A071055 n

end A071055

/-! ## A071055.P12164552226567691737

`A000918(A000120(n+1))`
-/

namespace A071055.P12164552226567691737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000918 (A000120 (n + 1)).toNat

end

end A071055.P12164552226567691737

namespace A071055

/-- `A000918(A000120(n+1))` -/
def P12164552226567691737.Spec : Prop :=
  ∀ n, P12164552226567691737.a n = A071055 n

end A071055

/-! ## A071055.P7734076459379588455

`A023444(A001316(n+1))`
-/

namespace A071055.P7734076459379588455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A001316 (n + 1)).toNat

end

end A071055.P7734076459379588455

namespace A071055

/-- `A023444(A001316(n+1))` -/
def P7734076459379588455.Spec : Prop :=
  ∀ n, P7734076459379588455.a n = A071055 n

end A071055

/-! ## A071055.P237974393124416164

`A056453(A178493(n+1))`
-/

namespace A071055.P237974393124416164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056453 (A178493 (n + 1)).toNat

end

end A071055.P237974393124416164

namespace A071055

/-- `A056453(A178493(n+1))` -/
def P237974393124416164.Spec : Prop :=
  ∀ n, P237974393124416164.a n = A071055 n

end A071055

/-!
# A071057: Smallest number m such that m = prime(i+1) mod prime(i) for 1<=i<=n.

The programs for A071057, there is no canonical definition to state claims against.
-/

/-! ## A071057.P16564487791422731206

`∑[A266228(∑[A269565(n+1)])]`
-/

namespace A071057.P16564487791422731206
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269565 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266228 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071057.P16564487791422731206

/-! ## A071057.P8051461723831766374

`∑[A002110(n)*A072048(A002110(n))]`
-/

namespace A071057.P8051461723831766374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n * A072048 (A002110 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071057.P8051461723831766374

/-!
# A071058: Number of ways of pairing odd numbers in the range 1 to n with even numbers in the range n+1 to 2n such that each pair sums to a prime.

The programs for A071058, there is no canonical definition to state claims against.
-/

/-! ## A071058.P15081098133809449623

`A070897(n+1)/A071059(n+1)`
-/

namespace A071058.P15081098133809449623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070897 (n + 1) : ℚ) / (A071059 (n + 1) : ℚ)

end

end A071058.P15081098133809449623

/-!
# A071059: Number of ways of pairing even numbers in the range 1 to n with odd numbers in the range n+1 to 2n such that each pair sums to a prime.

The programs for A071059, there is no canonical definition to state claims against.
-/

/-! ## A071059.P11864035359920548948

`A070897(n+1)/A071058(n+1)`
-/

namespace A071059.P11864035359920548948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070897 (n + 1) : ℚ) / (A071058 (n + 1) : ℚ)

end

end A071059.P11864035359920548948

/-!
# A071060: Largest n-digit prime with only prime digits.

The programs for A071060, there is no canonical definition to state claims against.
-/

/-! ## A071060.P1529237889407569696

`A151800(A099667(n+1)-n)`
-/

namespace A071060.P1529237889407569696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A099667 (n + 1) - (n : ℤ)).toNat

end

end A071060.P1529237889407569696

/-!
# A071061: Abjad values of the Arabic letters in the traditional order for abjad calculations.

The programs for A071061, there is no canonical definition to state claims against.
-/

/-! ## A071061.P2815938235858731662

`∑[10^(comp[n*a(n-1)]-n)]` with `a(0)=10`
-/

namespace A071061.P2815938235858731662
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [10] fun n f2 =>
  n * f2 (n - 1)

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071061.P2815938235858731662

/-! ## A071061.P17125936631091259664

`∑[10^(comp[10*∏{p}[n+1, #]]-n)]`
-/

namespace A071061.P17125936631091259664
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (∏ p ∈ Nat.primeFactors (f3 n), p)

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071061.P17125936631091259664

/-! ## A071061.P16765891463753373043

`(a(n-1)+a(n-dr(n)))%∑[4*n]` with `a(0)=1`
-/

namespace A071061.P16765891463753373043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + a (n - SequenceMachineLib.digitalRoot (n : ℤ))) % (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A071061.P16765891463753373043

/-! ## A071061.P11259381760342935328

`(a(n-1)+a(n-dr(n)))*ceil(n/63)` with `a(0)=1`
-/

namespace A071061.P11259381760342935328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + a (n - SequenceMachineLib.digitalRoot (n : ℤ))) * ⌈(n : ℚ) / 63⌉

end

end A071061.P11259381760342935328

/-! ## A071061.P6017909720735675011

`((n%9+1)*10^floor(n/9))%(n²+7)²`
-/

namespace A071061.P6017909720735675011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((n % 9 + 1 : ℕ) : ℚ) * (10 : ℚ) ^ (⌊(n : ℚ) / 9⌋ : ℤ))) ((n ^ 2 + 7) ^ 2 : ℤ)

end

end A071061.P6017909720735675011

/-!
# A071062: Minimal set of prime-strings in base 10.

The programs for A071062, there is no canonical definition to state claims against.
-/

/-! ## A071062.P2771672793846199745

`p?[(A006093(n+1)+1)*A039994(n+1)]`
-/

namespace A071062.P2771672793846199745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) * A039994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A071062.P2771672793846199745

/-! ## A071062.P12604292439037196494

`p?[(A008864(n+1)-1)*A039994(n+1)]`
-/

namespace A071062.P12604292439037196494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) - 1) * A039994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A071062.P12604292439037196494

/-! ## A071062.P5107762211808907670

`p?[(A014692(n+1)+n)*A039994(n+1)]`
-/

namespace A071062.P5107762211808907670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014692 (n + 1) + (n : ℤ)) * A039994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A071062.P5107762211808907670

/-! ## A071062.P15082103054610833271

`p?[(A014688(n+1)-(n+1))*A039994(n+1)]`
-/

namespace A071062.P15082103054610833271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014688 (n + 1) - (n + 1 : ℤ)) * A039994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A071062.P15082103054610833271

/-!
# A071068: Number of ways to write n as a sum of two unordered squarefree numbers.

The programs for A071068, the canonical program `A071068.P12535416172445046017` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071068 has offset 1).

The definition of A071068 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A071068.P16071091946175131181

`(A262991(n+1)-A294101(n+1))/2`
-/

namespace A071068.P16071091946175131181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262991 (n + 1) - A294101 (n + 1) : ℚ) / 2

end

end A071068.P16071091946175131181

namespace A071068

/-- `(A262991(n+1)-A294101(n+1))/2` -/
def P16071091946175131181.Spec : Prop :=
  ∀ n, P16071091946175131181.a n = (A071068 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16071091946175131181.correct : P16071091946175131181.Spec := by
  intro n
  simp only [A071068, Nat.add_sub_cancel, A071068.P16071091946175131181.a, A071068.P12535416172445046017.f1, A071068.P12535416172445046017.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A262991, A262991.P2037548391319313371.a, A294101, A294101.P14662150348021070417.a, A262868, A262868.P7114850670441579188.f1, A262868.P7114850670441579188.a, A262869, A262869.P10644154218626239048.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A071068

/-! ## A071068.P12535416172445046017

`∑{#}[floor((n+1)/2)-1, A008683(#+1)²*A008683(n+1-(#+1))²]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A071068

/-- `∑{#}[floor((n+1)/2)-1, A008683(#+1)²*A008683(n+1-(#+1))²]` -/
def P12535416172445046017.Spec : Prop :=
  ∀ n, P12535416172445046017.a n = A071068 (n + 1)

theorem P12535416172445046017.correct : P12535416172445046017.Spec := by
  intro n
  simp only [A071068, Nat.add_sub_cancel]

end A071068

/-! ## A071068.P10074228873980062988

`ceil(A098235(1+n)/2)`
-/

namespace A071068.P10074228873980062988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A098235 (1 + n) : ℚ) / 2⌉

end

end A071068.P10074228873980062988

namespace A071068

/-- `ceil(A098235(1+n)/2)` -/
def P10074228873980062988.Spec : Prop :=
  ∀ n, P10074228873980062988.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P9072778167103515952

`A262351(1+n)/(1+n)`
-/

namespace A071068.P9072778167103515952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262351 (1 + n) : ℚ) / (1 + n : ℚ)

end

end A071068.P9072778167103515952

namespace A071068

/-- `A262351(1+n)/(1+n)` -/
def P9072778167103515952.Spec : Prop :=
  ∀ n, P9072778167103515952.a n = (A071068 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9072778167103515952.correct : P9072778167103515952.Spec := by
  sequence_tactic Tactics.window7_closers_references [A071068] [A071068.P9072778167103515952.a, A071068.P12535416172445046017.f1, A071068.P12535416172445046017.a] [A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A262351, A262351.P2096184182993145320.a]

end A071068

/-! ## A071068.P21889750826489025

`A110654(A098235(n+1))`
-/

namespace A071068.P21889750826489025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A098235 (n + 1)).toNat

end

end A071068.P21889750826489025

namespace A071068

/-- `A110654(A098235(n+1))` -/
def P21889750826489025.Spec : Prop :=
  ∀ n, P21889750826489025.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P15563190634992871068

`A004526(A098235(n+1)+1)`
-/

namespace A071068.P15563190634992871068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A098235 (n + 1) + 1).toNat

end

end A071068.P15563190634992871068

namespace A071068

/-- `A004526(A098235(n+1)+1)` -/
def P15563190634992871068.Spec : Prop :=
  ∀ n, P15563190634992871068.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P7900463182854455179

`A123108(A098235(n+1)+1)`
-/

namespace A071068.P7900463182854455179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A098235 (n + 1) + 1).toNat

end

end A071068.P7900463182854455179

namespace A071068

/-- `A123108(A098235(n+1)+1)` -/
def P7900463182854455179.Spec : Prop :=
  ∀ n, P7900463182854455179.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P10288914091058606228

`A008619(A098235(n+1)+1)-1`
-/

namespace A071068.P10288914091058606228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A098235 (n + 1) + 1).toNat - 1

end

end A071068.P10288914091058606228

namespace A071068

/-- `A008619(A098235(n+1)+1)-1` -/
def P10288914091058606228.Spec : Prop :=
  ∀ n, P10288914091058606228.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P17270865719698043565

`A004524(or(1, A098235(n+1)+1))`
-/

namespace A071068.P17270865719698043565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (Int.lor 1 (A098235 (n + 1) + 1)).toNat

end

end A071068.P17270865719698043565

namespace A071068

/-- `A004524(or(1, A098235(n+1)+1))` -/
def P17270865719698043565.Spec : Prop :=
  ∀ n, P17270865719698043565.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P7649491393858705880

`A028242(or(1, A098235(n+1)+1))`
-/

namespace A071068.P7649491393858705880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (Int.lor 1 (A098235 (n + 1) + 1)).toNat

end

end A071068.P7649491393858705880

namespace A071068

/-- `A028242(or(1, A098235(n+1)+1))` -/
def P7649491393858705880.Spec : Prop :=
  ∀ n, P7649491393858705880.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P7116105977391736994

`A262868(n+1)-A294233(n+1)`
-/

namespace A071068.P7116105977391736994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262868 (n + 1) - A294233 (n + 1)

end

end A071068.P7116105977391736994

namespace A071068

/-- `A262868(n+1)-A294233(n+1)` -/
def P7116105977391736994.Spec : Prop :=
  ∀ n, P7116105977391736994.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P13159850652843654603

`A262869(n+1)-A294232(n+1)`
-/

namespace A071068.P13159850652843654603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262869 (n + 1) - A294232 (n + 1)

end

end A071068.P13159850652843654603

namespace A071068

/-- `A262869(n+1)-A294232(n+1)` -/
def P13159850652843654603.Spec : Prop :=
  ∀ n, P13159850652843654603.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P6658909046531635598

`A294100(n+1)-A282380(n+1)`
-/

namespace A071068.P6658909046531635598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294100 (n + 1) - A282380 (n + 1)

end

end A071068.P6658909046531635598

namespace A071068

/-- `A294100(n+1)-A282380(n+1)` -/
def P6658909046531635598.Spec : Prop :=
  ∀ n, P6658909046531635598.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P3113212735379357775

`A262991(n+1)-A351833(n+1)`
-/

namespace A071068.P3113212735379357775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262991 (n + 1) - A351833 (n + 1)

end

end A071068.P3113212735379357775

namespace A071068

/-- `A262991(n+1)-A351833(n+1)` -/
def P3113212735379357775.Spec : Prop :=
  ∀ n, P3113212735379357775.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P16060459472227890801

`A351833(n+1)-A294101(n+1)`
-/

namespace A071068.P16060459472227890801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351833 (n + 1) - A294101 (n + 1)

end

end A071068.P16060459472227890801

namespace A071068

/-- `A351833(n+1)-A294101(n+1)` -/
def P16060459472227890801.Spec : Prop :=
  ∀ n, P16060459472227890801.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P1136387227020431476

`floor(A004275(A098235(n+1)+2)/4)`
-/

namespace A071068.P1136387227020431476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004275 (A098235 (n + 1) + 2).toNat : ℚ) / 4⌋

end

end A071068.P1136387227020431476

namespace A071068

/-- `floor(A004275(A098235(n+1)+2)/4)` -/
def P1136387227020431476.Spec : Prop :=
  ∀ n, P1136387227020431476.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P7172578014167518726

`(2*A262351(n+1))%record[A093178(n)]`
-/

namespace A071068.P7172578014167518726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A262351 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A071068.P7172578014167518726

namespace A071068

/-- `(2*A262351(n+1))%record[A093178(n)]` -/
def P7172578014167518726.Spec : Prop :=
  ∀ n, P7172578014167518726.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P16519228342453147201

`A098235(n+1)-A140106(A098235(n+1)+2)`
-/

namespace A071068.P16519228342453147201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098235 (n + 1) - A140106 (A098235 (n + 1) + 2).toNat

end

end A071068.P16519228342453147201

namespace A071068

/-- `A098235(n+1)-A140106(A098235(n+1)+2)` -/
def P16519228342453147201.Spec : Prop :=
  ∀ n, P16519228342453147201.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P9753685476184708259

`A262991(n+1)-(A294232(n+1)+A262868(n+1))`
-/

namespace A071068.P9753685476184708259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262991 (n + 1) - (A294232 (n + 1) + A262868 (n + 1))

end

end A071068.P9753685476184708259

namespace A071068

/-- `A262991(n+1)-(A294232(n+1)+A262868(n+1))` -/
def P9753685476184708259.Spec : Prop :=
  ∀ n, P9753685476184708259.a n = A071068 (n + 1)

end A071068

/-! ## A071068.P16003758540307055875

`A262868(n+1)+A294232(n+1)-A294101(n+1)`
-/

namespace A071068.P16003758540307055875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262868 (n + 1) + (A294232 (n + 1) - A294101 (n + 1))

end

end A071068.P16003758540307055875

namespace A071068

/-- `A262868(n+1)+A294232(n+1)-A294101(n+1)` -/
def P16003758540307055875.Spec : Prop :=
  ∀ n, P16003758540307055875.a n = A071068 (n + 1)

end A071068

/-!
# A071072: Minimal "multiples of 4" set in base 10.

The programs for A071072, there is no canonical definition to state claims against.
-/

/-! ## A071072.P2957216730434425060

`4*comp[∑[gcd(3, n)]+2]`
-/

namespace A071072.P2957216730434425060
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A071072.P2957216730434425060

/-! ## A071072.P8760063932516409567

`∑[16%∏{e}[n+1, 6*#]]`
-/

namespace A071072.P8760063932516409567
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 % (∏ p ∈ Nat.primeFactors (f2 n), 6 * Nat.factorization (f2 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071072.P8760063932516409567

/-! ## A071072.P4183944943304035069

`∑[and(20, ∏{e}[n+1, 6*#+1])]`
-/

namespace A071072.P4183944943304035069
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 20 (∏ p ∈ Nat.primeFactors (f2 n), (6 * Nat.factorization (f2 n) p + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071072.P4183944943304035069

/-! ## A071072.P7948128319766603911

`4*comp[∑[floor(a(n-3))]]` with `a(0)=5, a(1)=1, a(2)=1, a(3)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A071072.P7948128319766603911
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [5, 1, 1, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A071072.P7948128319766603911

/-! ## A071072.P16674390291789713382

`∑[∑{e}[∏{e}[n+1, C(#+5, 5)], #]²]`
-/

namespace A071072.P16674390291789713382
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), Nat.choose (Nat.factorization (f3 n) p + 5) 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071072.P16674390291789713382

/-!
# A071073: Minimal "multiples of 3" set in base 10.

The programs for A071073, there is no canonical definition to state claims against.
-/

/-! ## A071073.P12690593196649364495

`eq[A100063(A070565(n)), A138189(n)]`
-/

namespace A071073.P12690593196649364495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100063 (A070565 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138189 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A071073.P12690593196649364495

/-! ## A071073.P11701576455776381767

`eq[A027443(n+1), A103755(n+1)]`
-/

namespace A071073.P11701576455776381767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027443 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103755 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A071073.P11701576455776381767

/-! ## A071073.P14826313180812032845

`A335403(A051535(n))`
-/

namespace A071073.P14826313180812032845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335403 (A051535 n).toNat

end

end A071073.P14826313180812032845

/-! ## A071073.P952882515500369605

`eq[A152844(n), A162554(n+1)]`
-/

namespace A071073.P952882515500369605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152844 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162554 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A071073.P952882515500369605

/-!
# A071074: Sprague-Grundy values for the game of Double Kayles (octal game .7777).

The programs for A071074, there is no canonical definition to state claims against.
-/

/-! ## A071074.P8058180179025091802

`A274618(2*n)`
-/

namespace A071074.P8058180179025091802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274618 (2 * n)

end

end A071074.P8058180179025091802

/-!
# A071075: Number of permutations that avoid the generalized pattern 132-4.

The programs for A071075, there is no canonical definition to state claims against.
-/

/-! ## A071075.P14335242048124464295

`A006370(A177542(n)+A109153(n))`
-/

namespace A071075.P14335242048124464295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A177542 n + A109153 n).toNat

end

end A071075.P14335242048124464295

/-! ## A071075.P608192981538393341

`or(A037808(A113226(n)), A113226(n))`
-/

namespace A071075.P608192981538393341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A037808 (A113226 n).toNat) (A113226 n)

end

end A071075.P608192981538393341

/-! ## A071075.P15922646796791693310

`A175424(A189868(n+4))+A113226(n)`
-/

namespace A071075.P15922646796791693310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175424 (A189868 (n + 4)).toNat + A113226 n

end

end A071075.P15922646796791693310

/-!
# A071076: Number of permutations that avoid the generalized pattern 123-4.

The programs for A071076, there is no canonical definition to state claims against.
-/

/-! ## A071076.P2679734845279099836

`A172264(A328234(n!))`
-/

namespace A071076.P2679734845279099836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172264 (A328234 (Nat.factorial n)).toNat

end

end A071076.P2679734845279099836

/-! ## A071076.P1123483487467153183

`or(A131842(n), A350029(2^n))`
-/

namespace A071076.P1123483487467153183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A131842 n) (A350029 (2 ^ n))

end

end A071076.P1123483487467153183

/-! ## A071076.P9103719275306251007

`n!-A059995(A285002(n+1)²)`
-/

namespace A071076.P9103719275306251007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A059995 (A285002 (n + 1) ^ 2).toNat

end

end A071076.P9103719275306251007

/-!
# A071077: Number of permutations that avoid the generalized pattern 1234-5.

The programs for A071077, there is no canonical definition to state claims against.
-/

/-! ## A071077.P13984620103054799920

`A214701(n!)`
-/

namespace A071077.P13984620103054799920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214701 (Nat.factorial n)

end

end A071077.P13984620103054799920

/-! ## A071077.P10999801691712972586

`n!-A383511(n²+1)`
-/

namespace A071077.P10999801691712972586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A383511 (n ^ 2 + 1)

end

end A071077.P10999801691712972586

/-!
# A071079: Determinant of the n X n matrix whose element (i,j) equals the |i-j|-th prime or if i=j, 0.

The programs for A071079, there is no canonical definition to state claims against.
-/

/-! ## A071079.P14625974609398150133

`A136590(A144653(n)+A094040(n+1))`
-/

namespace A071079.P14625974609398150133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136590 (A144653 n + A094040 (n + 1)).toNat

end

end A071079.P14625974609398150133

/-!
# A071086: Number of integers of the form (nk)^2/(n^2+k^2), k>=1.

The programs for A071086, there is no canonical definition to state claims against.
-/

/-! ## A071086.P13863668106531648904

`A070304(1+n)-1`
-/

namespace A071086.P13863668106531648904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070304 (1 + n) - 1

end

end A071086.P13863668106531648904

/-! ## A071086.P7554323171835644190

`xor(-A070304(n+1), -1)`
-/

namespace A071086.P7554323171835644190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-A070304 (n + 1)) (-1)

end

end A071086.P7554323171835644190

/-! ## A071086.P11204618344730614782

`abs(1-A070304(-xor(n, -1)))`
-/

namespace A071086.P11204618344730614782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A070304 (-Int.xor (n : ℤ) (-1)).toNat|

end

end A071086.P11204618344730614782

/-! ## A071086.P132806579117836133

`A273882(A070304(n+1))`
-/

namespace A071086.P132806579117836133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273882 (A070304 (n + 1)).toNat

end

end A071086.P132806579117836133

/-! ## A071086.P3039189149617268584

`A003986(C(A070304(1+n), 2))`
-/

namespace A071086.P3039189149617268584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003986 (Nat.choose (A070304 (1 + n)).toNat 2)

end

end A071086.P3039189149617268584

/-! ## A071086.P13445859838506466863

`(A070304(n+1)+A028310(n))%(n+1)`
-/

namespace A071086.P13445859838506466863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070304 (n + 1) + A028310 n) (n + 1 : ℤ)

end

end A071086.P13445859838506466863

/-! ## A071086.P7149216746661371597

`floor(A070304(n+1)/ratio[A107994(n+1)])`
-/

namespace A071086.P7149216746661371597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A070304 (n + 1) : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))⌋

end

end A071086.P7149216746661371597

/-! ## A071086.P13351027678351109510

`floor(A070304(n+1)/ratio[A107998(n+1)])`
-/

namespace A071086.P13351027678351109510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107998 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A070304 (n + 1) : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))⌋

end

end A071086.P13351027678351109510

/-! ## A071086.P8121777726505735442

`A117010(n+1)%A070304(n+1)`
-/

namespace A071086.P8121777726505735442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117010 (n + 1)) (A070304 (n + 1))

end

end A071086.P8121777726505735442

/-! ## A071086.P7137909516209039090

`A083800(n+1)%A070304(n+1)`
-/

namespace A071086.P7137909516209039090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083800 (n + 1)) (A070304 (n + 1))

end

end A071086.P7137909516209039090

/-! ## A071086.P17678790687390584957

`A070198(n)%A070304(n+1)`
-/

namespace A071086.P17678790687390584957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A070304 (n + 1))

end

end A071086.P17678790687390584957

/-! ## A071086.P18202200571472821625

`A079782(n+1)%A070304(n+1)`
-/

namespace A071086.P18202200571472821625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A070304 (n + 1))

end

end A071086.P18202200571472821625

/-! ## A071086.P10669806398544799886

`A083685(n+1)%A070304(n+1)`
-/

namespace A071086.P10669806398544799886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A070304 (n + 1))

end

end A071086.P10669806398544799886

/-! ## A071086.P5278166412167812214

`A121934(n+1)%A070304(n+1)`
-/

namespace A071086.P5278166412167812214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A070304 (n + 1))

end

end A071086.P5278166412167812214

/-! ## A071086.P12418632442133908708

`A002262(A070304(n+1)+∑[n+2])`
-/

namespace A071086.P12418632442133908708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A070304 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A071086.P12418632442133908708

/-! ## A071086.P14440539466278611619

`A030494(n+1)%A070304(n+1)`
-/

namespace A071086.P14440539466278611619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A070304 (n + 1))

end

end A071086.P14440539466278611619

/-! ## A071086.P7676890649457086181

`A072828(n+1)%A070304(n+1)`
-/

namespace A071086.P7676890649457086181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A070304 (n + 1))

end

end A071086.P7676890649457086181

/-! ## A071086.P13547328478196670069

`A198277(n)%A070304(n+1)`
-/

namespace A071086.P13547328478196670069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198277 n) (A070304 (n + 1))

end

end A071086.P13547328478196670069

/-!
# A071087: w values for A071352.

The programs for A071087, there is no canonical definition to state claims against.
-/

/-! ## A071087.P13874428256095797783

`A129258(n*(C(n, 2)+1)+1+n)`
-/

namespace A071087.P13874428256095797783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129258 (n * (Nat.choose n 2 + 1) + 1 + n)

end

end A071087.P13874428256095797783

/-! ## A071087.P4483589695154158458

`eq[A103161(n+1), A180130(n)]`
-/

namespace A071087.P4483589695154158458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180130 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A071087.P4483589695154158458

/-!
# A071088: Number of permutations that avoid the generalized pattern 12345-6.

The programs for A071088, there is no canonical definition to state claims against.
-/

/-! ## A071088.P629702507474187441

`A000142(n)-A198317(C(n, 3))`
-/

namespace A071088.P629702507474187441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A198317 (Nat.choose n 3)

end

end A071088.P629702507474187441

/-!
# A071089: Remainder when sum of first n primes is divided by n-th prime.

The programs for A071089, the canonical program `A071089.P10721152534759414151` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071089 has offset 1).

The definition of A071089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A071089.P12776438982635372584

`A007504(n)%Δ[A007504(n)]`
-/

namespace A071089.P12776438982635372584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007504 n) (f1 (n + 1) - f1 n)

end

end A071089.P12776438982635372584

namespace A071089

/-- `A007504(n)%Δ[A007504(n)]` -/
def P12776438982635372584.Spec : Prop :=
  ∀ n, P12776438982635372584.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P2446088803354387900

`A007504(n+1)%A000040(n+1)`
-/

namespace A071089.P2446088803354387900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007504 (n + 1)) (A000040 (n + 1))

end

end A071089.P2446088803354387900

namespace A071089

/-- `A007504(n+1)%A000040(n+1)` -/
def P2446088803354387900.Spec : Prop :=
  ∀ n, P2446088803354387900.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P10721152534759414151

`∑[A000040(n+1)]%A006005(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A071089

/-- `∑[A000040(n+1)]%A006005(n+1)` -/
def P10721152534759414151.Spec : Prop :=
  ∀ n, P10721152534759414151.a n = A071089 (n + 1)

theorem P10721152534759414151.correct : P10721152534759414151.Spec := by
  intro n
  simp only [A071089, Nat.add_sub_cancel]

end A071089

/-! ## A071089.P13189715015661017493

`∑[A182986(n+1)]%A000040(n+1)`
-/

namespace A071089.P13189715015661017493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000040 (n + 1))

end

end A071089.P13189715015661017493

namespace A071089

/-- `∑[A182986(n+1)]%A000040(n+1)` -/
def P13189715015661017493.Spec : Prop :=
  ∀ n, P13189715015661017493.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P9041342466899689433

`∑[abs(A273960(n+1))]%A000040(n+1)`
-/

namespace A071089.P9041342466899689433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A273960 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A000040 (n + 1))

end

end A071089.P9041342466899689433

namespace A071089

/-- `∑[abs(A273960(n+1))]%A000040(n+1)` -/
def P9041342466899689433.Spec : Prop :=
  ∀ n, P9041342466899689433.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P15947398800179055592

`∑[sqrt(A001248(n+1))]%A000040(n+1)`
-/

namespace A071089.P15947398800179055592
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)) (A000040 (n + 1))

end

end A071089.P15947398800179055592

namespace A071089

/-- `∑[sqrt(A001248(n+1))]%A000040(n+1)` -/
def P15947398800179055592.Spec : Prop :=
  ∀ n, P15947398800179055592.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P3836078439358185528

`∑[∑[A054541(n+1)]]%A006005(n+1)`
-/

namespace A071089.P3836078439358185528
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A006005 (n + 1))

end

end A071089.P3836078439358185528

namespace A071089

/-- `∑[∑[A054541(n+1)]]%A006005(n+1)` -/
def P3836078439358185528.Spec : Prop :=
  ∀ n, P3836078439358185528.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P17290628998820157292

`∑[A014692(n+1)+n]%A006005(n+1)`
-/

namespace A071089.P17290628998820157292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014692 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A006005 (n + 1))

end

end A071089.P17290628998820157292

namespace A071089

/-- `∑[A014692(n+1)+n]%A006005(n+1)` -/
def P17290628998820157292.Spec : Prop :=
  ∀ n, P17290628998820157292.a n = A071089 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17290628998820157292.correct : P17290628998820157292.Spec := by
  intro n
  simp only [A071089, Nat.add_sub_cancel, A071089.P17290628998820157292.f1, A071089.P17290628998820157292.a, A071089.P10721152534759414151.f1, A071089.P10721152534759414151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A014692, A014692.P2004927767556050134.a, A000007, A000007.P6599383543502402472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A071089

/-! ## A071089.P903380535191467682

`∑[A001749(n+1)/4]%sqrt(A001248(n+1))`
-/

namespace A071089.P903380535191467682
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (n + 1) : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)) (SequenceMachineLib.roundAway (Real.sqrt (A001248 (n + 1) : ℝ)))

end

end A071089.P903380535191467682

namespace A071089

/-- `∑[A001749(n+1)/4]%sqrt(A001248(n+1))` -/
def P903380535191467682.Spec : Prop :=
  ∀ n, P903380535191467682.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P11347533250410750829

`∑[A033286(n+1)/(n+1)]%sqrt(A001248(n+1))`
-/

namespace A071089.P11347533250410750829
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033286 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)) (SequenceMachineLib.roundAway (Real.sqrt (A001248 (n + 1) : ℝ)))

end

end A071089.P11347533250410750829

namespace A071089

/-- `∑[A033286(n+1)/(n+1)]%sqrt(A001248(n+1))` -/
def P11347533250410750829.Spec : Prop :=
  ∀ n, P11347533250410750829.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P2308852693680722420

`∑[record[A006530(n+2)]]%(A040976(n+1)+2)`
-/

namespace A071089.P2308852693680722420
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A040976 (n + 1) + 2)

end

end A071089.P2308852693680722420

namespace A071089

/-- `∑[record[A006530(n+2)]]%(A040976(n+1)+2)` -/
def P2308852693680722420.Spec : Prop :=
  ∀ n, P2308852693680722420.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P16997854852443749242

`∑[record[A020639(n+2)]]%(A040976(n+1)+2)`
-/

namespace A071089.P16997854852443749242
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A040976 (n + 1) + 2)

end

end A071089.P16997854852443749242

namespace A071089

/-- `∑[record[A020639(n+2)]]%(A040976(n+1)+2)` -/
def P16997854852443749242.Spec : Prop :=
  ∀ n, P16997854852443749242.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P14995711130639085496

`A066913(Δ[A007504(n)])`
-/

namespace A071089.P14995711130639085496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066913 (f1 (n + 1) - f1 n).toNat

end

end A071089.P14995711130639085496

namespace A071089

/-- `A066913(Δ[A007504(n)])` -/
def P14995711130639085496.Spec : Prop :=
  ∀ n, P14995711130639085496.a n = A071089 (n + 1)

end A071089

/-! ## A071089.P12045747982009946084

`A334122(A006005(n+1))`
-/

namespace A071089.P12045747982009946084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334122 (A006005 (n + 1)).toNat

end

end A071089.P12045747982009946084

namespace A071089

/-- `A334122(A006005(n+1))` -/
def P12045747982009946084.Spec : Prop :=
  ∀ n, P12045747982009946084.a n = A071089 (n + 1)

end A071089

/-!
# A071090: Sum of middle divisors of n.

The programs for A071090, there is no canonical definition to state claims against.
-/

/-! ## A071090.P9351030610506261216

`A000203(n+1)-A302433(n+1)`
-/

namespace A071090.P9351030610506261216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A302433 (n + 1)

end

end A071090.P9351030610506261216

/-! ## A071090.P17819976481668728783

`Δ[A160664(n)]-A302433(n+1)`
-/

namespace A071090.P17819976481668728783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A302433 (n + 1)

end

end A071090.P17819976481668728783

/-! ## A071090.P4636951611889026461

`A361879(1+n)+A361824(n+1)`
-/

namespace A071090.P4636951611889026461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361879 (1 + n) + A361824 (n + 1)

end

end A071090.P4636951611889026461

/-! ## A071090.P2413485541474898328

`abs(Δ[A330725(n)])-A302433(n+1)`
-/

namespace A071090.P2413485541474898328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| - A302433 (n + 1)

end

end A071090.P2413485541474898328

/-! ## A071090.P11877299985633638347

`abs(A143348(n+1))-A302433(n+1)`
-/

namespace A071090.P11877299985633638347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A143348 (n + 1)| - A302433 (n + 1)

end

end A071090.P11877299985633638347

/-! ## A071090.P1776805417631977151

`sqrt(A072861(n+1))-A302433(n+1)`
-/

namespace A071090.P1776805417631977151
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072861 (n + 1) : ℝ) - (A302433 (n + 1) : ℝ)

end

end A071090.P1776805417631977151

/-! ## A071090.P7368335767890274569

`A245092(2*n+1)-A302433(n+1)`
-/

namespace A071090.P7368335767890274569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (2 * n + 1) - A302433 (n + 1)

end

end A071090.P7368335767890274569

/-! ## A071090.P10598699967447040065

`A074400(n+1)/2-A302433(n+1)`
-/

namespace A071090.P10598699967447040065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (n + 1) : ℚ) / 2 - (A302433 (n + 1) : ℚ)

end

end A071090.P10598699967447040065

/-! ## A071090.P14602653347558630912

`A127057(A000124(n))-A302433(n+1)`
-/

namespace A071090.P14602653347558630912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127057 (A000124 n).toNat - A302433 (n + 1)

end

end A071090.P14602653347558630912

/-!
# A071093: Number of perfect matchings in triangle graph with n nodes per side as n runs through numbers congruent to 0 or 3 mod 4.

The programs for A071093, there is no canonical definition to state claims against.
-/

/-! ## A071093.P10822972159884917819

`record[A039907(n)]`
-/

namespace A071093.P10822972159884917819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039907 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A071093.P10822972159884917819

/-! ## A071093.P5039834239688236929

`A039907(lt[0, A039907(n)])`
-/

namespace A071093.P5039834239688236929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039907 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039907 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A071093.P5039834239688236929

/-! ## A071093.P12269117349582932968

`A178446(A000035(n)+2*n)`
-/

namespace A071093.P12269117349582932968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178446 (A000035 n + (2 * n : ℤ)).toNat

end

end A071093.P12269117349582932968

/-!
# A071094: Number of ways to tile hexagon of edges n, n, n+1, n, n, n+1 with diamonds of side 1.

The programs for A071094, there is no canonical definition to state claims against.
-/

/-! ## A071094.P11989147175978350904

`A133815(A081268(n))`
-/

namespace A071094.P11989147175978350904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133815 (A081268 n).toNat

end

end A071094.P11989147175978350904

/-! ## A071094.P6612143628045239070

`A005130(n)*A005158(2*n+1)`
-/

namespace A071094.P6612143628045239070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005130 n * A005158 (2 * n + 1)

end

end A071094.P6612143628045239070

/-! ## A071094.P16607619324785906232

`sqrt(A049503(n))*A005158(2*n+1)`
-/

namespace A071094.P16607619324785906232
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A049503 n : ℝ) * (A005158 (2 * n + 1) : ℝ)

end

end A071094.P16607619324785906232

/-! ## A071094.P8606429245580253723

`A005809(n)/A000984(n)*A008793(n)`
-/

namespace A071094.P8606429245580253723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005809 n : ℚ) / (A000984 n : ℚ) * (A008793 n : ℚ)

end

end A071094.P8606429245580253723

/-! ## A071094.P17463361880189584335

`A120258(2*(n+1)²)`
-/

namespace A071094.P17463361880189584335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120258 (2 * (n + 1) ^ 2)

end

end A071094.P17463361880189584335

/-!
# A071095: Number of ways to tile hexagon of edges n, n+1, n+1, n, n+1, n+1 with diamonds of side 1.

The programs for A071095, there is no canonical definition to state claims against.
-/

/-! ## A071095.P10599019992979009115

`A133815(A022267(n+1))`
-/

namespace A071095.P10599019992979009115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133815 (A022267 (n + 1)).toNat

end

end A071095.P10599019992979009115

/-! ## A071095.P9596599045022312853

`Δ[A173312(n)]*A005158(2*n+1)`
-/

namespace A071095.P9596599045022312853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173312 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A005158 (2 * n + 1)

end

end A071095.P9596599045022312853

/-! ## A071095.P15382066526733649650

`A005130(n+1)*A005158(2*n+1)`
-/

namespace A071095.P15382066526733649650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005130 (n + 1) * A005158 (2 * n + 1)

end

end A071095.P15382066526733649650

/-! ## A071095.P12347562926851523051

`sqrt(A049503(n+1))*A005158(2*n+1)`
-/

namespace A071095.P12347562926851523051
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A049503 (n + 1) : ℝ) * (A005158 (2 * n + 1) : ℝ)

end

end A071095.P12347562926851523051

/-! ## A071095.P10577267356128373089

`A120258(2*(n+2)*n+1)`
-/

namespace A071095.P10577267356128373089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120258 (2 * (n + 2) * n + 1)

end

end A071095.P10577267356128373089

/-!
# A071096: Number of ways to tile hexagon of edges n, n+1, n+2, n, n+1, n+2 with diamonds of side 1.

The programs for A071096, there is no canonical definition to state claims against.
-/

/-! ## A071096.P6990884933418755997

`A008793(n+1)/2`
-/

namespace A071096.P6990884933418755997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008793 (n + 1) : ℚ) / 2

end

end A071096.P6990884933418755997

/-! ## A071096.P10034586220955100556

`A059476(n+1)/(2*A005130(n+1))`
-/

namespace A071096.P10034586220955100556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059476 (n + 1) : ℚ) / (2 * A005130 (n + 1) : ℚ)

end

end A071096.P10034586220955100556

/-!
# A071099: a(n) = (n-1)*(n+3) - 2^n + 4.

The programs for A071099, the canonical program `A071099.P12525717258937568944` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A071099 has offset 0).

The definition of A071099 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-1)*(n+3)-2^n+4` (program `A071099.P12525717258937568944`, by `A071099.P12525717258937568944.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A071099.P12525717258937568944

`(n-1)*(n+3)-2^n+4`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A071099

/-- `(n-1)*(n+3)-2^n+4` -/
def P12525717258937568944.Spec : Prop :=
  ∀ n, P12525717258937568944.a n = A071099 n

theorem P12525717258937568944.correct : P12525717258937568944.Spec := by
  intro n
  simp only [A071099]

end A071099

/-! ## A071099.P4057383705743755835

`ogf((2x-5x^2+x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A071099.P4057383705743755835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -5, 1] [1, -5, 9, -7, 2] n

end

end A071099.P4057383705743755835

namespace A071099

/-- `ogf((2x-5x^2+x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P4057383705743755835.Spec : Prop :=
  ∀ n, P4057383705743755835.a n = A071099 n

/-- Found by the tactic `generating_function`. -/
theorem P4057383705743755835.correct : P4057383705743755835.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A071099, Nat.add_sub_cancel, A071099.P4057383705743755835.a, A071099.P12525717258937568944.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A071099

/-! ## A071099.P16395756895697572907

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=8`
-/

namespace A071099.P16395756895697572907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5, 8] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A071099.P16395756895697572907

namespace A071099

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P16395756895697572907.Spec : Prop :=
  ∀ n, P16395756895697572907.a n = A071099 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16395756895697572907.correct : P16395756895697572907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A071099, Nat.add_sub_cancel, A071099.P16395756895697572907.a, A071099.P12525717258937568944.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A071099, Nat.add_sub_cancel, A071099.P16395756895697572907.a, A071099.P12525717258937568944.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A071099

/-! ## A071099.P18010499243849376018

`∑{#}[n-1, n+2-2^#]`
-/

namespace A071099.P18010499243849376018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n + 2 : ℤ) - (2 ^ k : ℤ))

end

end A071099.P18010499243849376018

namespace A071099

/-- `∑{#}[n-1, n+2-2^#]` -/
def P18010499243849376018.Spec : Prop :=
  ∀ n, P18010499243849376018.a n = A071099 n

end A071099

/-! ## A071099.P7353120587822915902

`∑[a(n-1)+2]-2^n` with `a(0)=1`
-/

namespace A071099.P7353120587822915902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (2 ^ n : ℤ)

end

end A071099.P7353120587822915902

namespace A071099

/-- `∑[a(n-1)+2]-2^n` -/
def P7353120587822915902.Spec : Prop :=
  ∀ n, P7353120587822915902.a n = A071099 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7353120587822915902.correct : P7353120587822915902.Spec := by
  sequence_tactic Tactics.keepers_merged [A071099] [A071099.P7353120587822915902.f1, A071099.P7353120587822915902.a, A071099.P12525717258937568944.a] []

end A071099

/-! ## A071099.P1946427148167670414

`∑[∑[2*(a(n-1)-1)]]` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A071099.P1946427148167670414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1] fun n f2 =>
  2 * (f2 (n - 1) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071099.P1946427148167670414

namespace A071099

/-- `∑[∑[2*(a(n-1)-1)]]` -/
def P1946427148167670414.Spec : Prop :=
  ∀ n, P1946427148167670414.a n = A071099 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1946427148167670414.correct : P1946427148167670414.Spec := by
  sequence_tactic Tactics.keepers_merged [A071099] [A071099.P1946427148167670414.f2, A071099.P1946427148167670414.f1, A071099.P1946427148167670414.a, A071099.P12525717258937568944.a] []

end A071099

/-! ## A071099.P12895688887911580383

`2*(a(n-1)+1)-(n-1)²` with `a(0)=0`
-/

namespace A071099.P12895688887911580383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * (a (n - 1) + 1) - ((n : ℤ) - 1) ^ 2

end

end A071099.P12895688887911580383

namespace A071099

/-- `2*(a(n-1)+1)-(n-1)²` -/
def P12895688887911580383.Spec : Prop :=
  ∀ n, P12895688887911580383.a n = A071099 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12895688887911580383.correct : P12895688887911580383.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A071099, Nat.add_sub_cancel, A071099.P12895688887911580383.a, A071099.P12525717258937568944.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A071099, Nat.add_sub_cancel, A071099.P12895688887911580383.a, A071099.P12525717258937568944.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A071099

/-! ## A071099.P16893788616243329129

`n*(2-n)+2*a(n-1)+1` with `a(0)=0`
-/

namespace A071099.P16893788616243329129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) * (2 - (n : ℤ)) + 2 * a (n - 1) + 1

end

end A071099.P16893788616243329129

namespace A071099

/-- `n*(2-n)+2*a(n-1)+1` -/
def P16893788616243329129.Spec : Prop :=
  ∀ n, P16893788616243329129.a n = A071099 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16893788616243329129.correct : P16893788616243329129.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A071099, Nat.add_sub_cancel, A071099.P16893788616243329129.a, A071099.P12525717258937568944.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A071099, Nat.add_sub_cancel, A071099.P16893788616243329129.a, A071099.P12525717258937568944.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A071099

/-! ## A071099.P6193575408652134239

`∑[∑[a(n-1)+a(n-1)-2]]` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A071099.P6193575408652134239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071099.P6193575408652134239

namespace A071099

/-- `∑[∑[a(n-1)+a(n-1)-2]]` -/
def P6193575408652134239.Spec : Prop :=
  ∀ n, P6193575408652134239.a n = A071099 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6193575408652134239.correct : P6193575408652134239.Spec := by
  sequence_tactic Tactics.keepers_merged [A071099] [A071099.P6193575408652134239.f2, A071099.P6193575408652134239.f1, A071099.P6193575408652134239.a, A071099.P12525717258937568944.a] []

end A071099

/-! ## A071099.P7670260264049022981

`∑[∑[a(n-1)-(2-a(n-1))]]` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A071099.P7670260264049022981
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1] fun n f2 =>
  f2 (n - 1) - (2 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071099.P7670260264049022981

namespace A071099

/-- `∑[∑[a(n-1)-(2-a(n-1))]]` -/
def P7670260264049022981.Spec : Prop :=
  ∀ n, P7670260264049022981.a n = A071099 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7670260264049022981.correct : P7670260264049022981.Spec := by
  sequence_tactic Tactics.keepers_merged [A071099] [A071099.P7670260264049022981.f2, A071099.P7670260264049022981.f1, A071099.P7670260264049022981.a, A071099.P12525717258937568944.a] []

end A071099

/-! ## A071099.P12680681780411686704

`∑[Δ[n²]-A011782(n)]`
-/

namespace A071099.P12680681780411686704
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071099.P12680681780411686704

namespace A071099

/-- `∑[Δ[n²]-A011782(n)]` -/
def P12680681780411686704.Spec : Prop :=
  ∀ n, P12680681780411686704.a n = A071099 n

end A071099

/-! ## A071099.P4899114626341433602

`∑[2*n+1-A166444(n+1)]`
-/

namespace A071099.P4899114626341433602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - A166444 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071099.P4899114626341433602

namespace A071099

/-- `∑[2*n+1-A166444(n+1)]` -/
def P4899114626341433602.Spec : Prop :=
  ∀ n, P4899114626341433602.a n = A071099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4899114626341433602.correct : P4899114626341433602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071099] [A071099.P4899114626341433602.f1, A071099.P4899114626341433602.a, A071099.P12525717258937568944.a] [A166444, A166444.P241271537979937135.a]

end A071099

/-! ## A071099.P13484869800635609861

`∑[A005408(n)-∑[A034008(n)]]`
-/

namespace A071099.P13484869800635609861
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071099.P13484869800635609861

namespace A071099

/-- `∑[A005408(n)-∑[A034008(n)]]` -/
def P13484869800635609861.Spec : Prop :=
  ∀ n, P13484869800635609861.a n = A071099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13484869800635609861.correct : P13484869800635609861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071099] [A071099.P13484869800635609861.f2, A071099.P13484869800635609861.f1, A071099.P13484869800635609861.a, A071099.P12525717258937568944.a] [A005408, A005408.P17437947328870227736.a, A034008, A034008.P3865077651518371232.a]

end A071099

/-! ## A071099.P11167481868132269278

`∑[A004277(n)-abs(1-A131577(n))]`
-/

namespace A071099.P11167481868132269278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n - |1 - A131577 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A071099.P11167481868132269278

namespace A071099

/-- `∑[A004277(n)-abs(1-A131577(n))]` -/
def P11167481868132269278.Spec : Prop :=
  ∀ n, P11167481868132269278.a n = A071099 n

end A071099

/-! ## A071099.P5600349313437036558

`Δ[∑[n²]-A000051(n)]`
-/

namespace A071099.P5600349313437036558
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A000051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071099.P5600349313437036558

namespace A071099

/-- `Δ[∑[n²]-A000051(n)]` -/
def P5600349313437036558.Spec : Prop :=
  ∀ n, P5600349313437036558.a n = A071099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5600349313437036558.correct : P5600349313437036558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071099] [A071099.P5600349313437036558.f2, A071099.P5600349313437036558.f1, A071099.P5600349313437036558.a, A071099.P12525717258937568944.a] [A000051, A000051.P14067217022188782580.a]

end A071099

/-! ## A071099.P1250574215654345954

`Δ[∑[n²]-A000079(n)]`
-/

namespace A071099.P1250574215654345954
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071099.P1250574215654345954

namespace A071099

/-- `Δ[∑[n²]-A000079(n)]` -/
def P1250574215654345954.Spec : Prop :=
  ∀ n, P1250574215654345954.a n = A071099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1250574215654345954.correct : P1250574215654345954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071099] [A071099.P1250574215654345954.f2, A071099.P1250574215654345954.f1, A071099.P1250574215654345954.a, A071099.P12525717258937568944.a] [A000079, A000079.P10855139691139572931.a]

end A071099

/-! ## A071099.P6386524050341123328

`Δ[∑[n²]-A000225(n)]`
-/

namespace A071099.P6386524050341123328
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071099.P6386524050341123328

namespace A071099

/-- `Δ[∑[n²]-A000225(n)]` -/
def P6386524050341123328.Spec : Prop :=
  ∀ n, P6386524050341123328.a n = A071099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6386524050341123328.correct : P6386524050341123328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071099] [A071099.P6386524050341123328.f2, A071099.P6386524050341123328.f1, A071099.P6386524050341123328.a, A071099.P12525717258937568944.a] [A000225, A000225.P6535533121115206393.a]

end A071099

/-! ## A071099.P1049704096672525917

`Δ[∑[n²]-A000918(n)]`
-/

namespace A071099.P1049704096672525917
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A000918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071099.P1049704096672525917

namespace A071099

/-- `Δ[∑[n²]-A000918(n)]` -/
def P1049704096672525917.Spec : Prop :=
  ∀ n, P1049704096672525917.a n = A071099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1049704096672525917.correct : P1049704096672525917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071099] [A071099.P1049704096672525917.f2, A071099.P1049704096672525917.f1, A071099.P1049704096672525917.a, A071099.P12525717258937568944.a] [A000918, A000918.P14329454465793069288.a]

end A071099

/-! ## A071099.P17089696431362163769

`Δ[∑[n²]-A036563(n)]`
-/

namespace A071099.P17089696431362163769
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A036563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071099.P17089696431362163769

namespace A071099

/-- `Δ[∑[n²]-A036563(n)]` -/
def P17089696431362163769.Spec : Prop :=
  ∀ n, P17089696431362163769.a n = A071099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17089696431362163769.correct : P17089696431362163769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071099] [A071099.P17089696431362163769.f2, A071099.P17089696431362163769.f1, A071099.P17089696431362163769.a, A071099.P12525717258937568944.a] [A036563, A036563.P16747850807333830855.a]

end A071099

/-! ## A071099.P14200876117669256178

`Δ[∑[n²]-A168415(n)]`
-/

namespace A071099.P14200876117669256178
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A168415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A071099.P14200876117669256178

namespace A071099

/-- `Δ[∑[n²]-A168415(n)]` -/
def P14200876117669256178.Spec : Prop :=
  ∀ n, P14200876117669256178.a n = A071099 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14200876117669256178.correct : P14200876117669256178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A071099] [A071099.P14200876117669256178.f2, A071099.P14200876117669256178.f1, A071099.P14200876117669256178.a, A071099.P12525717258937568944.a] [A168415, A168415.P15469723963420890649.a]

end A071099

