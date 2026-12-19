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
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C048
import Seq.B000.C051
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
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A174700: The number of permutations p of {1,...,n} such that |p(i)-p(i+1)| is in {1,2,3} for all i from 1 to n-1.

The programs for A174700, there is no canonical definition to state claims against.
-/

/-! ## A174700.P4711249190509134993

`A020639(A000142(n))*A242526(n+1)`
-/

namespace A174700.P4711249190509134993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000142 n).toNat * A242526 (n + 1)

end

end A174700.P4711249190509134993

/-! ## A174700.P12952567654872077211

`A020639(A003665(n))*A242526(n+1)`
-/

namespace A174700.P12952567654872077211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A003665 n).toNat * A242526 (n + 1)

end

end A174700.P12952567654872077211

/-! ## A174700.P10099545203189481020

`A054350(A003701(n))*A242526(n+1)`
-/

namespace A174700.P10099545203189481020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054350 (A003701 n).toNat * A242526 (n + 1)

end

end A174700.P10099545203189481020

/-! ## A174700.P405073607529744695

`A069932(A001003(n))*A242526(n+1)`
-/

namespace A174700.P405073607529744695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069932 (A001003 n).toNat * A242526 (n + 1)

end

end A174700.P405073607529744695

/-! ## A174700.P10064518436385236905

`A020639(A053502(n))*A242526(n+1)`
-/

namespace A174700.P10064518436385236905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A053502 n).toNat * A242526 (n + 1)

end

end A174700.P10064518436385236905

/-!
# A174701: The number of permutations p of {1,...,n} such that |p(i)-p(i+1)| is in {1,2,3,4} for all i from 1 to n-1.

The programs for A174701, there is no canonical definition to state claims against.
-/

/-! ## A174701.P14108872704296429461

`record[A264977(A346422(n))]`
-/

namespace A174701.P14108872704296429461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264977 (A346422 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174701.P14108872704296429461

/-! ## A174701.P6775056121911189979

`A250245(∏[∑[A334369(n)]])`
-/

namespace A174701.P6775056121911189979
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334369 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250245 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A174701.P6775056121911189979

/-! ## A174701.P8645445792069855365

`A245812(A193231(3*a(n-1)-1))` with `a(0)=1`
-/

namespace A174701.P8645445792069855365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A245812 (A193231 (3 * a (n - 1) - 1).toNat).toNat

end

end A174701.P8645445792069855365

/-!
# A174702: The number of permutations p of {1,...,n} such that |p(i)-p(i+1)| is in {1,2,3,4,5} for all i from 1 to n-1.

The programs for A174702, there is no canonical definition to state claims against.
-/

/-! ## A174702.P4189061740865081551

`A056960((1+n)!)`
-/

namespace A174702.P4189061740865081551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056960 (Nat.factorial (1 + n))

end

end A174702.P4189061740865081551

/-! ## A174702.P5606837501889102477

`A228732((n+1)!)`
-/

namespace A174702.P5606837501889102477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228732 (Nat.factorial (n + 1))

end

end A174702.P5606837501889102477

/-!
# A174705: The number of permutations p of {1,...,n} such that |p(i)-p(i+1)| is in {2,3,4,5} for all i from 1 to n-1.

The programs for A174705, there is no canonical definition to state claims against.
-/

/-! ## A174705.P10671517313260147616

`A000774(A060831(n))%A064429(A020019(n))`
-/

namespace A174705.P10671517313260147616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000774 (A060831 n).toNat) (A064429 (A020019 n).toNat)

end

end A174705.P10671517313260147616

/-! ## A174705.P8385171993168561802

`A053347(n)%A014085(A321387(n))`
-/

namespace A174705.P8385171993168561802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053347 n) (A014085 (A321387 n).toNat)

end

end A174705.P8385171993168561802

/-!
# A174707: The number of permutations p of {1,...,n} such that |p(i)-p(i+1)| is in {3,4,5} for all i from 1 to n-1.

The programs for A174707, there is no canonical definition to state claims against.
-/

/-! ## A174707.P11478043797016905595

`A351978(xor(n², A066298(n+1)))`
-/

namespace A174707.P11478043797016905595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351978 (Int.xor (n ^ 2 : ℤ) (A066298 (n + 1))).toNat

end

end A174707.P11478043797016905595

/-! ## A174707.P2805534010841461394

`A326744(A000045(n))%A084517(n)`
-/

namespace A174707.P2805534010841461394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A326744 (A000045 n).toNat) (A084517 n)

end

end A174707.P2805534010841461394

/-! ## A174707.P18369903761303877321

`and(A020036(n), A313367(A157051(n)))`
-/

namespace A174707.P18369903761303877321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020036 n) (A313367 (A157051 n).toNat)

end

end A174707.P18369903761303877321

/-! ## A174707.P6582553515218057931

`and(A095068(A036378(n)), A151538(n+1))`
-/

namespace A174707.P6582553515218057931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A095068 (A036378 n).toNat) (A151538 (n + 1))

end

end A174707.P6582553515218057931

/-!
# A174709: Partial sums of floor(n/6).

The programs for A174709, the canonical program `A174709.P9945008165247424543` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174709 has offset 0).

The definition of A174709 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174709.P9945008165247424543

`floor((n-2)²/12)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174709

/-- `floor((n-2)²/12)` -/
def P9945008165247424543.Spec : Prop :=
  ∀ n, P9945008165247424543.a n = A174709 n

theorem P9945008165247424543.correct : P9945008165247424543.Spec := by
  intro n
  simp only [A174709]

end A174709

/-! ## A174709.P3475340311782695642

`a(n-6)+n-5` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0`
-/

namespace A174709.P3475340311782695642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 0] fun n a =>
  a (n - 6) + (n : ℤ) - 5

end

end A174709.P3475340311782695642

namespace A174709

/-- `a(n-6)+n-5` -/
def P3475340311782695642.Spec : Prop :=
  ∀ n, P3475340311782695642.a n = A174709 n

end A174709

/-! ## A174709.P2648142885049518536

`ogf(x^6/(1-2x+x^2-x^6+2x^7-x^8))`
-/

namespace A174709.P2648142885049518536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1] [1, -2, 1, 0, 0, 0, -1, 2, -1] n

end

end A174709.P2648142885049518536

namespace A174709

/-- `ogf(x^6/(1-2x+x^2-x^6+2x^7-x^8))` -/
def P2648142885049518536.Spec : Prop :=
  ∀ n, P2648142885049518536.a n = A174709 n

end A174709

/-! ## A174709.P12888053272274442402

`∑[floor(xor(1, n)/6)]`
-/

namespace A174709.P12888053272274442402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 n : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174709.P12888053272274442402

namespace A174709

/-- `∑[floor(xor(1, n)/6)]` -/
def P12888053272274442402.Spec : Prop :=
  ∀ n, P12888053272274442402.a n = A174709 n

end A174709

/-! ## A174709.P1833497528087203963

`∑[floor(n/6)%(n+1)]`
-/

namespace A174709.P1833497528087203963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℚ) / 6⌋ (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174709.P1833497528087203963

namespace A174709

/-- `∑[floor(n/6)%(n+1)]` -/
def P1833497528087203963.Spec : Prop :=
  ∀ n, P1833497528087203963.a n = A174709 n

end A174709

/-! ## A174709.P5831681600693746410

`floor(a(n-1)+n/6)` with `a(0)=0`
-/

namespace A174709.P5831681600693746410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n : ℚ) / 6⌋

end

end A174709.P5831681600693746410

namespace A174709

/-- `floor(a(n-1)+n/6)` -/
def P5831681600693746410.Spec : Prop :=
  ∀ n, P5831681600693746410.a n = A174709 n

end A174709

/-! ## A174709.P8200871551409607172

`∑[round(∑[(n-1)%2]/3)]`
-/

namespace A174709.P8200871551409607172
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174709.P8200871551409607172

namespace A174709

/-- `∑[round(∑[(n-1)%2]/3)]` -/
def P8200871551409607172.Spec : Prop :=
  ∀ n, P8200871551409607172.a n = A174709 n

end A174709

/-! ## A174709.P1548708579032732199

`∑[∑[char[6+a(n-1)]]]` with `a(0)=6`
-/

namespace A174709.P1548708579032732199
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f3 =>
  6 + f3 (n - 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174709.P1548708579032732199

namespace A174709

/-- `∑[∑[char[6+a(n-1)]]]` -/
def P1548708579032732199.Spec : Prop :=
  ∀ n, (P1548708579032732199.a n : ℤ) = A174709 n

end A174709

/-! ## A174709.P9903050505351963532

`∑[floor(n/6)]%(3^row(n))`
-/

namespace A174709.P9903050505351963532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (3 ^ SequenceMachineLib.triRow n : ℤ)

end

end A174709.P9903050505351963532

namespace A174709

/-- `∑[floor(n/6)]%(3^row(n))` -/
def P9903050505351963532.Spec : Prop :=
  ∀ n, P9903050505351963532.a n = A174709 n

end A174709

/-! ## A174709.P3223533948408773683

`a(n-1)-floor((5-n)/6)` with `a(0)=0`
-/

namespace A174709.P3223533948408773683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - ⌊(5 - (n : ℤ) : ℚ) / 6⌋

end

end A174709.P3223533948408773683

namespace A174709

/-- `a(n-1)-floor((5-n)/6)` -/
def P3223533948408773683.Spec : Prop :=
  ∀ n, P3223533948408773683.a n = A174709 n

end A174709

/-! ## A174709.P15834915017052770063

`n-5+a(n-6)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0`
-/

namespace A174709.P15834915017052770063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 0] fun n a =>
  (n : ℤ) - 5 + a (n - 6)

end

end A174709.P15834915017052770063

namespace A174709

/-- `n-5+a(n-6)` -/
def P15834915017052770063.Spec : Prop :=
  ∀ n, P15834915017052770063.a n = A174709 n

end A174709

/-! ## A174709.P9667347947688477385

`∑[A152467(n)]`
-/

namespace A174709.P9667347947688477385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174709.P9667347947688477385

namespace A174709

/-- `∑[A152467(n)]` -/
def P9667347947688477385.Spec : Prop :=
  ∀ n, P9667347947688477385.a n = A174709 n

end A174709

/-! ## A174709.P9712790334832843141

`A008724(abs(2-n))`
-/

namespace A174709.P9712790334832843141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008724 |2 - (n : ℤ)|.toNat

end

end A174709.P9712790334832843141

namespace A174709

/-- `A008724(abs(2-n))` -/
def P9712790334832843141.Spec : Prop :=
  ∀ n, P9712790334832843141.a n = A174709 n

end A174709

/-! ## A174709.P11232161285635232146

`∑[A097992(n)-1]`
-/

namespace A174709.P11232161285635232146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097992 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174709.P11232161285635232146

namespace A174709

/-- `∑[A097992(n)-1]` -/
def P11232161285635232146.Spec : Prop :=
  ∀ n, P11232161285635232146.a n = A174709 n

end A174709

/-! ## A174709.P4921253326733262543

`∑[A047368(n+1)-n]`
-/

namespace A174709.P4921253326733262543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047368 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174709.P4921253326733262543

namespace A174709

/-- `∑[A047368(n+1)-n]` -/
def P4921253326733262543.Spec : Prop :=
  ∀ n, P4921253326733262543.a n = A174709 n

end A174709

/-! ## A174709.P11296661213602565861

`A275673(n+2)-(n+2)`
-/

namespace A174709.P11296661213602565861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275673 (n + 2) - (n + 2 : ℤ)

end

end A174709.P11296661213602565861

namespace A174709

/-- `A275673(n+2)-(n+2)` -/
def P11296661213602565861.Spec : Prop :=
  ∀ n, P11296661213602565861.a n = A174709 n

end A174709

/-! ## A174709.P14217963850051214970

`(A008813(n)-(n+1))/2`
-/

namespace A174709.P14217963850051214970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008813 n - (n + 1 : ℤ) : ℚ) / 2

end

end A174709.P14217963850051214970

namespace A174709

/-- `(A008813(n)-(n+1))/2` -/
def P14217963850051214970.Spec : Prop :=
  ∀ n, P14217963850051214970.a n = (A174709 n : ℚ)

end A174709

/-! ## A174709.P11027949272899202320

`∑[A047304(n+1)-(n+1)]`
-/

namespace A174709.P11027949272899202320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047304 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174709.P11027949272899202320

namespace A174709

/-- `∑[A047304(n+1)-(n+1)]` -/
def P11027949272899202320.Spec : Prop :=
  ∀ n, P11027949272899202320.a n = A174709 n

end A174709

/-! ## A174709.P9433791860277531736

`A242771(n+1)-A171662(n)`
-/

namespace A174709.P9433791860277531736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242771 (n + 1) - A171662 n

end

end A174709.P9433791860277531736

namespace A174709

/-- `A242771(n+1)-A171662(n)` -/
def P9433791860277531736.Spec : Prop :=
  ∀ n, P9433791860277531736.a n = A174709 n

end A174709

/-! ## A174709.P9015916312662029685

`A002620(n)+A171965(n)-A171965(n+1)`
-/

namespace A174709.P9015916312662029685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n + (A171965 n - A171965 (n + 1))

end

end A174709.P9015916312662029685

namespace A174709

/-- `A002620(n)+A171965(n)-A171965(n+1)` -/
def P9015916312662029685.Spec : Prop :=
  ∀ n, P9015916312662029685.a n = A174709 n

end A174709

/-!
# A174711: Composites of the form 2*n^n + 1 = A216147(n).

The programs for A174711, there is no canonical definition to state claims against.
-/

/-! ## A174711.P14323455814884917555

`A216147(A000005(3^(n+1)))`
-/

namespace A174711.P14323455814884917555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216147 (A000005 (3 ^ (n + 1))).toNat

end

end A174711.P14323455814884917555

/-! ## A174711.P10380639933410274054

`A013499(n+2)+A010051(A062587(n+1))`
-/

namespace A174711.P10380639933410274054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013499 (n + 2) + A010051 (A062587 (n + 1)).toNat

end

end A174711.P10380639933410274054

/-! ## A174711.P4998570750075148631

`A057427(A213969(2*n+3))+A013499(n+2)`
-/

namespace A174711.P4998570750075148631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A213969 (2 * n + 3)).toNat + A013499 (n + 2)

end

end A174711.P4998570750075148631

/-! ## A174711.P12449647069198014404

`A132199(A372735(3*n+2))+A013499(n+2)`
-/

namespace A174711.P12449647069198014404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132199 (A372735 (3 * n + 2)).toNat + A013499 (n + 2)

end

end A174711.P12449647069198014404

/-! ## A174711.P4029018068762480889

`A057427(A000041(3*n+4))+A013499(n+2)`
-/

namespace A174711.P4029018068762480889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A000041 (3 * n + 4)).toNat + A013499 (n + 2)

end

end A174711.P4029018068762480889

/-!
# A174712: Triangle T(n,k) read by rows in which the right border is A000041, else zero, n >= 0.

The programs for A174712, the canonical program `A174712.P64000258999056479` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174712 has offset 0).

The definition of A174712 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174712.P11860383296784129146

`Δ[A386638(2*row(n))]`
-/

namespace A174712.P11860383296784129146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386638 (2 * SequenceMachineLib.triRow n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174712.P11860383296784129146

namespace A174712

/-- `Δ[A386638(2*row(n))]` -/
def P11860383296784129146.Spec : Prop :=
  ∀ n, P11860383296784129146.a n = A174712 n

end A174712

/-! ## A174712.P5643806829565186592

`Δ[row(n)]*A054225(n)`
-/

namespace A174712.P5643806829565186592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A054225 n

end

end A174712.P5643806829565186592

namespace A174712

/-- `Δ[row(n)]*A054225(n)` -/
def P5643806829565186592.Spec : Prop :=
  ∀ n, P5643806829565186592.a n = A174712 n

end A174712

/-! ## A174712.P3393406819690846432

`Δ[row(n)]*A175804(n)`
-/

namespace A174712.P3393406819690846432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A175804 n

end

end A174712.P3393406819690846432

namespace A174712

/-- `Δ[row(n)]*A175804(n)` -/
def P3393406819690846432.Spec : Prop :=
  ∀ n, P3393406819690846432.a n = A174712 n

end A174712

/-! ## A174712.P18301420471040391458

`Δ[row(n)]*A194621(n)`
-/

namespace A174712.P18301420471040391458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A194621 n

end

end A174712.P18301420471040391458

namespace A174712

/-- `Δ[row(n)]*A194621(n)` -/
def P18301420471040391458.Spec : Prop :=
  ∀ n, P18301420471040391458.a n = A174712 n

end A174712

/-! ## A174712.P11969839976342418882

`Δ[row(n)]*A322210(n)`
-/

namespace A174712.P11969839976342418882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A322210 n

end

end A174712.P11969839976342418882

namespace A174712

/-- `Δ[row(n)]*A322210(n)` -/
def P11969839976342418882.Spec : Prop :=
  ∀ n, P11969839976342418882.a n = A174712 n

end A174712

/-! ## A174712.P15372644971088707051

`Δ[A386638(row(n)+row(n))]`
-/

namespace A174712.P15372644971088707051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386638 (SequenceMachineLib.triRow n + SequenceMachineLib.triRow n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174712.P15372644971088707051

namespace A174712

/-- `Δ[A386638(row(n)+row(n))]` -/
def P15372644971088707051.Spec : Prop :=
  ∀ n, P15372644971088707051.a n = A174712 n

end A174712

/-! ## A174712.P8835601429521595533

`Δ[row(n)]*A000041(col(n))`
-/

namespace A174712.P8835601429521595533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A000041 (SequenceMachineLib.triCol n)

end

end A174712.P8835601429521595533

namespace A174712

/-- `Δ[row(n)]*A000041(col(n))` -/
def P8835601429521595533.Spec : Prop :=
  ∀ n, P8835601429521595533.a n = A174712 n

end A174712

/-! ## A174712.P18122194353003515218

`char[∑[n-1]]*A141155(n)`
-/

namespace A174712.P18122194353003515218
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A141155 n

end

end A174712.P18122194353003515218

namespace A174712

/-- `char[∑[n-1]]*A141155(n)` -/
def P18122194353003515218.Spec : Prop :=
  ∀ n, P18122194353003515218.a n = A174712 n

end A174712

/-! ## A174712.P2919363393791411875

`char[∑[n-1]]*A182114(n)`
-/

namespace A174712.P2919363393791411875
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A182114 n

end

end A174712.P2919363393791411875

namespace A174712

/-- `char[∑[n-1]]*A182114(n)` -/
def P2919363393791411875.Spec : Prop :=
  ∀ n, P2919363393791411875.a n = A174712 n

end A174712

/-! ## A174712.P14612392186551734141

`char[∑[n-1]]*A284592(n)`
-/

namespace A174712.P14612392186551734141
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A284592 n

end

end A174712.P14612392186551734141

namespace A174712

/-- `char[∑[n-1]]*A284592(n)` -/
def P14612392186551734141.Spec : Prop :=
  ∀ n, P14612392186551734141.a n = A174712 n

end A174712

/-! ## A174712.P15439530932078519643

`∑{d}[1-Δ[col(n)], A133732(#)]`
-/

namespace A174712.P15439530932078519643
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A133732 d

end

end A174712.P15439530932078519643

namespace A174712

/-- `∑{d}[1-Δ[col(n)], A133732(#)]` -/
def P15439530932078519643.Spec : Prop :=
  ∀ n, P15439530932078519643.a n = A174712 n

end A174712

/-! ## A174712.P16611922785259945905

`A023531(n)*A054225(n)`
-/

namespace A174712.P16611922785259945905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A054225 n

end

end A174712.P16611922785259945905

namespace A174712

/-- `A023531(n)*A054225(n)` -/
def P16611922785259945905.Spec : Prop :=
  ∀ n, P16611922785259945905.a n = A174712 n

end A174712

/-! ## A174712.P12842917498220887540

`A023531(n)*A055375(n)`
-/

namespace A174712.P12842917498220887540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A055375 n

end

end A174712.P12842917498220887540

namespace A174712

/-- `A023531(n)*A055375(n)` -/
def P12842917498220887540.Spec : Prop :=
  ∀ n, P12842917498220887540.a n = A174712 n

end A174712

/-! ## A174712.P16242113407779731219

`A023531(n)*A061199(n)`
-/

namespace A174712.P16242113407779731219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A061199 n

end

end A174712.P16242113407779731219

namespace A174712

/-- `A023531(n)*A061199(n)` -/
def P16242113407779731219.Spec : Prop :=
  ∀ n, P16242113407779731219.a n = A174712 n

end A174712

/-! ## A174712.P207764016466400773

`A023531(n)*A079025(n)`
-/

namespace A174712.P207764016466400773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A079025 n

end

end A174712.P207764016466400773

namespace A174712

/-- `A023531(n)*A079025(n)` -/
def P207764016466400773.Spec : Prop :=
  ∀ n, P207764016466400773.a n = A174712 n

end A174712

/-! ## A174712.P7971598272298961845

`A023531(n)*A124094(n)`
-/

namespace A174712.P7971598272298961845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A124094 n

end

end A174712.P7971598272298961845

namespace A174712

/-- `A023531(n)*A124094(n)` -/
def P7971598272298961845.Spec : Prop :=
  ∀ n, P7971598272298961845.a n = A174712 n

end A174712

/-! ## A174712.P64000258999056479

`A023531(n)*A140207(n)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A174712

/-- `A023531(n)*A140207(n)` -/
def P64000258999056479.Spec : Prop :=
  ∀ n, P64000258999056479.a n = A174712 n

theorem P64000258999056479.correct : P64000258999056479.Spec := by
  intro n
  simp only [A174712]

end A174712

/-! ## A174712.P12439505149262842884

`A061199(n)*A103451(n)`
-/

namespace A174712.P12439505149262842884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061199 n * A103451 n

end

end A174712.P12439505149262842884

namespace A174712

/-- `A061199(n)*A103451(n)` -/
def P12439505149262842884.Spec : Prop :=
  ∀ n, P12439505149262842884.a n = A174712 n

end A174712

/-! ## A174712.P143068571758568476

`A061199(n)*A103452(n)`
-/

namespace A174712.P143068571758568476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061199 n * A103452 n

end

end A174712.P143068571758568476

namespace A174712

/-- `A061199(n)*A103452(n)` -/
def P143068571758568476.Spec : Prop :=
  ∀ n, P143068571758568476.a n = A174712 n

end A174712

/-!
# A174713: Triangle read by rows, A173305 (A000009 shifted down twice) * A174712 (diagonalized variant of A000041).

The programs for A174713, there is no canonical definition to state claims against.
-/

/-! ## A174713.P14435586865703348443

`A000041(n%floor(sqrt(n+1)))*A173305(n)`
-/

namespace A174713.P14435586865703348443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n % Nat.sqrt (n + 1)) * A173305 n

end

end A174713.P14435586865703348443

/-! ## A174713.P9001473581696649176

`A000041(A055087(n))*A173305(n)`
-/

namespace A174713.P9001473581696649176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A055087 n).toNat * A173305 n

end

end A174713.P9001473581696649176

/-! ## A174713.P5680992007961516883

`A113686(n-floor(sqrt(n))+n)`
-/

namespace A174713.P5680992007961516883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113686 ((n : ℤ) - (Nat.sqrt n : ℤ) + (n : ℤ)).toNat

end

end A174713.P5680992007961516883

/-! ## A174713.P2415591060490329243

`filter[A113686(n), A057427(#)]`
-/

namespace A174713.P2415591060490329243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113686 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A057427 (f1 j).toNat = 1) n)

end

end A174713.P2415591060490329243

/-! ## A174713.P2932500452755012271

`A060502(24*A000032(n))`
-/

namespace A174713.P2932500452755012271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (24 * A000032 n).toNat

end

end A174713.P2932500452755012271

/-!
# A174716: Averages of twin prime pairs of the form : sum of two or more consecutive squares.

The programs for A174716, there is no canonical definition to state claims against.
-/

/-! ## A174716.P17594087383562705091

`∩[A000203(A001359(n+1)), A174070(n+1)]`
-/

namespace A174716.P17594087383562705091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A001359 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174716.P17594087383562705091

/-! ## A174716.P16777596083936153117

`∩[A000010(A006512(n+1)), A174070(n+1)]`
-/

namespace A174716.P16777596083936153117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A006512 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174716.P16777596083936153117

/-! ## A174716.P12871892900098937970

`∩[A129297(n+1), A174071(n+1)]`
-/

namespace A174716.P12871892900098937970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129297 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174071 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174716.P12871892900098937970

/-! ## A174716.P17472238026512806910

`∩[A014574(n+1), A174069(n+1)]`
-/

namespace A174716.P17472238026512806910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174069 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174716.P17472238026512806910

/-! ## A174716.P3150218245548440340

`∩[A001359(n+1)+1, A174069(n+1)]`
-/

namespace A174716.P3150218245548440340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174069 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174716.P3150218245548440340

/-!
# A174718: Triangle T(n, k, q) = (1-q^n)*( binomial(n, k) - 1 ) + 1, with q = 2, read by rows.

The programs for A174718, the canonical program `A174718.P11900434341111267060` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174718 has offset 0).

The definition of A174718 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174718.P11900434341111267060

`A008949(n)+A055248(n)-A038208(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A174718

/-- `A008949(n)+A055248(n)-A038208(n)` -/
def P11900434341111267060.Spec : Prop :=
  ∀ n, P11900434341111267060.a n = A174718 n

theorem P11900434341111267060.correct : P11900434341111267060.Spec := by
  intro n
  simp only [A174718]

end A174718

/-! ## A174718.P12034996262304973546

`1-A051204(A157221(n))`
-/

namespace A174718.P12034996262304973546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A051204 (A157221 n).toNat

end

end A174718.P12034996262304973546

namespace A174718

/-- `1-A051204(A157221(n))` -/
def P12034996262304973546.Spec : Prop :=
  ∀ n, P12034996262304973546.a n = A174718 n

end A174718

/-! ## A174718.P16574596033722917883

`2-A108378(A174669(n))`
-/

namespace A174718.P16574596033722917883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A108378 (A174669 n).toNat

end

end A174718.P16574596033722917883

namespace A174718

/-- `2-A108378(A174669(n))` -/
def P16574596033722917883.Spec : Prop :=
  ∀ n, P16574596033722917883.a n = A174718 n

end A174718

/-! ## A174718.P1066088702169026402

`2-A381432(A255494(n))`
-/

namespace A174718.P1066088702169026402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A381432 (A255494 n).toNat

end

end A174718.P1066088702169026402

namespace A174718

/-- `2-A381432(A255494(n))` -/
def P1066088702169026402.Spec : Prop :=
  ∀ n, P1066088702169026402.a n = A174718 n

end A174718

/-! ## A174718.P17925174858848750454

`2-A322791(A383753(n))`
-/

namespace A174718.P17925174858848750454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A322791 (A383753 n).toNat

end

end A174718.P17925174858848750454

namespace A174718

/-- `2-A322791(A383753(n))` -/
def P17925174858848750454.Spec : Prop :=
  ∀ n, P17925174858848750454.a n = A174718 n

end A174718

/-!
# A174719: Triangle T(n, k, q) = (1-q^n)*( binomial(n, k) - 1 ) + 1, with q = 3, read by rows.

The programs for A174719, the canonical program `A174719.P14076238822067918350` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174719 has offset 0).

The definition of A174719 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8445 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174719.P14076238822067918350

`A007318(n)+A098355(n)-A038221(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174719

/-- `A007318(n)+A098355(n)-A038221(n)` -/
def P14076238822067918350.Spec : Prop :=
  ∀ n, P14076238822067918350.a n = A174719 n

theorem P14076238822067918350.correct : P14076238822067918350.Spec := by
  intro n
  simp only [A174719]

end A174719

/-! ## A174719.P8212740252306353498

`1-A159786(A173043(n))`
-/

namespace A174719.P8212740252306353498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A159786 (A173043 n).toNat

end

end A174719.P8212740252306353498

namespace A174719

/-- `1-A159786(A173043(n))` -/
def P8212740252306353498.Spec : Prop :=
  ∀ n, P8212740252306353498.a n = A174719 n

end A174719

/-! ## A174719.P879707384175019177

`A028326(n)-A125129(A086645(n))`
-/

namespace A174719.P879707384175019177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - A125129 (A086645 n).toNat

end

end A174719.P879707384175019177

namespace A174719

/-- `A028326(n)-A125129(A086645(n))` -/
def P879707384175019177.Spec : Prop :=
  ∀ n, P879707384175019177.a n = A174719 n

end A174719

/-! ## A174719.P10319568405302134822

`A176225(n)-A160124(A154983(n))`
-/

namespace A174719.P10319568405302134822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176225 n - A160124 (A154983 n).toNat

end

end A174719.P10319568405302134822

namespace A174719

/-- `A176225(n)-A160124(A154983(n))` -/
def P10319568405302134822.Spec : Prop :=
  ∀ n, P10319568405302134822.a n = A174719 n

end A174719

/-! ## A174719.P9039594390594705095

`A244363(A167040(n))-A157149(n)`
-/

namespace A174719.P9039594390594705095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244363 (A167040 n).toNat - A157149 n

end

end A174719.P9039594390594705095

namespace A174719

/-- `A244363(A167040(n))-A157149(n)` -/
def P9039594390594705095.Spec : Prop :=
  ∀ n, P9039594390594705095.a n = A174719 n

end A174719

/-!
# A174720: Triangle T(n, k, q) = (1-q^n)*( binomial(n, k) - 1 ) + 1, with q = 4, read by rows.

The programs for A174720, there is no canonical definition to state claims against.
-/

/-! ## A174720.P12039575694596924120

`A348309(A147409(3*n+1)%A122797(3*(n+1)))`
-/

namespace A174720.P12039575694596924120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348309 (Int.tmod (A147409 (3 * n + 1)) (A122797 (3 * (n + 1)))).toNat

end

end A174720.P12039575694596924120

/-! ## A174720.P5474891044094150848

`2-A320904(A082170(n))`
-/

namespace A174720.P5474891044094150848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A320904 (A082170 n).toNat

end

end A174720.P5474891044094150848

/-! ## A174720.P14369510195116952807

`1-A165012(A122542(n)^n)`
-/

namespace A174720.P14369510195116952807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A165012 (A122542 n ^ n).toNat

end

end A174720.P14369510195116952807

/-!
# A174722: Slowest increasing sequence of odd primes such that the partial sums of the sequence from the second on are perfect powers.

The programs for A174722, there is no canonical definition to state claims against.
-/

/-! ## A174722.P6051350472011908430

`A168323(∑[∑[n²]]+1)`
-/

namespace A174722.P6051350472011908430
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168323 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A174722.P6051350472011908430

/-!
# A174723: a(n) = n*(4*n^2 - 3*n + 5)/6.

The programs for A174723, the canonical program `A174723.P2806079014507555104` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174723 has offset 1).

The definition of A174723 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(4*(n+1)²-3*(n+1)+5)/6` (program `A174723.P3091141416502453179`, by `A174723.P3091141416502453179.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174723.P3091141416502453179

`(n+1)*(4*(n+1)²-3*(n+1)+5)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A174723.P3091141416502453179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((4 * (n + 1) ^ 2 : ℤ) - (3 * (n + 1) : ℤ) + 5) : ℚ) / 6

end

end A174723.P3091141416502453179

namespace A174723

/-- `(n+1)*(4*(n+1)²-3*(n+1)+5)/6` -/
def P3091141416502453179.Spec : Prop :=
  ∀ n, P3091141416502453179.a n = (A174723 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3091141416502453179.correct : P3091141416502453179.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A174723, Nat.add_sub_cancel, A174723.P3091141416502453179.a, A174723.P2806079014507555104.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A174723, Nat.add_sub_cancel, A174723.P3091141416502453179.a, A174723.P2806079014507555104.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A174723

/-! ## A174723.P2806079014507555104

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=5, a(2)=16, a(3)=38`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174723

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P2806079014507555104.Spec : Prop :=
  ∀ n, P2806079014507555104.a n = A174723 (n + 1)

theorem P2806079014507555104.correct : P2806079014507555104.Spec := by
  intro n
  simp only [A174723, Nat.add_sub_cancel]

end A174723

/-! ## A174723.P9831392968588344214

`A022554((n+1)²)`
-/

namespace A174723.P9831392968588344214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022554 ((n + 1) ^ 2)

end

end A174723.P9831392968588344214

namespace A174723

/-- `A022554((n+1)²)` -/
def P9831392968588344214.Spec : Prop :=
  ∀ n, P9831392968588344214.a n = A174723 (n + 1)

end A174723

/-! ## A174723.P13929501498448594973

`∑[1+C(Δ[n²], 2)]`
-/

namespace A174723.P13929501498448594973
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.choose ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174723.P13929501498448594973

namespace A174723

/-- `∑[1+C(Δ[n²], 2)]` -/
def P13929501498448594973.Spec : Prop :=
  ∀ n, (P13929501498448594973.a n : ℤ) = A174723 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13929501498448594973.correct : P13929501498448594973.Spec := by
  sequence_tactic Tactics.offset_window_closers [A174723] [A174723.P13929501498448594973.f2, A174723.P13929501498448594973.f1, A174723.P13929501498448594973.a, A174723.P2806079014507555104.a] []

end A174723

/-! ## A174723.P10088278939759361555

`∑[∑[record[1+lcm(2, n)]]]`
-/

namespace A174723.P10088278939759361555
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.lcm 2 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174723.P10088278939759361555

namespace A174723

/-- `∑[∑[record[1+lcm(2, n)]]]` -/
def P10088278939759361555.Spec : Prop :=
  ∀ n, (P10088278939759361555.a n : ℤ) = A174723 (n + 1)

end A174723

/-! ## A174723.P2561003124194640991

`∑[∑[a(n-1)+4]]` with `a(0)=1, a(1)=3`
-/

namespace A174723.P2561003124194640991
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174723.P2561003124194640991

namespace A174723

/-- `∑[∑[a(n-1)+4]]` -/
def P2561003124194640991.Spec : Prop :=
  ∀ n, (P2561003124194640991.a n : ℤ) = A174723 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2561003124194640991.correct : P2561003124194640991.Spec := by
  sequence_tactic Tactics.keepers_merged [A174723] [A174723.P2561003124194640991.f2, A174723.P2561003124194640991.f1, A174723.P2561003124194640991.a, A174723.P2806079014507555104.a] []

end A174723

/-! ## A174723.P14079896491891736176

`C(n+3, 3)+n*∑[n]`
-/

namespace A174723.P14079896491891736176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 3 + n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A174723.P14079896491891736176

namespace A174723

/-- `C(n+3, 3)+n*∑[n]` -/
def P14079896491891736176.Spec : Prop :=
  ∀ n, (P14079896491891736176.a n : ℤ) = A174723 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14079896491891736176.correct : P14079896491891736176.Spec := by
  sequence_tactic Tactics.offset_window_closers [A174723] [A174723.P14079896491891736176.f1, A174723.P14079896491891736176.a, A174723.P2806079014507555104.a] []

end A174723

/-! ## A174723.P6379462461426081762

`∑[n*Δ[n²]]-xor(n, -1)`
-/

namespace A174723.P6379462461426081762
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - Int.xor (n : ℤ) (-1)

end

end A174723.P6379462461426081762

namespace A174723

/-- `∑[n*Δ[n²]]-xor(n, -1)` -/
def P6379462461426081762.Spec : Prop :=
  ∀ n, P6379462461426081762.a n = A174723 (n + 1)

end A174723

/-! ## A174723.P5933897034921955904

`∑[∑[ogf((1+x+2x^2)/(1-2x+x^2))]]`
-/

namespace A174723.P5933897034921955904
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174723.P5933897034921955904

namespace A174723

/-- `∑[∑[ogf((1+x+2x^2)/(1-2x+x^2))]]` -/
def P5933897034921955904.Spec : Prop :=
  ∀ n, P5933897034921955904.a n = A174723 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5933897034921955904.correct : P5933897034921955904.Spec := by
  sequence_tactic Tactics.keepers_merged [A174723] [A174723.P5933897034921955904.f2, A174723.P5933897034921955904.f1, A174723.P5933897034921955904.a, A174723.P2806079014507555104.a] []

end A174723

/-! ## A174723.P12293757943739667003

`ogf((1+x+2x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A174723.P12293757943739667003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2] [1, -4, 6, -4, 1] n

end

end A174723.P12293757943739667003

namespace A174723

/-- `ogf((1+x+2x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P12293757943739667003.Spec : Prop :=
  ∀ n, P12293757943739667003.a n = A174723 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12293757943739667003.correct : P12293757943739667003.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174723, Nat.add_sub_cancel, A174723.P12293757943739667003.a, A174723.P2806079014507555104.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174723

/-! ## A174723.P16033620034694041977

`∑[2-∑[a(n-1)-4]]` with `a(0)=1`
-/

namespace A174723.P16033620034694041977
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174723.P16033620034694041977

namespace A174723

/-- `∑[2-∑[a(n-1)-4]]` -/
def P16033620034694041977.Spec : Prop :=
  ∀ n, P16033620034694041977.a n = A174723 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16033620034694041977.correct : P16033620034694041977.Spec := by
  sequence_tactic Tactics.keepers_merged [A174723] [A174723.P16033620034694041977.f2, A174723.P16033620034694041977.f1, A174723.P16033620034694041977.a, A174723.P2806079014507555104.a] []

end A174723

/-! ## A174723.P4201096644042268016

`∑[C(n+1+n, 2)]+n+1`
-/

namespace A174723.P4201096644042268016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1 + n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A174723.P4201096644042268016

namespace A174723

/-- `∑[C(n+1+n, 2)]+n+1` -/
def P4201096644042268016.Spec : Prop :=
  ∀ n, (P4201096644042268016.a n : ℤ) = A174723 (n + 1)

end A174723

/-! ## A174723.P12312783955696849656

`∑[n*or(1, 2*n)]+n+1`
-/

namespace A174723.P12312783955696849656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.lor 1 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A174723.P12312783955696849656

namespace A174723

/-- `∑[n*or(1, 2*n)]+n+1` -/
def P12312783955696849656.Spec : Prop :=
  ∀ n, (P12312783955696849656.a n : ℤ) = A174723 (n + 1)

end A174723

/-! ## A174723.P9317525483376977669

`∑[n*xor(1, 2*n)]+n+1`
-/

namespace A174723.P9317525483376977669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.xor 1 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A174723.P9317525483376977669

namespace A174723

/-- `∑[n*xor(1, 2*n)]+n+1` -/
def P9317525483376977669.Spec : Prop :=
  ∀ n, (P9317525483376977669.a n : ℤ) = A174723 (n + 1)

end A174723

/-! ## A174723.P6323551329335758957

`∑[lcm(2*n+1, 2*n)+2]/2`
-/

namespace A174723.P6323551329335758957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n + 1) (2 * n) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A174723.P6323551329335758957

namespace A174723

/-- `∑[lcm(2*n+1, 2*n)+2]/2` -/
def P6323551329335758957.Spec : Prop :=
  ∀ n, P6323551329335758957.a n = (A174723 (n + 1) : ℚ)

end A174723

/-! ## A174723.P8580651271636960761

`2*n²+a(n-1)+n+1` with `a(0)=1`
-/

namespace A174723.P8580651271636960761
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * n ^ 2 + (a (n - 1) + (n + 1))

end

end A174723.P8580651271636960761

namespace A174723

/-- `2*n²+a(n-1)+n+1` -/
def P8580651271636960761.Spec : Prop :=
  ∀ n, (P8580651271636960761.a n : ℤ) = A174723 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8580651271636960761.correct : P8580651271636960761.Spec := by
  sequence_tactic Tactics.keepers_merged [A174723] [A174723.P8580651271636960761.a, A174723.P2806079014507555104.a] []

end A174723

/-! ## A174723.P12736996763276672234

`Δ[(n+1)*C(n+1, 3)]+n+1`
-/

namespace A174723.P12736996763276672234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose (n + 1) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n + 1 : ℤ)

end

end A174723.P12736996763276672234

namespace A174723

/-- `Δ[(n+1)*C(n+1, 3)]+n+1` -/
def P12736996763276672234.Spec : Prop :=
  ∀ n, P12736996763276672234.a n = A174723 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12736996763276672234.correct : P12736996763276672234.Spec := by
  sequence_tactic Tactics.offset_window_closers [A174723] [A174723.P12736996763276672234.f1, A174723.P12736996763276672234.a, A174723.P2806079014507555104.a] []

end A174723

/-! ## A174723.P9385909430802001614

`∑[2*(n%(n+1))²]+∑[n+1]`
-/

namespace A174723.P9385909430802001614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n % (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A174723.P9385909430802001614

namespace A174723

/-- `∑[2*(n%(n+1))²]+∑[n+1]` -/
def P9385909430802001614.Spec : Prop :=
  ∀ n, (P9385909430802001614.a n : ℤ) = A174723 (n + 1)

end A174723

/-! ## A174723.P15311359270369704606

`a(n-1)+n*(2*n+1)+1` with `a(0)=1`
-/

namespace A174723.P15311359270369704606
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + n * (2 * n + 1) + 1

end

end A174723.P15311359270369704606

namespace A174723

/-- `a(n-1)+n*(2*n+1)+1` -/
def P15311359270369704606.Spec : Prop :=
  ∀ n, (P15311359270369704606.a n : ℤ) = A174723 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15311359270369704606.correct : P15311359270369704606.Spec := by
  sequence_tactic Tactics.keepers_merged [A174723] [A174723.P15311359270369704606.a, A174723.P2806079014507555104.a] []

end A174723

/-! ## A174723.P9003425710812650573

`∑[2*n*gcd(n, 2*n)]+∑[n+1]`
-/

namespace A174723.P9003425710812650573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.gcd n (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A174723.P9003425710812650573

namespace A174723

/-- `∑[2*n*gcd(n, 2*n)]+∑[n+1]` -/
def P9003425710812650573.Spec : Prop :=
  ∀ n, (P9003425710812650573.a n : ℤ) = A174723 (n + 1)

end A174723

/-!
# A174724: Sum_{k=1..n} Floor((k + 3*sqrt(k))/k).

The programs for A174724, the canonical program `A174724.P7160909579204843849` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174724 has offset 1).

The definition of A174724 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174724.P7160909579204843849

`ceil(a(n-1)+3/log(a(n-1)))` with `a(0)=4`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174724

/-- `ceil(a(n-1)+3/log(a(n-1)))` -/
def P7160909579204843849.Spec : Prop :=
  ∀ n, P7160909579204843849.a n = A174724 (n + 1)

theorem P7160909579204843849.correct : P7160909579204843849.Spec := by
  intro n
  simp only [A174724, Nat.add_sub_cancel]

end A174724

/-!
# A174725: a(n) = (A074206(n) + A008683(n))/2.

The programs for A174725, there is no canonical definition to state claims against.
-/

/-! ## A174725.P16171726651476028814

`(A074206(n+1)+A008683(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A174725.P16171726651476028814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074206 (n + 1) + A008683 (n + 1) : ℚ) / 2

end

end A174725.P16171726651476028814

/-! ## A174725.P582330061019503731

`∑{d}[n+1, #*A378432((n+1)/#)]`
-/

namespace A174725.P582330061019503731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A378432 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P582330061019503731

/-! ## A174725.P16393368592319736697

`A174726(n+1)+∏{e}[n+1, -floor(1/#)]`
-/

namespace A174725.P16393368592319736697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174726 (n + 1) + ∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋)

end

end A174725.P16393368592319736697

/-! ## A174725.P11051711864424372603

`A002033(n)-A174726(n+1)`
-/

namespace A174725.P11051711864424372603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 n - A174726 (n + 1)

end

end A174725.P11051711864424372603

/-! ## A174725.P12269634855175625004

`Δ[A173382(n)]-A174726(n+1)`
-/

namespace A174725.P12269634855175625004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173382 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A174726 (n + 1)

end

end A174725.P12269634855175625004

/-! ## A174725.P12206812366622609480

`A174726(n+1)+A008683(n+1)`
-/

namespace A174725.P12206812366622609480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174726 (n + 1) + A008683 (n + 1)

end

end A174725.P12206812366622609480

/-! ## A174725.P11302162570828592814

`A074206(n+1)-A174726(n+1)`
-/

namespace A174725.P11302162570828592814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (n + 1) - A174726 (n + 1)

end

end A174725.P11302162570828592814

/-! ## A174725.P7365300657989102519

`(A008683(n+1)+A002033(n))/2`
-/

namespace A174725.P7365300657989102519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (n + 1) + A002033 n : ℚ) / 2

end

end A174725.P7365300657989102519

/-! ## A174725.P5408283086971716980

`floor((A007423(n+1)+A002033(n))/2)`
-/

namespace A174725.P5408283086971716980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007423 (n + 1) + A002033 n : ℚ) / 2⌋

end

end A174725.P5408283086971716980

/-! ## A174725.P4315459073587317957

`(Δ[A173382(n)]+A008683(n+1))/2`
-/

namespace A174725.P4315459073587317957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173382 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + A008683 (n + 1) : ℚ) / 2

end

end A174725.P4315459073587317957

/-! ## A174725.P17348811914242848817

`∑{d}[n+1, A007427(#)*A067824((n+1)/#)]`
-/

namespace A174725.P17348811914242848817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A067824 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P17348811914242848817

/-! ## A174725.P10973854863077737028

`∑{d}[n+1, A007428(#)*A253249((n+1)/#)]`
-/

namespace A174725.P10973854863077737028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007428 d * A253249 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P10973854863077737028

/-! ## A174725.P2590040276255996051

`∑{d}[n+1, A000010(#)*A323910((n+1)/#)]`
-/

namespace A174725.P2590040276255996051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A323910 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P2590040276255996051

/-! ## A174725.P15209818790434097551

`∑{d}[n+1, A007431(#)*A323912((n+1)/#)]`
-/

namespace A174725.P15209818790434097551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A323912 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P15209818790434097551

/-! ## A174725.P18231216087116132267

`∑{d}[n+1, A003972(#)*A346246((n+1)/#)]`
-/

namespace A174725.P18231216087116132267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A003972 d * A346246 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P18231216087116132267

/-! ## A174725.P13911817961747691965

`∑{d}[n+1, A046692(#)*A330575((n+1)/#)]`
-/

namespace A174725.P13911817961747691965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A330575 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P13911817961747691965

/-! ## A174725.P1767264754825571481

`∑{d}[n+1, A087003(#)*A345182((n+1)/#)]`
-/

namespace A174725.P1767264754825571481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087003 d * A345182 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P1767264754825571481

/-! ## A174725.P7669963402503258602

`∑{d}[n+1, A327276(#)*A378223((n+1)/#)]`
-/

namespace A174725.P7669963402503258602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A327276 d * A378223 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P7669963402503258602

/-! ## A174725.P13650714143031291714

`∑{d}[n+1, A359763(#)*A378531((n+1)/#)]`
-/

namespace A174725.P13650714143031291714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A359763 d * A378531 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P13650714143031291714

/-! ## A174725.P10692268036689936391

`∑{d}[n+1, A369453(#)*A378533((n+1)/#)]`
-/

namespace A174725.P10692268036689936391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A369453 d * A378533 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174725.P10692268036689936391

/-!
# A174726: a(n) = (A002033(n-1) - A008683(n))/2.

The programs for A174726, there is no canonical definition to state claims against.
-/

/-! ## A174726.P17368547544525295662

`(A002033(n)-A008683(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A174726.P17368547544525295662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002033 n - A008683 (n + 1) : ℚ) / 2

end

end A174726.P17368547544525295662

/-! ## A174726.P9935205472291905940

`A174725(n+1)-∏{e}[n+1, -floor(1/#)]`
-/

namespace A174726.P9935205472291905940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174725 (n + 1) - ∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋)

end

end A174726.P9935205472291905940

/-! ## A174726.P15086320177889998917

`A002033(n)-A174725(n+1)`
-/

namespace A174726.P15086320177889998917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 n - A174725 (n + 1)

end

end A174726.P15086320177889998917

/-! ## A174726.P4050797916221736036

`Δ[A173382(n)]-A174725(n+1)`
-/

namespace A174726.P4050797916221736036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173382 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A174725 (n + 1)

end

end A174726.P4050797916221736036

/-! ## A174726.P17695889140770469031

`A174725(n+1)-A008683(n+1)`
-/

namespace A174726.P17695889140770469031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174725 (n + 1) - A008683 (n + 1)

end

end A174726.P17695889140770469031

/-! ## A174726.P6669549686933754634

`A074206(1+n)-A174725(n+1)`
-/

namespace A174726.P6669549686933754634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (1 + n) - A174725 (n + 1)

end

end A174726.P6669549686933754634

/-! ## A174726.P3839455078224468238

`(Δ[A173382(n)]-A008683(n+1))/2`
-/

namespace A174726.P3839455078224468238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173382 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A008683 (n + 1) : ℚ) / 2

end

end A174726.P3839455078224468238

/-! ## A174726.P4321030345044745990

`(A074206(n+1)-A008683(n+1))/2`
-/

namespace A174726.P4321030345044745990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074206 (n + 1) - A008683 (n + 1) : ℚ) / 2

end

end A174726.P4321030345044745990

/-! ## A174726.P14216812782551564779

`∑{d}[n+1, A074206(#)*A157658((n+1)/#)]`
-/

namespace A174726.P14216812782551564779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A074206 d * A157658 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174726.P14216812782551564779

/-! ## A174726.P8397005020568891956

`∑{d}[n+1, A046692(#)*A255242((n+1)/#)]`
-/

namespace A174726.P8397005020568891956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A255242 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174726.P8397005020568891956

/-! ## A174726.P1092809192395674677

`∑{d}[n+1, A051953(#)*A323910((n+1)/#)]`
-/

namespace A174726.P1092809192395674677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A051953 d * A323910 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174726.P1092809192395674677

/-! ## A174726.P7125554439031784714

`∑{d}[n+1, A001065(#)*A378432((n+1)/#)]`
-/

namespace A174726.P7125554439031784714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001065 d * A378432 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174726.P7125554439031784714

/-! ## A174726.P11136932969911134164

`∑{d}[n+1, A062790(#)*A323912((n+1)/#)]`
-/

namespace A174726.P11136932969911134164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062790 d * A323912 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174726.P11136932969911134164

/-! ## A174726.P1606682281210159290

`∑{d}[n+1, A002033(#-1)*A157658((n+1)/#)]`
-/

namespace A174726.P1606682281210159290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002033 (d - 1) * A157658 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174726.P1606682281210159290

/-! ## A174726.P4209269181056450238

`∑{d}[n+1, A057427(#-1)*A174725((n+1)/#)]`
-/

namespace A174726.P4209269181056450238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A057427 (d - 1) * A174725 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A174726.P4209269181056450238

/-!
# A174727: a(n) = A091137(n+1)/(n+1).

The programs for A174727, the canonical program `A174727.P14657394569459786489` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174727 has offset 0).

The definition of A174727 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091137, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A174727.P14657394569459786489

`A091137(n+1)/(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A174727

/-- `A091137(n+1)/(n+1)` -/
def P14657394569459786489.Spec : Prop :=
  ∀ n, P14657394569459786489.a n = (A174727 n : ℚ)

end A174727

/-! ## A174727.P14209308456516977879

`(A000142(n+1)+A000142(n))*A363596(n+1)`
-/

namespace A174727.P14209308456516977879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) + A000142 n) * A363596 (n + 1)

end

end A174727.P14209308456516977879

namespace A174727

/-- `(A000142(n+1)+A000142(n))*A363596(n+1)` -/
def P14209308456516977879.Spec : Prop :=
  ∀ n, P14209308456516977879.a n = A174727 n

end A174727

/-! ## A174727.P7521541676786496266

`∏[A027760(n+1)]/(n+1)`
-/

namespace A174727.P7521541676786496266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027760 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A174727.P7521541676786496266

namespace A174727

/-- `∏[A027760(n+1)]/(n+1)` -/
def P7521541676786496266.Spec : Prop :=
  ∀ n, P7521541676786496266.a n = (A174727 n : ℚ)

end A174727

/-! ## A174727.P16587084680660700690

`∏[A141056(n+1)]/(n+1)`
-/

namespace A174727.P16587084680660700690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141056 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A174727.P16587084680660700690

namespace A174727

/-- `∏[A141056(n+1)]/(n+1)` -/
def P16587084680660700690.Spec : Prop :=
  ∀ n, P16587084680660700690.a n = (A174727 n : ℚ)

end A174727

/-! ## A174727.P1462297714992568858

`A165313(A046092(n+2))/(n+1)`
-/

namespace A174727.P1462297714992568858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165313 (A046092 (n + 2)).toNat : ℚ) / (n + 1 : ℚ)

end

end A174727.P1462297714992568858

namespace A174727

/-- `A165313(A046092(n+2))/(n+1)` -/
def P1462297714992568858.Spec : Prop :=
  ∀ n, P1462297714992568858.a n = (A174727 n : ℚ)

end A174727

/-!
# A174728: Triangle read by rows: T(n, m, q) = (1-q^n)*Eulerian(n+1, m) - (1-q^n) + 1, with q = 2.

The programs for A174728, the canonical program `A174728.P15930408949238203694` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174728 has offset 0).

The definition of A174728 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1856 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174728.P15930408949238203694

`A008292(n+1)+A137688(n)-A257609(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A174728

/-- `A008292(n+1)+A137688(n)-A257609(n)` -/
def P15930408949238203694.Spec : Prop :=
  ∀ n, P15930408949238203694.a n = A174728 n

theorem P15930408949238203694.correct : P15930408949238203694.Spec := by
  intro n
  simp only [A174728]

end A174728

/-! ## A174728.P11467789043575567406

`A137688(n)+(A176204(n)+3)/4-A257609(n)`
-/

namespace A174728.P11467789043575567406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137688 n : ℚ) + ((A176204 n + 3 : ℚ) / 4 - (A257609 n : ℚ))

end

end A174728.P11467789043575567406

namespace A174728

/-- `A137688(n)+(A176204(n)+3)/4-A257609(n)` -/
def P11467789043575567406.Spec : Prop :=
  ∀ n, P11467789043575567406.a n = (A174728 n : ℚ)

end A174728

/-! ## A174728.P7049570972675054074

`A137688(n)+(A141690(n)+A007318(n))/2-A257609(n)`
-/

namespace A174728.P7049570972675054074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137688 n : ℚ) + ((A141690 n + A007318 n : ℚ) / 2 - (A257609 n : ℚ))

end

end A174728.P7049570972675054074

namespace A174728

/-- `A137688(n)+(A141690(n)+A007318(n))/2-A257609(n)` -/
def P7049570972675054074.Spec : Prop :=
  ∀ n, P7049570972675054074.a n = (A174728 n : ℚ)

end A174728

/-! ## A174728.P4288284355570276989

`2*A141689(n+1)-A007318(n)+A137688(n)-A257609(n)`
-/

namespace A174728.P4288284355570276989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A141689 (n + 1) - A007318 n + (A137688 n - A257609 n)

end

end A174728.P4288284355570276989

namespace A174728

/-- `2*A141689(n+1)-A007318(n)+A137688(n)-A257609(n)` -/
def P4288284355570276989.Spec : Prop :=
  ∀ n, P4288284355570276989.a n = A174728 n

end A174728

/-! ## A174728.P11890262964576238472

`2*A141686(n+1)/A028326(n)+A137688(n)-A257609(n)`
-/

namespace A174728.P11890262964576238472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A141686 (n + 1) : ℚ) / (A028326 n : ℚ)) + (A137688 n - A257609 n : ℚ)

end

end A174728.P11890262964576238472

namespace A174728

/-- `2*A141686(n+1)/A028326(n)+A137688(n)-A257609(n)` -/
def P11890262964576238472.Spec : Prop :=
  ∀ n, P11890262964576238472.a n = (A174728 n : ℚ)

end A174728

/-! ## A174728.P3726174961411026325

`2*A154337(n)-A154336(n)+A137688(n)-A257609(n)`
-/

namespace A174728.P3726174961411026325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A154337 n - A154336 n + (A137688 n - A257609 n)

end

end A174728.P3726174961411026325

namespace A174728

/-- `2*A154337(n)-A154336(n)+A137688(n)-A257609(n)` -/
def P3726174961411026325.Spec : Prop :=
  ∀ n, P3726174961411026325.a n = A174728 n

end A174728

/-!
# A174729: Triangle read by rows: T(n,k) = (1-3^n) * Eulerian(n + 1, k) + 3^n.

The programs for A174729, the canonical program `A174729.P18166809818067086518` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174729 has offset 0).

The definition of A174729 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1564 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174729.P18166809818067086518

`A008292(n+1)+A098355(n)-A257620(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174729

/-- `A008292(n+1)+A098355(n)-A257620(n)` -/
def P18166809818067086518.Spec : Prop :=
  ∀ n, P18166809818067086518.a n = A174729 n

theorem P18166809818067086518.correct : P18166809818067086518.Spec := by
  intro n
  simp only [A174729]

end A174729

/-! ## A174729.P9659224991659114297

`A089438(A131061(n))-A047387(A027935(n)^n)`
-/

namespace A174729.P9659224991659114297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089438 (A131061 n).toNat - A047387 (A027935 n ^ n).toNat

end

end A174729.P9659224991659114297

namespace A174729

/-- `A089438(A131061(n))-A047387(A027935(n)^n)` -/
def P9659224991659114297.Spec : Prop :=
  ∀ n, P9659224991659114297.a n = A174729 n

end A174729

/-! ## A174729.P15436605346848844148

`A089438(A210651(n+1))-A047387(A027935(n)^n)`
-/

namespace A174729.P15436605346848844148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089438 (A210651 (n + 1)).toNat - A047387 (A027935 n ^ n).toNat

end

end A174729.P15436605346848844148

namespace A174729

/-- `A089438(A210651(n+1))-A047387(A027935(n)^n)` -/
def P15436605346848844148.Spec : Prop :=
  ∀ n, P15436605346848844148.a n = A174729 n

end A174729

/-!
# A174730: Triangle read by rows: T(n,k) = (1-4^n) * Eulerian(n + 1, m) + 4^n.

The programs for A174730, there is no canonical definition to state claims against.
-/

/-! ## A174730.P2906655544873778204

`2-A143362(A238550(2*n+5))`
-/

namespace A174730.P2906655544873778204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A143362 (A238550 (2 * n + 5)).toNat

end

end A174730.P2906655544873778204

/-! ## A174730.P15865359740654012058

`A168050(A107231(n)*A271141(n+1))`
-/

namespace A174730.P15865359740654012058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168050 (A107231 n * A271141 (n + 1)).toNat

end

end A174730.P15865359740654012058

/-!
# A174731: Triangle T(n, k, q) = (1-q^n)*(1/k)*binomial(n-1, k-1)*binomial(n, k-1) - (1-q^n) + 1, for q = 2, read by rows.

The programs for A174731, there is no canonical definition to state claims against.
-/

/-! ## A174731.P14142959837747083358

`A378829(A144463(n)%A378834(n+5))`
-/

namespace A174731.P14142959837747083358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378829 (Int.tmod (A144463 n) (A378834 (n + 5))).toNat

end

end A174731.P14142959837747083358

/-!
# A174732: Triangle T(n, k, q) = (1-q^n)*(1/k)*binomial(n-1, k-1)*binomial(n, k-1) - (1-q^n) + 1, for q = 3, read by rows.

The programs for A174732, there is no canonical definition to state claims against.
-/

/-! ## A174732.P2460111698097062640

`A174719(comp[∑[n]]^A174699(n))`
-/

namespace A174732.P2460111698097062640
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174719 (SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) ^ (A174699 n : ℤ))).toNat

end

end A174732.P2460111698097062640

/-!
# A174733: Triangle T(n, k, q) = (1-q^n)*(1/k)*binomial(n-1, k-1)*binomial(n, k-1) - (1-q^n) + 1, for q = 4, read by rows.

The programs for A174733, there is no canonical definition to state claims against.
-/

/-! ## A174733.P15418532934834986077

`A174720(comp[∑[n]]^A174699(n))`
-/

namespace A174733.P15418532934834986077
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174720 (SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) ^ (A174699 n : ℤ))).toNat

end

end A174733.P15418532934834986077

/-!
# A174734: Prime numbers n such that 2n-1 and 3n-2 are prime.

The programs for A174734, there is no canonical definition to state claims against.
-/

/-! ## A174734.P15335807331786828026

`ceil(A137702(1+n)/2)`
-/

namespace A174734.P15335807331786828026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A137702 (1 + n) : ℚ) / 2⌉

end

end A174734.P15335807331786828026

/-! ## A174734.P4446684091488263865

`round(A137702(n+1)/2)`
-/

namespace A174734.P4446684091488263865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A137702 (n + 1) : ℚ) / 2)

end

end A174734.P4446684091488263865

/-! ## A174734.P13464818448784251750

`1+2*A124408(n+1)`
-/

namespace A174734.P13464818448784251750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A124408 (n + 1)

end

end A174734.P13464818448784251750

/-! ## A174734.P2450567911362182792

`2*A105652(n+1)+3`
-/

namespace A174734.P2450567911362182792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A105652 (n + 1) + 3

end

end A174734.P2450567911362182792

/-! ## A174734.P15600081835057470043

`p?[A130800(n+1)+1]`
-/

namespace A174734.P15600081835057470043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130800 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174734.P15600081835057470043

/-! ## A174734.P15733325627944797440

`p?[2*A255607(n+1)+1]`
-/

namespace A174734.P15733325627944797440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A255607 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174734.P15733325627944797440

/-! ## A174734.P13799995114976158998

`∩[A005382(n+1), A088878(n+1)]`
-/

namespace A174734.P13799995114976158998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P13799995114976158998

/-! ## A174734.P18420884612078427446

`∩[A088878(n+1), A174568(n+1)]`
-/

namespace A174734.P18420884612078427446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174568 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P18420884612078427446

/-! ## A174734.P18163561323740373718

`∩[A088878(n+1), A265394(n+1)]`
-/

namespace A174734.P18163561323740373718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P18163561323740373718

/-! ## A174734.P9127891470651771189

`∩[A088878(n+1), A384020(n+1)]`
-/

namespace A174734.P9127891470651771189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P9127891470651771189

/-! ## A174734.P2909169853854062576

`∩[A068080(n+1), A088878(n+1)]`
-/

namespace A174734.P2909169853854062576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068080 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P2909169853854062576

/-! ## A174734.P8532055154645551172

`∩[A088878(n+1), A119681(n+1)]`
-/

namespace A174734.P8532055154645551172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P8532055154645551172

/-! ## A174734.P11568991664049017439

`A151800(2*A124408(n+1))`
-/

namespace A174734.P11568991664049017439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (2 * A124408 (n + 1)).toNat

end

end A174734.P11568991664049017439

/-! ## A174734.P7688907087481440830

`∩[A088878(n+1), A390099(n+1)]`
-/

namespace A174734.P7688907087481440830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P7688907087481440830

/-! ## A174734.P15139424679262457248

`∩[A005382(n+1), A153183(n+1)]`
-/

namespace A174734.P15139424679262457248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P15139424679262457248

/-! ## A174734.P17228518699673474398

`∩[A006254(n+1), A088878(n+1)]`
-/

namespace A174734.P17228518699673474398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P17228518699673474398

/-! ## A174734.P9189306107439710101

`∩[A088878(n+1), A111333(n+1)]`
-/

namespace A174734.P9189306107439710101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174734.P9189306107439710101

/-!
# A174736: Number of nodes with index 2^2k in a dyadic tree build alternatively with the schema "l" between the index 2^2k and 2^(2k+1) - 1, and the schema "^" between the index 2^(2k+1) and 2^(2k+2) - 1.

The programs for A174736, there is no canonical definition to state claims against.
-/

/-! ## A174736.P4905413947562180621

`a(n-1)^4/2` with `a(0)=2`
-/

namespace A174736.P4905413947562180621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) ^ 4 / 2

end

end A174736.P4905413947562180621

/-!
# A174737: a(n) = a(n-1) - a(n-2), with a(0)=2, a(1)=-1.

The programs for A174737, the canonical program `A174737.P419421080705292389` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174737 has offset 0).

The definition of A174737 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)-a(n-2)` (program `A174737.P419421080705292389`, by `A174737.P419421080705292389.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174737.P10801447311419161133

`ogf((2-3x)/(1-x+x^2))`
-/

namespace A174737.P10801447311419161133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3] [1, -1, 1] n

end

end A174737.P10801447311419161133

namespace A174737

/-- `ogf((2-3x)/(1-x+x^2))` -/
def P10801447311419161133.Spec : Prop :=
  ∀ n, P10801447311419161133.a n = A174737 n

/-- Found by the tactic `generating_function`. -/
theorem P10801447311419161133.correct : P10801447311419161133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174737, Nat.add_sub_cancel, A174737.P10801447311419161133.a, A174737.P419421080705292389.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174737

/-! ## A174737.P419421080705292389

`a(n-1)-a(n-2)` with `a(0)=2, a(1)=-1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174737

/-- `a(n-1)-a(n-2)` -/
def P419421080705292389.Spec : Prop :=
  ∀ n, P419421080705292389.a n = A174737 n

theorem P419421080705292389.correct : P419421080705292389.Spec := by
  intro n
  simp only [A174737]

end A174737

/-!
# A174738: Partial sums of floor(n/7).

The programs for A174738, the canonical program `A174738.P8190775946377608443` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174738 has offset 0).

The definition of A174738 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174738.P8190775946377608443

`round(n*(n-5)/14)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174738

/-- `round(n*(n-5)/14)` -/
def P8190775946377608443.Spec : Prop :=
  ∀ n, P8190775946377608443.a n = A174738 n

theorem P8190775946377608443.correct : P8190775946377608443.Spec := by
  intro n
  simp only [A174738]

end A174738

/-! ## A174738.P17700108443191653941

`a(n-7)+n-6` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=0`
-/

namespace A174738.P17700108443191653941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 0, 0] fun n a =>
  a (n - 7) + (n : ℤ) - 6

end

end A174738.P17700108443191653941

namespace A174738

/-- `a(n-7)+n-6` -/
def P17700108443191653941.Spec : Prop :=
  ∀ n, P17700108443191653941.a n = A174738 n

end A174738

/-! ## A174738.P15991255578883212178

`ogf(x^7/(1-2x+x^2-x^7+2x^8-x^9))`
-/

namespace A174738.P15991255578883212178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 0, 1] [1, -2, 1, 0, 0, 0, 0, -1, 2, -1] n

end

end A174738.P15991255578883212178

namespace A174738

/-- `ogf(x^7/(1-2x+x^2-x^7+2x^8-x^9))` -/
def P15991255578883212178.Spec : Prop :=
  ∀ n, P15991255578883212178.a n = A174738 n

end A174738

/-! ## A174738.P8768166544523128517

`∑[floor(and(n, n)/7)]`
-/

namespace A174738.P8768166544523128517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.land n n : ℚ) / 7⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P8768166544523128517

namespace A174738

/-- `∑[floor(and(n, n)/7)]` -/
def P8768166544523128517.Spec : Prop :=
  ∀ n, P8768166544523128517.a n = A174738 n

end A174738

/-! ## A174738.P9422776565426720131

`∑[floor(or(n, n)/7)]`
-/

namespace A174738.P9422776565426720131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor n n : ℚ) / 7⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P9422776565426720131

namespace A174738

/-- `∑[floor(or(n, n)/7)]` -/
def P9422776565426720131.Spec : Prop :=
  ∀ n, P9422776565426720131.a n = A174738 n

end A174738

/-! ## A174738.P58388499574099396

`∑[comp[or(7, n)]]-∑[n]`
-/

namespace A174738.P58388499574099396
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 7 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A174738.P58388499574099396

namespace A174738

/-- `∑[comp[or(7, n)]]-∑[n]` -/
def P58388499574099396.Spec : Prop :=
  ∀ n, P58388499574099396.a n = A174738 n

end A174738

/-! ## A174738.P10708005718815944385

`∑[floor(n/7)%(n+1)]`
-/

namespace A174738.P10708005718815944385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℚ) / 7⌋ (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P10708005718815944385

namespace A174738

/-- `∑[floor(n/7)%(n+1)]` -/
def P10708005718815944385.Spec : Prop :=
  ∀ n, P10708005718815944385.a n = A174738 n

end A174738

/-! ## A174738.P290546493495701020

`floor(a(n-1)+n/7)` with `a(0)=0`
-/

namespace A174738.P290546493495701020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n : ℚ) / 7⌋

end

end A174738.P290546493495701020

namespace A174738

/-- `floor(a(n-1)+n/7)` -/
def P290546493495701020.Spec : Prop :=
  ∀ n, P290546493495701020.a n = A174738 n

end A174738

/-! ## A174738.P4364552782121019902

`∑[lt[val(n+1, 2), 3]-n]`
-/

namespace A174738.P4364552782121019902
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j < f3 j) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P4364552782121019902

namespace A174738

/-- `∑[lt[val(n+1, 2), 3]-n]` -/
def P4364552782121019902.Spec : Prop :=
  ∀ n, P4364552782121019902.a n = A174738 n

end A174738

/-! ## A174738.P7754864944612734349

`∑[comp[8*n]-C(n+1, n)]`
-/

namespace A174738.P7754864944612734349
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (Nat.choose (n + 1) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P7754864944612734349

namespace A174738

/-- `∑[comp[8*n]-C(n+1, n)]` -/
def P7754864944612734349.Spec : Prop :=
  ∀ n, P7754864944612734349.a n = A174738 n

end A174738

/-! ## A174738.P6696425523363188018

`a(n-1)-floor((6-n)/7)` with `a(0)=0`
-/

namespace A174738.P6696425523363188018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - ⌊(6 - (n : ℤ) : ℚ) / 7⌋

end

end A174738.P6696425523363188018

namespace A174738

/-- `a(n-1)-floor((6-n)/7)` -/
def P6696425523363188018.Spec : Prop :=
  ∀ n, P6696425523363188018.a n = A174738 n

end A174738

/-! ## A174738.P1163892801554093871

`n-6+a(n-7)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=0`
-/

namespace A174738.P1163892801554093871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 0, 0] fun n a =>
  (n : ℤ) - 6 + a (n - 7)

end

end A174738.P1163892801554093871

namespace A174738

/-- `n-6+a(n-7)` -/
def P1163892801554093871.Spec : Prop :=
  ∀ n, P1163892801554093871.a n = A174738 n

end A174738

/-! ## A174738.P1131153855846549473

`∑[A132270(n+1)]`
-/

namespace A174738.P1131153855846549473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132270 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P1131153855846549473

namespace A174738

/-- `∑[A132270(n+1)]` -/
def P1131153855846549473.Spec : Prop :=
  ∀ n, P1131153855846549473.a n = A174738 n

end A174738

/-! ## A174738.P5232355010646014498

`∑[n-A145569(n)]`
-/

namespace A174738.P5232355010646014498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A145569 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P5232355010646014498

namespace A174738

/-- `∑[n-A145569(n)]` -/
def P5232355010646014498.Spec : Prop :=
  ∀ n, P5232355010646014498.a n = A174738 n

end A174738

/-! ## A174738.P14010426373817121670

`A008725(n)-(n+1)`
-/

namespace A174738.P14010426373817121670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008725 n - (n + 1 : ℤ)

end

end A174738.P14010426373817121670

namespace A174738

/-- `A008725(n)-(n+1)` -/
def P14010426373817121670.Spec : Prop :=
  ∀ n, P14010426373817121670.a n = A174738 n

end A174738

/-! ## A174738.P4261538665770568456

`∑[A004777(n+1)-n]`
-/

namespace A174738.P4261538665770568456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004777 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P4261538665770568456

namespace A174738

/-- `∑[A004777(n+1)-n]` -/
def P4261538665770568456.Spec : Prop :=
  ∀ n, P4261538665770568456.a n = A174738 n

end A174738

/-! ## A174738.P18279789935188434774

`(A008814(n)-(n+1))/2`
-/

namespace A174738.P18279789935188434774
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008814 n - (n + 1 : ℤ) : ℚ) / 2

end

end A174738.P18279789935188434774

namespace A174738

/-- `(A008814(n)-(n+1))/2` -/
def P18279789935188434774.Spec : Prop :=
  ∀ n, P18279789935188434774.a n = (A174738 n : ℚ)

end A174738

/-! ## A174738.P15828477429953209650

`A011867((2*n)%(n+2))`
-/

namespace A174738.P15828477429953209650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011867 (2 * n % (n + 2))

end

end A174738.P15828477429953209650

namespace A174738

/-- `A011867((2*n)%(n+2))` -/
def P15828477429953209650.Spec : Prop :=
  ∀ n, P15828477429953209650.a n = A174738 n

end A174738

/-! ## A174738.P6677457206247784684

`∑[A047592(n+1)-(n+1)]`
-/

namespace A174738.P6677457206247784684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047592 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174738.P6677457206247784684

namespace A174738

/-- `∑[A047592(n+1)-(n+1)]` -/
def P6677457206247784684.Spec : Prop :=
  ∀ n, P6677457206247784684.a n = A174738 n

end A174738

/-! ## A174738.P8423783836054049295

`abs(∑[n-comp[A004277(4*n)]+1]-1)`
-/

namespace A174738.P8423783836054049295
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (4 * n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j - 1|

end

end A174738.P8423783836054049295

namespace A174738

/-- `abs(∑[n-comp[A004277(4*n)]+1]-1)` -/
def P8423783836054049295.Spec : Prop :=
  ∀ n, P8423783836054049295.a n = A174738 n

end A174738

/-!
# A174739: Triangle read by rows, a partition number generator; A145006 * the diagonalized variant of A000041, (A174712).

The programs for A174739, there is no canonical definition to state claims against.
-/

/-! ## A174739.P4945598740387050008

`A145007(A007401(1+n))`
-/

namespace A174739.P4945598740387050008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145007 (A007401 (1 + n)).toNat

end

end A174739.P4945598740387050008

/-! ## A174739.P17455222086219673459

`A128541(n)-A347579(A242784(3*n+2))`
-/

namespace A174739.P17455222086219673459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128541 n - A347579 (A242784 (3 * n + 2)).toNat

end

end A174739.P17455222086219673459

/-! ## A174739.P10085202522468244026

`A128541(n)-A122841(A000205(n))`
-/

namespace A174739.P10085202522468244026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128541 n - A122841 (A000205 n).toNat

end

end A174739.P10085202522468244026

/-! ## A174739.P16197679400291980642

`A128541(n)-A045698(A215067(n))`
-/

namespace A174739.P16197679400291980642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128541 n - A045698 (A215067 n).toNat

end

end A174739.P16197679400291980642

/-!
# A174740: Triangle read by rows, A027293 * an infinite lower triangular matrix with A147843 as the diagonal and the rest zeros.

The programs for A174740, the canonical program `A174740.P12413480218492537827` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174740 has offset 1).

The definition of A174740 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A027293, A147843, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A174740.P12413480218492537827

`A147843(col(n)+1)*A027293(C(row(n)+1, 2)+col(n)+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A174740

/-- `A147843(col(n)+1)*A027293(C(row(n)+1, 2)+col(n)+1)` -/
def P12413480218492537827.Spec : Prop :=
  ∀ n, P12413480218492537827.a n = A174740 (n + 1)

theorem P12413480218492537827.correct : P12413480218492537827.Spec := by
  intro n
  simp only [A174740, Nat.add_sub_cancel]

end A174740

/-!
# A174741: a(n) = smallest m > 0 such that there are no primes between p*m and p*(m+1) inclusive where p is the n-th prime.

The programs for A174741, there is no canonical definition to state claims against.
-/

/-! ## A174741.P13159047704067395343

`A110835(p?[comp[n²]])`
-/

namespace A174741.P13159047704067395343
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110835 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A174741.P13159047704067395343

/-! ## A174741.P14629236270799046399

`A088445(A088448(A008578(n+2)))`
-/

namespace A174741.P14629236270799046399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088445 (A088448 (A008578 (n + 2)).toNat).toNat

end

end A174741.P14629236270799046399

/-!
# A174742: Smallest of three consecutive primes whose sum is not a prime.

The programs for A174742, there is no canonical definition to state claims against.
-/

/-! ## A174742.P528245591809543408

`A001748(comp[A072225(n+1)-1]+1)/3`
-/

namespace A174742.P528245591809543408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072225 (n + 1) - 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) : ℚ) / 3

end

end A174742.P528245591809543408

/-! ## A174742.P13833207300396868176

`A000040(A260907(n+1))`
-/

namespace A174742.P13833207300396868176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A260907 (n + 1)).toNat

end

end A174742.P13833207300396868176

/-! ## A174742.P1374132706275228574

`A006093(comp[A072225(n+1)-1]+1)+1`
-/

namespace A174742.P1374132706275228574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072225 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) + 1

end

end A174742.P1374132706275228574

/-! ## A174742.P13403429996209676486

`A008864(comp[A072225(n+1)-1]+1)-1`
-/

namespace A174742.P13403429996209676486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072225 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) - 1

end

end A174742.P13403429996209676486

/-! ## A174742.P16958929357674881523

`∑{d}[comp[A072225(n+1)-1]+1, A007444(#)]`
-/

namespace A174742.P16958929357674881523
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072225 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007444 d

end

end A174742.P16958929357674881523

/-! ## A174742.P8058518093537298416

`A008578(A260907(n+1)+1)`
-/

namespace A174742.P8058518093537298416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A260907 (n + 1) + 1).toNat

end

end A174742.P8058518093537298416

/-! ## A174742.P10963410618985669855

`p?[A010051(A034961(n+1))+A000040(n+1)]`
-/

namespace A174742.P10963410618985669855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A034961 (n + 1)).toNat + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174742.P10963410618985669855

/-! ## A174742.P7032433343254710078

`p?[A010051(A034961(n+1))+A008578(n+2)]`
-/

namespace A174742.P7032433343254710078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A034961 (n + 1)).toNat + A008578 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A174742.P7032433343254710078

/-!
# A174743: Partial sums of A076766.

The programs for A174743, there is no canonical definition to state claims against.
-/

/-! ## A174743.P4626284941978111850

`∑[A076766(n)]`
-/

namespace A174743.P4626284941978111850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174743.P4626284941978111850

/-! ## A174743.P1873334706507792510

`∑[A250003(n)+2^n]`
-/

namespace A174743.P1873334706507792510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250003 n + (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174743.P1873334706507792510

/-! ## A174743.P1734511255006572839

`A076766(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A174743.P1734511255006572839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A076766 n + a (A023443 n).toNat

end

end A174743.P1734511255006572839

/-! ## A174743.P15005340848773265258

`∑[A011782(n+1)+A250003(n)]`
-/

namespace A174743.P15005340848773265258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 1) + A250003 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174743.P15005340848773265258

/-! ## A174743.P4305778538672178033

`a(n-1)-1+A076766(n)+A057427(n)` with `a(0)=1`
-/

namespace A174743.P4305778538672178033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - 1 + (A076766 n + A057427 n)

end

end A174743.P4305778538672178033

/-!
# A174744: (2^p-1)^2 where p is prime.

The programs for A174744, the canonical program `A174744.P1524211561439842019` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174744 has offset 1).

The definition of A174744 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174744.P1524211561439842019

`(2^A000040(n+1)-1)²`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174744

/-- `(2^A000040(n+1)-1)²` -/
def P1524211561439842019.Spec : Prop :=
  ∀ n, P1524211561439842019.a n = (A174744 (n + 1) : ℚ)

end A174744

/-! ## A174744.P17997544758017099457

`(1-2^p?[comp[n²]])²`
-/

namespace A174744.P17997544758017099457
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (2 ^ f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ)) ^ 2

end

end A174744.P17997544758017099457

namespace A174744

/-- `(1-2^p?[comp[n²]])²` -/
def P17997544758017099457.Spec : Prop :=
  ∀ n, P17997544758017099457.a n = A174744 (n + 1)

end A174744

/-! ## A174744.P3290588383299184986

`(1-2^eq[1, ∑{e}[n, #]])²`
-/

namespace A174744.P3290588383299184986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (2 ^ SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ)) ^ 2

end

end A174744.P3290588383299184986

namespace A174744

/-- `(1-2^eq[1, ∑{e}[n, #]])²` -/
def P3290588383299184986.Spec : Prop :=
  ∀ n, P3290588383299184986.a n = A174744 (n + 1)

end A174744

/-! ## A174744.P17052298276217217462

`(2^p?[abs(xor(n, -2))]-1)²`
-/

namespace A174744.P17052298276217217462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ) - 1) ^ 2

end

end A174744.P17052298276217217462

namespace A174744

/-- `(2^p?[abs(xor(n, -2))]-1)²` -/
def P17052298276217217462.Spec : Prop :=
  ∀ n, P17052298276217217462.a n = (A174744 (n + 1) : ℚ)

end A174744

/-! ## A174744.P11577261021960166326

`record[2^∑{p}[n+2, #]-1]²`
-/

namespace A174744.P11577261021960166326
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (∑ p ∈ Nat.primeFactors (f2 n), p) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A174744.P11577261021960166326

namespace A174744

/-- `record[2^∑{p}[n+2, #]-1]²` -/
def P11577261021960166326.Spec : Prop :=
  ∀ n, P11577261021960166326.a n = A174744 (n + 1)

end A174744

/-!
# A174745: y-values in the solution to x^2 - 21*y^2 = 1.

The programs for A174745, the canonical program `A174745.P6142086113825184888` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174745 has offset 1).

The definition of A174745 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174745.P4616551790481724323

`ogf(12x/(1-110x+x^2))`
-/

namespace A174745.P4616551790481724323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12] [1, -110, 1] n

end

end A174745.P4616551790481724323

namespace A174745

/-- `ogf(12x/(1-110x+x^2))` -/
def P4616551790481724323.Spec : Prop :=
  ∀ n, P4616551790481724323.a n = A174745 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4616551790481724323.correct : P4616551790481724323.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174745, Nat.add_sub_cancel, A174745.P4616551790481724323.a, A174745.P6142086113825184888.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174745

/-! ## A174745.P6142086113825184888

`110*a(n-1)-a(n-2)` with `a(0)=0, a(1)=12`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174745

/-- `110*a(n-1)-a(n-2)` -/
def P6142086113825184888.Spec : Prop :=
  ∀ n, P6142086113825184888.a n = A174745 (n + 1)

theorem P6142086113825184888.correct : P6142086113825184888.Spec := by
  intro n
  simp only [A174745, Nat.add_sub_cancel]

end A174745

/-! ## A174745.P4326031460113641380

`A004254(3*n)/2`
-/

namespace A174745.P4326031460113641380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004254 (3 * n) : ℚ) / 2

end

end A174745.P4326031460113641380

namespace A174745

/-- `A004254(3*n)/2` -/
def P4326031460113641380.Spec : Prop :=
  ∀ n, P4326031460113641380.a n = (A174745 (n + 1) : ℚ)

end A174745

/-! ## A174745.P17054298860168916280

`floor(A004254(A008486(n))/2)`
-/

namespace A174745.P17054298860168916280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004254 (A008486 n).toNat : ℚ) / 2⌋

end

end A174745.P17054298860168916280

namespace A174745

/-- `floor(A004254(A008486(n))/2)` -/
def P17054298860168916280.Spec : Prop :=
  ∀ n, P17054298860168916280.a n = A174745 (n + 1)

end A174745

/-! ## A174745.P15148495895314782738

`record[A004254(n)/A099837(n)]`
-/

namespace A174745.P15148495895314782738
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004254 n : ℚ) / (A099837 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174745.P15148495895314782738

namespace A174745

/-- `record[A004254(n)/A099837(n)]` -/
def P15148495895314782738.Spec : Prop :=
  ∀ n, P15148495895314782738.a n = (A174745 (n + 1) : ℚ)

end A174745

/-!
# A174747: x-values in the solution to x^2-37*y^2=1.

The programs for A174747, the canonical program `A174747.P12083664772257631686` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174747 has offset 1).

The definition of A174747 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174747.P14442704480152106819

`ogf((1-73x)/(1-146x+x^2))`
-/

namespace A174747.P14442704480152106819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -73] [1, -146, 1] n

end

end A174747.P14442704480152106819

namespace A174747

/-- `ogf((1-73x)/(1-146x+x^2))` -/
def P14442704480152106819.Spec : Prop :=
  ∀ n, P14442704480152106819.a n = A174747 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14442704480152106819.correct : P14442704480152106819.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174747, Nat.add_sub_cancel, A174747.P14442704480152106819.a, A174747.P12083664772257631686.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174747

/-! ## A174747.P12083664772257631686

`146*a(n-1)-a(n-2)` with `a(0)=1, a(1)=73`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174747

/-- `146*a(n-1)-a(n-2)` -/
def P12083664772257631686.Spec : Prop :=
  ∀ n, P12083664772257631686.a n = A174747 (n + 1)

theorem P12083664772257631686.correct : P12083664772257631686.Spec := by
  intro n
  simp only [A174747, Nat.add_sub_cancel]

end A174747

/-! ## A174747.P5535303472641788822

`A089926(2*n)`
-/

namespace A174747.P5535303472641788822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089926 (2 * n)

end

end A174747.P5535303472641788822

namespace A174747

/-- `A089926(2*n)` -/
def P5535303472641788822.Spec : Prop :=
  ∀ n, P5535303472641788822.a n = A174747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5535303472641788822.correct : P5535303472641788822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174747] [A174747.P5535303472641788822.a, A174747.P12083664772257631686.a] [A089926, A089926.P3021254368068663451.a]

end A174747

/-! ## A174747.P4506664178478892547

`A086928(2*n)/2`
-/

namespace A174747.P4506664178478892547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086928 (2 * n) : ℚ) / 2

end

end A174747.P4506664178478892547

namespace A174747

/-- `A086928(2*n)/2` -/
def P4506664178478892547.Spec : Prop :=
  ∀ n, P4506664178478892547.a n = (A174747 (n + 1) : ℚ)

end A174747

/-! ## A174747.P12645546290813590423

`record[gcd(A035363(n), A041060(n))]`
-/

namespace A174747.P12645546290813590423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035363 n) (A041060 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174747.P12645546290813590423

namespace A174747

/-- `record[gcd(A035363(n), A041060(n))]` -/
def P12645546290813590423.Spec : Prop :=
  ∀ n, (P12645546290813590423.a n : ℤ) = A174747 (n + 1)

end A174747

/-!
# A174748: x-values in the solution to x^2-33*y^2=1.

The programs for A174748, the canonical program `A174748.P7901896401017748335` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174748 has offset 1).

The definition of A174748 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174748.P12675784774999627372

`ogf((1-23x)/(1-46x+x^2))`
-/

namespace A174748.P12675784774999627372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -23] [1, -46, 1] n

end

end A174748.P12675784774999627372

namespace A174748

/-- `ogf((1-23x)/(1-46x+x^2))` -/
def P12675784774999627372.Spec : Prop :=
  ∀ n, P12675784774999627372.a n = A174748 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12675784774999627372.correct : P12675784774999627372.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174748, Nat.add_sub_cancel, A174748.P12675784774999627372.a, A174748.P7901896401017748335.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174748

/-! ## A174748.P7901896401017748335

`46*a(n-1)-a(n-2)` with `a(0)=1, a(1)=23`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174748

/-- `46*a(n-1)-a(n-2)` -/
def P7901896401017748335.Spec : Prop :=
  ∀ n, P7901896401017748335.a n = A174748 (n + 1)

theorem P7901896401017748335.correct : P7901896401017748335.Spec := by
  intro n
  simp only [A174748, Nat.add_sub_cancel]

end A174748

/-! ## A174748.P12643833436418912531

`record[A042010(n)^(n%2)]`
-/

namespace A174748.P12643833436418912531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042010 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174748.P12643833436418912531

namespace A174748

/-- `record[A042010(n)^(n%2)]` -/
def P12643833436418912531.Spec : Prop :=
  ∀ n, P12643833436418912531.a n = A174748 (n + 1)

end A174748

/-! ## A174748.P7188369808185710587

`record[A041240(n)^A062157(n)]`
-/

namespace A174748.P7188369808185710587
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041240 n : ℚ) ^ (A062157 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174748.P7188369808185710587

namespace A174748

/-- `record[A041240(n)^A062157(n)]` -/
def P7188369808185710587.Spec : Prop :=
  ∀ n, P7188369808185710587.a n = (A174748 (n + 1) : ℚ)

end A174748

/-! ## A174748.P4402472356561602205

`Δ[(A189173(n+1)-A000007(n))/2]`
-/

namespace A174748.P4402472356561602205
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189173 (n + 1) - A000007 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A174748.P4402472356561602205

namespace A174748

/-- `Δ[(A189173(n+1)-A000007(n))/2]` -/
def P4402472356561602205.Spec : Prop :=
  ∀ n, P4402472356561602205.a n = (A174748 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4402472356561602205.correct : P4402472356561602205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174748] [A174748.P4402472356561602205.f1, A174748.P4402472356561602205.a, A174748.P7901896401017748335.a] [A000007, A000007.P6599383543502402472.a, A189173, A189173.P9178504102890386374.a]

end A174748

/-! ## A174748.P3730191296020164923

`record[gcd(A007814(n+2), A041054(2*n+1))]`
-/

namespace A174748.P3730191296020164923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007814 (n + 2)) (A041054 (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174748.P3730191296020164923

namespace A174748

/-- `record[gcd(A007814(n+2), A041054(2*n+1))]` -/
def P3730191296020164923.Spec : Prop :=
  ∀ n, (P3730191296020164923.a n : ℤ) = A174748 (n + 1)

end A174748

/-! ## A174748.P17861840306362827105

`A041240(2*n+1)-A042010(2*n)`
-/

namespace A174748.P17861840306362827105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041240 (2 * n + 1) - A042010 (2 * n)

end

end A174748.P17861840306362827105

namespace A174748

/-- `A041240(2*n+1)-A042010(2*n)` -/
def P17861840306362827105.Spec : Prop :=
  ∀ n, P17861840306362827105.a n = A174748 (n + 1)

end A174748

/-! ## A174748.P9526013331867639869

`A042010(2*n+1)-A042010(2*n)`
-/

namespace A174748.P9526013331867639869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042010 (2 * n + 1) - A042010 (2 * n)

end

end A174748.P9526013331867639869

namespace A174748

/-- `A042010(2*n+1)-A042010(2*n)` -/
def P9526013331867639869.Spec : Prop :=
  ∀ n, P9526013331867639869.a n = A174748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9526013331867639869.correct : P9526013331867639869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174748] [A174748.P9526013331867639869.a, A174748.P7901896401017748335.a] [A042010, A042010.P10071313279877997035.a]

end A174748

/-! ## A174748.P7023277818718104266

`A041240(2*n+1)-2*A041240(2*n)`
-/

namespace A174748.P7023277818718104266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041240 (2 * n + 1) - 2 * A041240 (2 * n)

end

end A174748.P7023277818718104266

namespace A174748

/-- `A041240(2*n+1)-2*A041240(2*n)` -/
def P7023277818718104266.Spec : Prop :=
  ∀ n, P7023277818718104266.a n = A174748 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7023277818718104266.correct : P7023277818718104266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174748] [A174748.P7023277818718104266.a, A174748.P7901896401017748335.a] [A041240, A041240.P15452028649011719003.a]

end A174748

/-!
# A174749: x-values in the solution to x^2-34*y^2=1.

The programs for A174749, the canonical program `A174749.P18211800844004253760` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174749 has offset 1).

The definition of A174749 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174749.P15325712451815424919

`ogf((1-35x)/(1-70x+x^2))`
-/

namespace A174749.P15325712451815424919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -35] [1, -70, 1] n

end

end A174749.P15325712451815424919

namespace A174749

/-- `ogf((1-35x)/(1-70x+x^2))` -/
def P15325712451815424919.Spec : Prop :=
  ∀ n, P15325712451815424919.a n = A174749 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15325712451815424919.correct : P15325712451815424919.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174749, Nat.add_sub_cancel, A174749.P15325712451815424919.a, A174749.P18211800844004253760.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174749

/-! ## A174749.P18211800844004253760

`70*a(n-1)-a(n-2)` with `a(0)=1, a(1)=35`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174749

/-- `70*a(n-1)-a(n-2)` -/
def P18211800844004253760.Spec : Prop :=
  ∀ n, P18211800844004253760.a n = A174749 (n + 1)

theorem P18211800844004253760.correct : P18211800844004253760.Spec := by
  intro n
  simp only [A174749, Nat.add_sub_cancel]

end A174749

/-! ## A174749.P14987139722873439478

`record[A041576(n)^A062157(n)]`
-/

namespace A174749.P14987139722873439478
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041576 n : ℚ) ^ (A062157 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174749.P14987139722873439478

namespace A174749

/-- `record[A041576(n)^A062157(n)]` -/
def P14987139722873439478.Spec : Prop :=
  ∀ n, P14987139722873439478.a n = (A174749 (n + 1) : ℚ)

end A174749

/-! ## A174749.P16227512335378449695

`record[A041576(n)^A088705(n)]`
-/

namespace A174749.P16227512335378449695
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041576 n : ℚ) ^ (A088705 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174749.P16227512335378449695

namespace A174749

/-- `record[A041576(n)^A088705(n)]` -/
def P16227512335378449695.Spec : Prop :=
  ∀ n, P16227512335378449695.a n = (A174749 (n + 1) : ℚ)

end A174749

/-! ## A174749.P17628395997013708985

`record[and(A033999(n), A041576(n))]`
-/

namespace A174749.P17628395997013708985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A041576 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174749.P17628395997013708985

namespace A174749

/-- `record[and(A033999(n), A041576(n))]` -/
def P17628395997013708985.Spec : Prop :=
  ∀ n, P17628395997013708985.a n = A174749 (n + 1)

end A174749

/-! ## A174749.P4248332949862905032

`record[and(A041248(n), A102560(n))]`
-/

namespace A174749.P4248332949862905032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A041248 n) (A102560 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174749.P4248332949862905032

namespace A174749

/-- `record[and(A041248(n), A102560(n))]` -/
def P4248332949862905032.Spec : Prop :=
  ∀ n, P4248332949862905032.a n = A174749 (n + 1)

end A174749

/-! ## A174749.P15945236999002007932

`A041576(2*n+1)-2*A041576(2*n)`
-/

namespace A174749.P15945236999002007932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041576 (2 * n + 1) - 2 * A041576 (2 * n)

end

end A174749.P15945236999002007932

namespace A174749

/-- `A041576(2*n+1)-2*A041576(2*n)` -/
def P15945236999002007932.Spec : Prop :=
  ∀ n, P15945236999002007932.a n = A174749 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15945236999002007932.correct : P15945236999002007932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174749] [A174749.P15945236999002007932.a, A174749.P18211800844004253760.a] [A041576, A041576.P6080802460357929324.a]

end A174749

/-!
# A174750: x-values in the solution to x^2-38*y^2=1.

The programs for A174750, the canonical program `A174750.P16060709308938384315` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174750 has offset 1).

The definition of A174750 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174750.P11286047325042022020

`ogf((1-37x)/(1-74x+x^2))`
-/

namespace A174750.P11286047325042022020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -37] [1, -74, 1] n

end

end A174750.P11286047325042022020

namespace A174750

/-- `ogf((1-37x)/(1-74x+x^2))` -/
def P11286047325042022020.Spec : Prop :=
  ∀ n, P11286047325042022020.a n = A174750 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11286047325042022020.correct : P11286047325042022020.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174750, Nat.add_sub_cancel, A174750.P11286047325042022020.a, A174750.P16060709308938384315.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174750

/-! ## A174750.P16060709308938384315

`74*a(n-1)-a(n-2)` with `a(0)=1, a(1)=37`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174750

/-- `74*a(n-1)-a(n-2)` -/
def P16060709308938384315.Spec : Prop :=
  ∀ n, P16060709308938384315.a n = A174750 (n + 1)

theorem P16060709308938384315.correct : P16060709308938384315.Spec := by
  intro n
  simp only [A174750, Nat.add_sub_cancel]

end A174750

/-! ## A174750.P15397795705525257254

`(1/(37+6*sqrt(38))^n+(37+6*sqrt(38))^n)/2`
-/

namespace A174750.P15397795705525257254
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 / (37 + 6 * Real.sqrt (38 : ℝ)) ^ n + (37 + 6 * Real.sqrt (38 : ℝ)) ^ n) / 2

end

end A174750.P15397795705525257254

namespace A174750

/-- `(1/(37+6*sqrt(38))^n+(37+6*sqrt(38))^n)/2` -/
def P15397795705525257254.Spec : Prop :=
  ∀ n, P15397795705525257254.a n = (A174750 (n + 1) : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15397795705525257254.correct : P15397795705525257254.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A174750, Nat.add_sub_cancel, A174750.P15397795705525257254.a, A174750.P16060709308938384315.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A174750, Nat.add_sub_cancel, A174750.P15397795705525257254.a, A174750.P16060709308938384315.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A174750

/-! ## A174750.P7355586636158406552

`record[A041278(n)^(n%2)]`
-/

namespace A174750.P7355586636158406552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041278 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174750.P7355586636158406552

namespace A174750

/-- `record[A041278(n)^(n%2)]` -/
def P7355586636158406552.Spec : Prop :=
  ∀ n, P7355586636158406552.a n = A174750 (n + 1)

end A174750

/-! ## A174750.P477026915215960383

`record[A041646(n)^and(1, n)]`
-/

namespace A174750.P477026915215960383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041646 n ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174750.P477026915215960383

namespace A174750

/-- `record[A041646(n)^and(1, n)]` -/
def P477026915215960383.Spec : Prop :=
  ∀ n, P477026915215960383.a n = A174750 (n + 1)

end A174750

/-! ## A174750.P5538819807754019579

`record[gcd(A035363(n), A041646(n))]`
-/

namespace A174750.P5538819807754019579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035363 n) (A041646 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174750.P5538819807754019579

namespace A174750

/-- `record[gcd(A035363(n), A041646(n))]` -/
def P5538819807754019579.Spec : Prop :=
  ∀ n, (P5538819807754019579.a n : ℤ) = A174750 (n + 1)

end A174750

/-! ## A174750.P13472059126580503121

`record[gcd(A041062(n), A079977(n))]`
-/

namespace A174750.P13472059126580503121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041062 n) (A079977 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174750.P13472059126580503121

namespace A174750

/-- `record[gcd(A041062(n), A079977(n))]` -/
def P13472059126580503121.Spec : Prop :=
  ∀ n, (P13472059126580503121.a n : ℤ) = A174750 (n + 1)

end A174750

/-! ## A174750.P16549098301394198221

`A041646(2*n+1)-2*A041646(2*n)`
-/

namespace A174750.P16549098301394198221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041646 (2 * n + 1) - 2 * A041646 (2 * n)

end

end A174750.P16549098301394198221

namespace A174750

/-- `A041646(2*n+1)-2*A041646(2*n)` -/
def P16549098301394198221.Spec : Prop :=
  ∀ n, P16549098301394198221.a n = A174750 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16549098301394198221.correct : P16549098301394198221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174750] [A174750.P16549098301394198221.a, A174750.P16060709308938384315.a] [A041646, A041646.P5501391153488725993.a]

end A174750

/-!
# A174751: x-values in the solution to x^2-39*y^2=1.

The programs for A174751, the canonical program `A174751.P3234067516293193383` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174751 has offset 1).

The definition of A174751 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174751.P4207511171887661733

`ogf((1-25x)/(1-50x+x^2))`
-/

namespace A174751.P4207511171887661733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -25] [1, -50, 1] n

end

end A174751.P4207511171887661733

namespace A174751

/-- `ogf((1-25x)/(1-50x+x^2))` -/
def P4207511171887661733.Spec : Prop :=
  ∀ n, P4207511171887661733.a n = A174751 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4207511171887661733.correct : P4207511171887661733.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174751, Nat.add_sub_cancel, A174751.P4207511171887661733.a, A174751.P3234067516293193383.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174751

/-! ## A174751.P3234067516293193383

`50*a(n-1)-a(n-2)` with `a(0)=1, a(1)=25`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174751

/-- `50*a(n-1)-a(n-2)` -/
def P3234067516293193383.Spec : Prop :=
  ∀ n, P3234067516293193383.a n = A174751 (n + 1)

theorem P3234067516293193383.correct : P3234067516293193383.Spec := by
  intro n
  simp only [A174751, Nat.add_sub_cancel]

end A174751

/-! ## A174751.P1064199654192246768

`record[A041286(n)^(n%2)]`
-/

namespace A174751.P1064199654192246768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041286 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174751.P1064199654192246768

namespace A174751

/-- `record[A041286(n)^(n%2)]` -/
def P1064199654192246768.Spec : Prop :=
  ∀ n, P1064199654192246768.a n = A174751 (n + 1)

end A174751

/-! ## A174751.P11528149247113110306

`record[A041286(n)^A062157(n)]`
-/

namespace A174751.P11528149247113110306
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041286 n : ℚ) ^ (A062157 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174751.P11528149247113110306

namespace A174751

/-- `record[A041286(n)^A062157(n)]` -/
def P11528149247113110306.Spec : Prop :=
  ∀ n, P11528149247113110306.a n = (A174751 (n + 1) : ℚ)

end A174751

/-! ## A174751.P11130718857593666436

`record[gcd(A027656(n), A041286(n))]`
-/

namespace A174751.P11130718857593666436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027656 n) (A041286 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174751.P11130718857593666436

namespace A174751

/-- `record[gcd(A027656(n), A041286(n))]` -/
def P11130718857593666436.Spec : Prop :=
  ∀ n, (P11130718857593666436.a n : ℤ) = A174751 (n + 1)

end A174751

/-! ## A174751.P16650352762746893289

`A042198(2*n+1)-A042198(2*n)`
-/

namespace A174751.P16650352762746893289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042198 (2 * n + 1) - A042198 (2 * n)

end

end A174751.P16650352762746893289

namespace A174751

/-- `A042198(2*n+1)-A042198(2*n)` -/
def P16650352762746893289.Spec : Prop :=
  ∀ n, P16650352762746893289.a n = A174751 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16650352762746893289.correct : P16650352762746893289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174751] [A174751.P16650352762746893289.a, A174751.P3234067516293193383.a] [A042198, A042198.P13208235600074893081.a]

end A174751

/-! ## A174751.P4471880779383582378

`A041286(2*n+1)-2*A041286(2*n)`
-/

namespace A174751.P4471880779383582378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041286 (2 * n + 1) - 2 * A041286 (2 * n)

end

end A174751.P4471880779383582378

namespace A174751

/-- `A041286(2*n+1)-2*A041286(2*n)` -/
def P4471880779383582378.Spec : Prop :=
  ∀ n, P4471880779383582378.a n = A174751 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4471880779383582378.correct : P4471880779383582378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174751] [A174751.P4471880779383582378.a, A174751.P3234067516293193383.a] [A041286, A041286.P11594212536033238534.a]

end A174751

/-!
# A174752: x-values in the solution to x^2-41*y^2=1.

The programs for A174752, there is no canonical definition to state claims against.
-/

/-! ## A174752.P9802843527469208629

`record[gcd(A041068(3*n+2), A167301(n+1))]`
-/

namespace A174752.P9802843527469208629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041068 (3 * n + 2)) (A167301 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174752.P9802843527469208629

/-!
# A174755: x-values in the solution to x^2-47*y^2=1.

The programs for A174755, the canonical program `A174755.P9125300759147929985` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174755 has offset 1).

The definition of A174755 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174755.P3560604402919345644

`ogf((1-48x)/(1-96x+x^2))`
-/

namespace A174755.P3560604402919345644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -48] [1, -96, 1] n

end

end A174755.P3560604402919345644

namespace A174755

/-- `ogf((1-48x)/(1-96x+x^2))` -/
def P3560604402919345644.Spec : Prop :=
  ∀ n, P3560604402919345644.a n = A174755 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3560604402919345644.correct : P3560604402919345644.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174755, Nat.add_sub_cancel, A174755.P3560604402919345644.a, A174755.P9125300759147929985.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174755

/-! ## A174755.P9125300759147929985

`96*a(n-1)-a(n-2)` with `a(0)=1, a(1)=48`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174755

/-- `96*a(n-1)-a(n-2)` -/
def P9125300759147929985.Spec : Prop :=
  ∀ n, P9125300759147929985.a n = A174755 (n + 1)

theorem P9125300759147929985.correct : P9125300759147929985.Spec := by
  intro n
  simp only [A174755, Nat.add_sub_cancel]

end A174755

/-! ## A174755.P18262846502628982280

`record[gcd(A041080(n), A349344(n+1))]`
-/

namespace A174755.P18262846502628982280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041080 n) (A349344 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174755.P18262846502628982280

namespace A174755

/-- `record[gcd(A041080(n), A349344(n+1))]` -/
def P18262846502628982280.Spec : Prop :=
  ∀ n, (P18262846502628982280.a n : ℤ) = A174755 (n + 1)

end A174755

/-! ## A174755.P12698099436027605097

`record[A041080(2*n+1)^A062157(n)]`
-/

namespace A174755.P12698099436027605097
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041080 (2 * n + 1) : ℚ) ^ (A062157 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174755.P12698099436027605097

namespace A174755

/-- `record[A041080(2*n+1)^A062157(n)]` -/
def P12698099436027605097.Spec : Prop :=
  ∀ n, P12698099436027605097.a n = (A174755 (n + 1) : ℚ)

end A174755

/-! ## A174755.P7247097834207774466

`floor((A257780(3*n+1)/A257780(n+1)+1)/2)`
-/

namespace A174755.P7247097834207774466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A257780 (3 * n + 1) : ℚ) / (A257780 (n + 1) : ℚ) + 1) / 2⌋

end

end A174755.P7247097834207774466

namespace A174755

/-- `floor((A257780(3*n+1)/A257780(n+1)+1)/2)` -/
def P7247097834207774466.Spec : Prop :=
  ∀ n, P7247097834207774466.a n = A174755 (n + 1)

end A174755

/-!
# A174756: x-values in the solution to x^2-51*y^2=1.

The programs for A174756, the canonical program `A174756.P474946298427593069` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174756 has offset 1).

The definition of A174756 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174756.P5885137680953759090

`ogf((1-50x)/(1-100x+x^2))`
-/

namespace A174756.P5885137680953759090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -50] [1, -100, 1] n

end

end A174756.P5885137680953759090

namespace A174756

/-- `ogf((1-50x)/(1-100x+x^2))` -/
def P5885137680953759090.Spec : Prop :=
  ∀ n, P5885137680953759090.a n = A174756 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5885137680953759090.correct : P5885137680953759090.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174756, Nat.add_sub_cancel, A174756.P5885137680953759090.a, A174756.P474946298427593069.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174756

/-! ## A174756.P474946298427593069

`100*a(n-1)-a(n-2)` with `a(0)=1, a(1)=50`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174756

/-- `100*a(n-1)-a(n-2)` -/
def P474946298427593069.Spec : Prop :=
  ∀ n, P474946298427593069.a n = A174756 (n + 1)

theorem P474946298427593069.correct : P474946298427593069.Spec := by
  intro n
  simp only [A174756, Nat.add_sub_cancel]

end A174756

/-! ## A174756.P1188281381476871646

`record[A041086(n)^A062157(n)]`
-/

namespace A174756.P1188281381476871646
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041086 n : ℚ) ^ (A062157 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174756.P1188281381476871646

namespace A174756

/-- `record[A041086(n)^A062157(n)]` -/
def P1188281381476871646.Spec : Prop :=
  ∀ n, P1188281381476871646.a n = (A174756 (n + 1) : ℚ)

end A174756

/-! ## A174756.P17141094615544096626

`record[A041086(n)^A088705(n)]`
-/

namespace A174756.P17141094615544096626
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041086 n : ℚ) ^ (A088705 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174756.P17141094615544096626

namespace A174756

/-- `record[A041086(n)^A088705(n)]` -/
def P17141094615544096626.Spec : Prop :=
  ∀ n, P17141094615544096626.a n = (A174756 (n + 1) : ℚ)

end A174756

/-! ## A174756.P13460298843984685558

`record[gcd(A041086(n), A077896(n))]`
-/

namespace A174756.P13460298843984685558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041086 n) (A077896 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174756.P13460298843984685558

namespace A174756

/-- `record[gcd(A041086(n), A077896(n))]` -/
def P13460298843984685558.Spec : Prop :=
  ∀ n, (P13460298843984685558.a n : ℤ) = A174756 (n + 1)

end A174756

/-! ## A174756.P2152107952223596094

`record[and(A033999(n), A041086(n))]`
-/

namespace A174756.P2152107952223596094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A041086 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174756.P2152107952223596094

namespace A174756

/-- `record[and(A033999(n), A041086(n))]` -/
def P2152107952223596094.Spec : Prop :=
  ∀ n, P2152107952223596094.a n = A174756 (n + 1)

end A174756

/-! ## A174756.P3858057730914311815

`A041086(2*n+1)%A041086(2*n)`
-/

namespace A174756.P3858057730914311815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A041086 (2 * n + 1)) (A041086 (2 * n))

end

end A174756.P3858057730914311815

namespace A174756

/-- `A041086(2*n+1)%A041086(2*n)` -/
def P3858057730914311815.Spec : Prop :=
  ∀ n, P3858057730914311815.a n = A174756 (n + 1)

end A174756

/-!
# A174757: x-values in the solution to x^2-53*y^2=1.

The programs for A174757, there is no canonical definition to state claims against.
-/

/-! ## A174757.P6007848996334036472

`A099368(3*n)/2`
-/

namespace A174757.P6007848996334036472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099368 (3 * n) : ℚ) / 2

end

end A174757.P6007848996334036472

/-! ## A174757.P7777445048219627982

`A086902(A008588(n))/2`
-/

namespace A174757.P7777445048219627982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086902 (A008588 n).toNat : ℚ) / 2

end

end A174757.P7777445048219627982

/-!
# A174758: x-values in the solution to x^2-55*y^2=1.

The programs for A174758, the canonical program `A174758.P6866600869382895043` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174758 has offset 1).

The definition of A174758 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174758.P4331914192017569039

`ogf((1-89x)/(1-178x+x^2))`
-/

namespace A174758.P4331914192017569039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -89] [1, -178, 1] n

end

end A174758.P4331914192017569039

namespace A174758

/-- `ogf((1-89x)/(1-178x+x^2))` -/
def P4331914192017569039.Spec : Prop :=
  ∀ n, P4331914192017569039.a n = A174758 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4331914192017569039.correct : P4331914192017569039.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174758, Nat.add_sub_cancel, A174758.P4331914192017569039.a, A174758.P6866600869382895043.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174758

/-! ## A174758.P6866600869382895043

`178*a(n-1)-a(n-2)` with `a(0)=1, a(1)=89`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174758

/-- `178*a(n-1)-a(n-2)` -/
def P6866600869382895043.Spec : Prop :=
  ∀ n, P6866600869382895043.a n = A174758 (n + 1)

theorem P6866600869382895043.correct : P6866600869382895043.Spec := by
  intro n
  simp only [A174758, Nat.add_sub_cancel]

end A174758

/-! ## A174758.P16196938230891783992

`record[A041944(n)^A062157(n)]`
-/

namespace A174758.P16196938230891783992
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041944 n : ℚ) ^ (A062157 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174758.P16196938230891783992

namespace A174758

/-- `record[A041944(n)^A062157(n)]` -/
def P16196938230891783992.Spec : Prop :=
  ∀ n, P16196938230891783992.a n = (A174758 (n + 1) : ℚ)

end A174758

/-! ## A174758.P2876990155080301701

`record[gcd(A035363(n), A041944(n))]`
-/

namespace A174758.P2876990155080301701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035363 n) (A041944 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174758.P2876990155080301701

namespace A174758

/-- `record[gcd(A035363(n), A041944(n))]` -/
def P2876990155080301701.Spec : Prop :=
  ∀ n, (P2876990155080301701.a n : ℤ) = A174758 (n + 1)

end A174758

/-! ## A174758.P9332534066004343802

`record[gcd(A041094(n), A110514(n))]`
-/

namespace A174758.P9332534066004343802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041094 n) (A110514 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174758.P9332534066004343802

namespace A174758

/-- `record[gcd(A041094(n), A110514(n))]` -/
def P9332534066004343802.Spec : Prop :=
  ∀ n, (P9332534066004343802.a n : ℤ) = A174758 (n + 1)

end A174758

/-!
# A174759: x-values in the solution to x^2-57*y^2=1.

The programs for A174759, the canonical program `A174759.P9409347579527373802` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174759 has offset 1).

The definition of A174759 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174759.P5383627371209790316

`ogf((1-151x)/(1-302x+x^2))`
-/

namespace A174759.P5383627371209790316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -151] [1, -302, 1] n

end

end A174759.P5383627371209790316

namespace A174759

/-- `ogf((1-151x)/(1-302x+x^2))` -/
def P5383627371209790316.Spec : Prop :=
  ∀ n, P5383627371209790316.a n = A174759 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5383627371209790316.correct : P5383627371209790316.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174759, Nat.add_sub_cancel, A174759.P5383627371209790316.a, A174759.P9409347579527373802.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174759

/-! ## A174759.P9409347579527373802

`302*a(n-1)-a(n-2)` with `a(0)=1, a(1)=151`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174759

/-- `302*a(n-1)-a(n-2)` -/
def P9409347579527373802.Spec : Prop :=
  ∀ n, P9409347579527373802.a n = A174759 (n + 1)

theorem P9409347579527373802.correct : P9409347579527373802.Spec := by
  intro n
  simp only [A174759, Nat.add_sub_cancel]

end A174759

/-! ## A174759.P7655644526431144364

`record[gcd(A035363(n), A041424(n))]`
-/

namespace A174759.P7655644526431144364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035363 n) (A041424 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174759.P7655644526431144364

namespace A174759

/-- `record[gcd(A035363(n), A041424(n))]` -/
def P7655644526431144364.Spec : Prop :=
  ∀ n, (P7655644526431144364.a n : ℤ) = A174759 (n + 1)

end A174759

/-! ## A174759.P4961563576513938964

`record[and(A033999(n), A041424(n))]`
-/

namespace A174759.P4961563576513938964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A041424 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174759.P4961563576513938964

namespace A174759

/-- `record[and(A033999(n), A041424(n))]` -/
def P4961563576513938964.Spec : Prop :=
  ∀ n, P4961563576513938964.a n = A174759 (n + 1)

end A174759

/-! ## A174759.P15053225922808065628

`gcd(A041424(A004273(n)), A151933(n))`
-/

namespace A174759.P15053225922808065628
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041424 (A004273 n).toNat) (A151933 n)

end

end A174759.P15053225922808065628

namespace A174759

/-- `gcd(A041424(A004273(n)), A151933(n))` -/
def P15053225922808065628.Spec : Prop :=
  ∀ n, (P15053225922808065628.a n : ℤ) = A174759 (n + 1)

end A174759

/-!
# A174761: x-values in the solution to x^2-59*y^2=1.

The programs for A174761, there is no canonical definition to state claims against.
-/

/-! ## A174761.P6236754120193839798

`record[gcd(A035363(n), A042014(n))]`
-/

namespace A174761.P6236754120193839798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035363 n) (A042014 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174761.P6236754120193839798

/-! ## A174761.P18282536237195410739

`record[and(A033999(n), A042014(n))]`
-/

namespace A174761.P18282536237195410739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A042014 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174761.P18282536237195410739

/-!
# A174763: x-values in the solution to x^2-62*y^2=1.

The programs for A174763, the canonical program `A174763.P1759232315204371411` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174763 has offset 1).

The definition of A174763 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174763.P14599811767569600216

`ogf((1-63x)/(1-126x+x^2))`
-/

namespace A174763.P14599811767569600216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -63] [1, -126, 1] n

end

end A174763.P14599811767569600216

namespace A174763

/-- `ogf((1-63x)/(1-126x+x^2))` -/
def P14599811767569600216.Spec : Prop :=
  ∀ n, P14599811767569600216.a n = A174763 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14599811767569600216.correct : P14599811767569600216.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174763, Nat.add_sub_cancel, A174763.P14599811767569600216.a, A174763.P1759232315204371411.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174763

/-! ## A174763.P1759232315204371411

`126*a(n-1)-a(n-2)` with `a(0)=1, a(1)=63`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174763

/-- `126*a(n-1)-a(n-2)` -/
def P1759232315204371411.Spec : Prop :=
  ∀ n, P1759232315204371411.a n = A174763 (n + 1)

theorem P1759232315204371411.correct : P1759232315204371411.Spec := by
  intro n
  simp only [A174763, Nat.add_sub_cancel]

end A174763

/-! ## A174763.P12167827982127877087

`record[gcd(A042920(n), A077896(n))]`
-/

namespace A174763.P12167827982127877087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A042920 n) (A077896 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174763.P12167827982127877087

namespace A174763

/-- `record[gcd(A042920(n), A077896(n))]` -/
def P12167827982127877087.Spec : Prop :=
  ∀ n, (P12167827982127877087.a n : ℤ) = A174763 (n + 1)

end A174763

/-! ## A174763.P17191327883506644667

`record[gcd(A041108(n), A110514(n))]`
-/

namespace A174763.P17191327883506644667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041108 n) (A110514 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174763.P17191327883506644667

namespace A174763

/-- `record[gcd(A041108(n), A110514(n))]` -/
def P17191327883506644667.Spec : Prop :=
  ∀ n, (P17191327883506644667.a n : ℤ) = A174763 (n + 1)

end A174763

/-! ## A174763.P16843205475549993834

`record[and(A033999(n), A042920(n))]`
-/

namespace A174763.P16843205475549993834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A042920 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174763.P16843205475549993834

namespace A174763

/-- `record[and(A033999(n), A042920(n))]` -/
def P16843205475549993834.Spec : Prop :=
  ∀ n, P16843205475549993834.a n = A174763 (n + 1)

end A174763

/-!
# A174764: Sum of the numerators for computing the second moment of the probability mass function (PMF) of the number of 2-cycles in the involutions on n elements (A000085) assuming the involutions are all equally likely.

The programs for A174764, there is no canonical definition to state claims against.
-/

/-! ## A174764.P2497516644649538335

`A064458(A083101(n))`
-/

namespace A174764.P2497516644649538335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064458 (A083101 n).toNat

end

end A174764.P2497516644649538335

/-!
# A174765: y-values in the solution to x^2 - 19*y^2 = 1.

The programs for A174765, the canonical program `A174765.P15131014912604492343` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174765 has offset 1).

The definition of A174765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174765.P10630302524660213976

`ogf(39x/(1-340x+x^2))`
-/

namespace A174765.P10630302524660213976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 39] [1, -340, 1] n

end

end A174765.P10630302524660213976

namespace A174765

/-- `ogf(39x/(1-340x+x^2))` -/
def P10630302524660213976.Spec : Prop :=
  ∀ n, P10630302524660213976.a n = A174765 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10630302524660213976.correct : P10630302524660213976.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174765, Nat.add_sub_cancel, A174765.P10630302524660213976.a, A174765.P15131014912604492343.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174765

/-! ## A174765.P15131014912604492343

`340*a(n-1)-a(n-2)` with `a(0)=0, a(1)=39`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174765

/-- `340*a(n-1)-a(n-2)` -/
def P15131014912604492343.Spec : Prop :=
  ∀ n, P15131014912604492343.a n = A174765 (n + 1)

theorem P15131014912604492343.correct : P15131014912604492343.Spec := by
  intro n
  simp only [A174765, Nat.add_sub_cancel]

end A174765

/-! ## A174765.P11089105688065938043

`A167820(n)/9`
-/

namespace A174765.P11089105688065938043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167820 n : ℚ) / 9

end

end A174765.P11089105688065938043

namespace A174765

/-- `A167820(n)/9` -/
def P11089105688065938043.Spec : Prop :=
  ∀ n, P11089105688065938043.a n = (A174765 (n + 1) : ℚ)

end A174765

/-! ## A174765.P1788574911864947262

`A167709(5*n)/9`
-/

namespace A174765.P1788574911864947262
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167709 (5 * n) : ℚ) / 9

end

end A174765.P1788574911864947262

namespace A174765

/-- `A167709(5*n)/9` -/
def P1788574911864947262.Spec : Prop :=
  ∀ n, P1788574911864947262.a n = (A174765 (n + 1) : ℚ)

end A174765

/-! ## A174765.P9819705287542449737

`record[and(A041029(n), A134667(n))]`
-/

namespace A174765.P9819705287542449737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A041029 n) (A134667 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174765.P9819705287542449737

namespace A174765

/-- `record[and(A041029(n), A134667(n))]` -/
def P9819705287542449737.Spec : Prop :=
  ∀ n, P9819705287542449737.a n = A174765 (n + 1)

end A174765

/-!
# A174766: y-values in the solution to x^2 - 22*y^2 = 1.

The programs for A174766, the canonical program `A174766.P10468374753585295630` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174766 has offset 1).

The definition of A174766 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174766.P14659648399518532078

`ogf(42x/(1-394x+x^2))`
-/

namespace A174766.P14659648399518532078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 42] [1, -394, 1] n

end

end A174766.P14659648399518532078

namespace A174766

/-- `ogf(42x/(1-394x+x^2))` -/
def P14659648399518532078.Spec : Prop :=
  ∀ n, P14659648399518532078.a n = A174766 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14659648399518532078.correct : P14659648399518532078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174766, Nat.add_sub_cancel, A174766.P14659648399518532078.a, A174766.P10468374753585295630.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174766

/-! ## A174766.P10468374753585295630

`394*a(n-1)-a(n-2)` with `a(0)=0, a(1)=42`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174766

/-- `394*a(n-1)-a(n-2)` -/
def P10468374753585295630.Spec : Prop :=
  ∀ n, P10468374753585295630.a n = A174766 (n + 1)

theorem P10468374753585295630.correct : P10468374753585295630.Spec := by
  intro n
  simp only [A174766, Nat.add_sub_cancel]

end A174766

/-! ## A174766.P2729244336664759055

`A041035(A004273(3*n))-A034188(n+8)`
-/

namespace A174766.P2729244336664759055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041035 (A004273 (3 * n)).toNat - A034188 (n + 8)

end

end A174766.P2729244336664759055

namespace A174766

/-- `A041035(A004273(3*n))-A034188(n+8)` -/
def P2729244336664759055.Spec : Prop :=
  ∀ n, P2729244336664759055.a n = A174766 (n + 1)

end A174766

/-! ## A174766.P8790151953707042849

`A041035(A004273(3*n))-A209229(A041035(n+1))`
-/

namespace A174766.P8790151953707042849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041035 (A004273 (3 * n)).toNat - A209229 (A041035 (n + 1)).toNat

end

end A174766.P8790151953707042849

namespace A174766

/-- `A041035(A004273(3*n))-A209229(A041035(n+1))` -/
def P8790151953707042849.Spec : Prop :=
  ∀ n, P8790151953707042849.a n = A174766 (n + 1)

end A174766

/-!
# A174767: y-values in the solution to x^2 - 23*y^2 = 1.

The programs for A174767, the canonical program `A174767.P18077519104254992098` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174767 has offset 1).

The definition of A174767 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174767.P12364662969872536020

`ogf(5x/(1-48x+x^2))`
-/

namespace A174767.P12364662969872536020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -48, 1] n

end

end A174767.P12364662969872536020

namespace A174767

/-- `ogf(5x/(1-48x+x^2))` -/
def P12364662969872536020.Spec : Prop :=
  ∀ n, P12364662969872536020.a n = A174767 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12364662969872536020.correct : P12364662969872536020.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174767, Nat.add_sub_cancel, A174767.P12364662969872536020.a, A174767.P18077519104254992098.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174767

/-! ## A174767.P18077519104254992098

`48*a(n-1)-a(n-2)` with `a(0)=0, a(1)=5`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174767

/-- `48*a(n-1)-a(n-2)` -/
def P18077519104254992098.Spec : Prop :=
  ∀ n, P18077519104254992098.a n = A174767 (n + 1)

theorem P18077519104254992098.correct : P18077519104254992098.Spec := by
  intro n
  simp only [A174767, Nat.add_sub_cancel]

end A174767

/-! ## A174767.P1435769471162801630

`record[A000035(n)*A041037(2*n+1)]`
-/

namespace A174767.P1435769471162801630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A041037 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174767.P1435769471162801630

namespace A174767

/-- `record[A000035(n)*A041037(2*n+1)]` -/
def P1435769471162801630.Spec : Prop :=
  ∀ n, P1435769471162801630.a n = A174767 (n + 1)

end A174767

/-! ## A174767.P1969157858008392159

`record[Δ[A004526(n)]*A041037(2*n+1)]`
-/

namespace A174767.P1969157858008392159
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A041037 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174767.P1969157858008392159

namespace A174767

/-- `record[Δ[A004526(n)]*A041037(2*n+1)]` -/
def P1969157858008392159.Spec : Prop :=
  ∀ n, P1969157858008392159.a n = A174767 (n + 1)

end A174767

/-! ## A174767.P8629871860473863698

`A190869(2*n)/A000079(n)`
-/

namespace A174767.P8629871860473863698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190869 (2 * n) : ℚ) / (A000079 n : ℚ)

end

end A174767.P8629871860473863698

namespace A174767

/-- `A190869(2*n)/A000079(n)` -/
def P8629871860473863698.Spec : Prop :=
  ∀ n, P8629871860473863698.a n = (A174767 (n + 1) : ℚ)

end A174767

/-!
# A174768: y-values in the solution to x^2 - 26*y^2 = 1.

The programs for A174768, the canonical program `A174768.P10511968313101646081` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174768 has offset 1).

The definition of A174768 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174768.P11912699836534998147

`ogf(10x/(1-102x+x^2))`
-/

namespace A174768.P11912699836534998147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10] [1, -102, 1] n

end

end A174768.P11912699836534998147

namespace A174768

/-- `ogf(10x/(1-102x+x^2))` -/
def P11912699836534998147.Spec : Prop :=
  ∀ n, P11912699836534998147.a n = A174768 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11912699836534998147.correct : P11912699836534998147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174768, Nat.add_sub_cancel, A174768.P11912699836534998147.a, A174768.P10511968313101646081.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174768

/-! ## A174768.P10511968313101646081

`102*a(n-1)-a(n-2)` with `a(0)=0, a(1)=10`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174768

/-- `102*a(n-1)-a(n-2)` -/
def P10511968313101646081.Spec : Prop :=
  ∀ n, P10511968313101646081.a n = A174768 (n + 1)

theorem P10511968313101646081.correct : P10511968313101646081.Spec := by
  intro n
  simp only [A174768, Nat.add_sub_cancel]

end A174768

/-! ## A174768.P15187438622572610857

`record[lcm(val(n+1, 2), A041041(n))]`
-/

namespace A174768.P15187438622572610857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.valuation (n + 1) 2 : ℤ) (A041041 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174768.P15187438622572610857

namespace A174768

/-- `record[lcm(val(n+1, 2), A041041(n))]` -/
def P15187438622572610857.Spec : Prop :=
  ∀ n, (P15187438622572610857.a n : ℤ) = A174768 (n + 1)

end A174768

/-! ## A174768.P14056517048038297467

`record[A041041(C(n, a(n-1)))]` with `a(0)=0`
-/

namespace A174768.P14056517048038297467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A041041 (Nat.choose n (f1 (n - 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174768.P14056517048038297467

namespace A174768

/-- `record[A041041(C(n, a(n-1)))]` -/
def P14056517048038297467.Spec : Prop :=
  ∀ n, P14056517048038297467.a n = A174768 (n + 1)

end A174768

/-! ## A174768.P14782035915848658931

`record[A000035(n)*A041041(n)]`
-/

namespace A174768.P14782035915848658931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A041041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174768.P14782035915848658931

namespace A174768

/-- `record[A000035(n)*A041041(n)]` -/
def P14782035915848658931.Spec : Prop :=
  ∀ n, P14782035915848658931.a n = A174768 (n + 1)

end A174768

/-! ## A174768.P11789228875571090263

`A040029(2*n)*A162671(2*n)`
-/

namespace A174768.P11789228875571090263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040029 (2 * n) * A162671 (2 * n)

end

end A174768.P11789228875571090263

namespace A174768

/-- `A040029(2*n)*A162671(2*n)` -/
def P11789228875571090263.Spec : Prop :=
  ∀ n, P11789228875571090263.a n = A174768 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11789228875571090263.correct : P11789228875571090263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174768] [A174768.P11789228875571090263.a, A174768.P10511968313101646081.a] [A040029, A040029.P13014443910113384287.a, A162671, A162671.P8811262995495568872.a]

end A174768

/-! ## A174768.P4947845847897646849

`2*A015456(2*n)-A171510(2*n+1)`
-/

namespace A174768.P4947845847897646849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A015456 (2 * n) - A171510 (2 * n + 1)

end

end A174768.P4947845847897646849

namespace A174768

/-- `2*A015456(2*n)-A171510(2*n+1)` -/
def P4947845847897646849.Spec : Prop :=
  ∀ n, P4947845847897646849.a n = A174768 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4947845847897646849.correct : P4947845847897646849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174768] [A174768.P4947845847897646849.a, A174768.P10511968313101646081.a] [A015456, A015456.P7826078047961667005.a, A171510, A171510.P8939063844320653229.a]

end A174768

/-! ## A174768.P3568057999907934606

`(A041041(n)-A109108(n))*A086927(n)`
-/

namespace A174768.P3568057999907934606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A041041 n - A109108 n) * A086927 n

end

end A174768.P3568057999907934606

namespace A174768

/-- `(A041041(n)-A109108(n))*A086927(n)` -/
def P3568057999907934606.Spec : Prop :=
  ∀ n, P3568057999907934606.a n = A174768 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3568057999907934606.correct : P3568057999907934606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174768] [A174768.P3568057999907934606.a, A174768.P10511968313101646081.a] [A041041, A041041.P520631316830593483.a, A086927, A086927.P15227786678038446849.a, A109108, A109108.P9287316300867995994.a]

end A174768

/-! ## A174768.P3500411158644682639

`record[A041187(n)-A109108(n)]`
-/

namespace A174768.P3500411158644682639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041187 n - A109108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174768.P3500411158644682639

namespace A174768

/-- `record[A041187(n)-A109108(n)]` -/
def P3500411158644682639.Spec : Prop :=
  ∀ n, P3500411158644682639.a n = A174768 (n + 1)

end A174768

/-! ## A174768.P5222810441143838338

`record[A042249(n)-A109108(n)]`
-/

namespace A174768.P5222810441143838338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042249 n - A109108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174768.P5222810441143838338

namespace A174768

/-- `record[A042249(n)-A109108(n)]` -/
def P5222810441143838338.Spec : Prop :=
  ∀ n, P5222810441143838338.a n = A174768 (n + 1)

end A174768

/-!
# A174769: x-values in the solution to x^2 - 29*y^2 = 1.

The programs for A174769, there is no canonical definition to state claims against.
-/

/-! ## A174769.P1093083758973609108

`A090248(3*n)/2`
-/

namespace A174769.P1093083758973609108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090248 (3 * n) : ℚ) / 2

end

end A174769.P1093083758973609108

/-! ## A174769.P3816509042964746702

`A087130(A008588(n))/2`
-/

namespace A174769.P3816509042964746702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087130 (A008588 n).toNat : ℚ) / 2

end

end A174769.P3816509042964746702

/-!
# A174772: y-values in the solution to x^2 - 33*y^2 = 1.

The programs for A174772, the canonical program `A174772.P8052300514265774390` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174772 has offset 1).

The definition of A174772 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174772.P5384412731434506337

`ogf(4x/(1-46x+x^2))`
-/

namespace A174772.P5384412731434506337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -46, 1] n

end

end A174772.P5384412731434506337

namespace A174772

/-- `ogf(4x/(1-46x+x^2))` -/
def P5384412731434506337.Spec : Prop :=
  ∀ n, P5384412731434506337.a n = A174772 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5384412731434506337.correct : P5384412731434506337.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174772, Nat.add_sub_cancel, A174772.P5384412731434506337.a, A174772.P8052300514265774390.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174772

/-! ## A174772.P8052300514265774390

`46*a(n-1)-a(n-2)` with `a(0)=0, a(1)=4`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174772

/-- `46*a(n-1)-a(n-2)` -/
def P8052300514265774390.Spec : Prop :=
  ∀ n, P8052300514265774390.a n = A174772 (n + 1)

theorem P8052300514265774390.correct : P8052300514265774390.Spec := by
  intro n
  simp only [A174772, Nat.add_sub_cancel]

end A174772

/-! ## A174772.P12929437124675909712

`record[2*n%2*A041241(n)]`
-/

namespace A174772.P12929437124675909712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (n % 2) : ℕ) : ℤ) * A041241 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174772.P12929437124675909712

namespace A174772

/-- `record[2*n%2*A041241(n)]` -/
def P12929437124675909712.Spec : Prop :=
  ∀ n, P12929437124675909712.a n = A174772 (n + 1)

end A174772

/-! ## A174772.P18316620993149543772

`record[A010673(n)*A041241(n)]`
-/

namespace A174772.P18316620993149543772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 n * A041241 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174772.P18316620993149543772

namespace A174772

/-- `record[A010673(n)*A041241(n)]` -/
def P18316620993149543772.Spec : Prop :=
  ∀ n, P18316620993149543772.a n = A174772 (n + 1)

end A174772

/-! ## A174772.P6113964080611589869

`record[A007877(2*n)*A041241(n)]`
-/

namespace A174772.P6113964080611589869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 (2 * n) * A041241 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174772.P6113964080611589869

namespace A174772

/-- `record[A007877(2*n)*A041241(n)]` -/
def P6113964080611589869.Spec : Prop :=
  ∀ n, P6113964080611589869.a n = A174772 (n + 1)

end A174772

/-! ## A174772.P8304958607566191489

`record[4*(A041241(n)-A042011(n))]`
-/

namespace A174772.P8304958607566191489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A041241 n - A042011 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174772.P8304958607566191489

namespace A174772

/-- `record[4*(A041241(n)-A042011(n))]` -/
def P8304958607566191489.Spec : Prop :=
  ∀ n, P8304958607566191489.a n = A174772 (n + 1)

end A174772

/-! ## A174772.P10045725437849754651

`A041055(4*n+1)-A041055(4*n)`
-/

namespace A174772.P10045725437849754651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041055 (4 * n + 1) - A041055 (4 * n)

end

end A174772.P10045725437849754651

namespace A174772

/-- `A041055(4*n+1)-A041055(4*n)` -/
def P10045725437849754651.Spec : Prop :=
  ∀ n, P10045725437849754651.a n = A174772 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10045725437849754651.correct : P10045725437849754651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174772] [A174772.P10045725437849754651.a, A174772.P8052300514265774390.a] [A041055, A041055.P5469019340177865612.a]

end A174772

/-!
# A174773: y-values in the solution to x^2 - 34*y^2 = 1.

The programs for A174773, the canonical program `A174773.P18198713527643716618` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174773 has offset 1).

The definition of A174773 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174773.P5833876726522282996

`ogf(6x/(1-70x+x^2))`
-/

namespace A174773.P5833876726522282996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -70, 1] n

end

end A174773.P5833876726522282996

namespace A174773

/-- `ogf(6x/(1-70x+x^2))` -/
def P5833876726522282996.Spec : Prop :=
  ∀ n, P5833876726522282996.a n = A174773 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5833876726522282996.correct : P5833876726522282996.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174773, Nat.add_sub_cancel, A174773.P5833876726522282996.a, A174773.P18198713527643716618.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174773

/-! ## A174773.P18198713527643716618

`70*a(n-1)-a(n-2)` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174773

/-- `70*a(n-1)-a(n-2)` -/
def P18198713527643716618.Spec : Prop :=
  ∀ n, P18198713527643716618.a n = A174773 (n + 1)

theorem P18198713527643716618.correct : P18198713527643716618.Spec := by
  intro n
  simp only [A174773, Nat.add_sub_cancel]

end A174773

/-!
# A174774: Sum of the numerators for computing the third moment of the probability mass function for probability of k pairs among the involutions on n elements (A000085) assuming equal likelihood.

The programs for A174774, there is no canonical definition to state claims against.
-/

/-! ## A174774.P7831874911260067382

`∑[n]*A318805(A003945(n))`
-/

namespace A174774.P7831874911260067382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A318805 (A003945 n).toNat

end

end A174774.P7831874911260067382

/-! ## A174774.P3680750880416792451

`∑[n]*A324191(A001761(n))`
-/

namespace A174774.P3680750880416792451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A324191 (A001761 n).toNat

end

end A174774.P3680750880416792451

/-!
# A174775: y-values in the solution to x^2 - 37*y^2 = 1.

The programs for A174775, the canonical program `A174775.P15039113582790580893` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174775 has offset 1).

The definition of A174775 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174775.P13128571944885293891

`ogf(12x/(1-146x+x^2))`
-/

namespace A174775.P13128571944885293891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12] [1, -146, 1] n

end

end A174775.P13128571944885293891

namespace A174775

/-- `ogf(12x/(1-146x+x^2))` -/
def P13128571944885293891.Spec : Prop :=
  ∀ n, P13128571944885293891.a n = A174775 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13128571944885293891.correct : P13128571944885293891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174775, Nat.add_sub_cancel, A174775.P13128571944885293891.a, A174775.P15039113582790580893.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174775

/-! ## A174775.P15039113582790580893

`146*a(n-1)-a(n-2)` with `a(0)=0, a(1)=12`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174775

/-- `146*a(n-1)-a(n-2)` -/
def P15039113582790580893.Spec : Prop :=
  ∀ n, P15039113582790580893.a n = A174775 (n + 1)

theorem P15039113582790580893.correct : P15039113582790580893.Spec := by
  intro n
  simp only [A174775, Nat.add_sub_cancel]

end A174775

/-! ## A174775.P12317244376795410638

`record[A041061(n)*n%2]`
-/

namespace A174775.P12317244376795410638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041061 n * ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174775.P12317244376795410638

namespace A174775

/-- `record[A041061(n)*n%2]` -/
def P12317244376795410638.Spec : Prop :=
  ∀ n, P12317244376795410638.a n = A174775 (n + 1)

end A174775

/-! ## A174775.P17809455633193298159

`record[A000035(n)*A041061(n)]`
-/

namespace A174775.P17809455633193298159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A041061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174775.P17809455633193298159

namespace A174775

/-- `record[A000035(n)*A041061(n)]` -/
def P17809455633193298159.Spec : Prop :=
  ∀ n, P17809455633193298159.a n = A174775 (n + 1)

end A174775

/-! ## A174775.P16652659000438335584

`record[lcm(A010673(n), A041061(n))]`
-/

namespace A174775.P16652659000438335584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010673 n) (A041061 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174775.P16652659000438335584

namespace A174775

/-- `record[lcm(A010673(n), A041061(n))]` -/
def P16652659000438335584.Spec : Prop :=
  ∀ n, (P16652659000438335584.a n : ℤ) = A174775 (n + 1)

end A174775

/-!
# A174776: y-values in the solution to x^2 - 39*y^2 = 1.

The programs for A174776, the canonical program `A174776.P15333581249898093542` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174776 has offset 1).

The definition of A174776 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174776.P15242880357331387927

`ogf(4x/(1-50x+x^2))`
-/

namespace A174776.P15242880357331387927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -50, 1] n

end

end A174776.P15242880357331387927

namespace A174776

/-- `ogf(4x/(1-50x+x^2))` -/
def P15242880357331387927.Spec : Prop :=
  ∀ n, P15242880357331387927.a n = A174776 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15242880357331387927.correct : P15242880357331387927.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174776, Nat.add_sub_cancel, A174776.P15242880357331387927.a, A174776.P15333581249898093542.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174776

/-! ## A174776.P15333581249898093542

`50*a(n-1)-a(n-2)` with `a(0)=0, a(1)=4`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174776

/-- `50*a(n-1)-a(n-2)` -/
def P15333581249898093542.Spec : Prop :=
  ∀ n, P15333581249898093542.a n = A174776 (n + 1)

theorem P15333581249898093542.correct : P15333581249898093542.Spec := by
  intro n
  simp only [A174776, Nat.add_sub_cancel]

end A174776

/-! ## A174776.P4492789313417367751

`record[n%2*A041065(n)]`
-/

namespace A174776.P4492789313417367751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A041065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174776.P4492789313417367751

namespace A174776

/-- `record[n%2*A041065(n)]` -/
def P4492789313417367751.Spec : Prop :=
  ∀ n, P4492789313417367751.a n = A174776 (n + 1)

end A174776

/-! ## A174776.P13002195290514976106

`record[A000035(n)*A041065(n)]`
-/

namespace A174776.P13002195290514976106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A041065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174776.P13002195290514976106

namespace A174776

/-- `record[A000035(n)*A041065(n)]` -/
def P13002195290514976106.Spec : Prop :=
  ∀ n, P13002195290514976106.a n = A174776 (n + 1)

end A174776

/-! ## A174776.P9533615780217495033

`record[2*A000035(n)*A041287(n)]`
-/

namespace A174776.P9533615780217495033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000035 n * A041287 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174776.P9533615780217495033

namespace A174776

/-- `record[2*A000035(n)*A041287(n)]` -/
def P9533615780217495033.Spec : Prop :=
  ∀ n, P9533615780217495033.a n = A174776 (n + 1)

end A174776

/-! ## A174776.P6742700351907703222

`record[char[A003961(n+1)]*A041065(n)]`
-/

namespace A174776.P6742700351907703222
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A041065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174776.P6742700351907703222

namespace A174776

/-- `record[char[A003961(n+1)]*A041065(n)]` -/
def P6742700351907703222.Spec : Prop :=
  ∀ n, P6742700351907703222.a n = A174776 (n + 1)

end A174776

/-! ## A174776.P13317395044692879362

`floor(A004296(n)/13)`
-/

namespace A174776.P13317395044692879362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004296 n : ℚ) / 13⌋

end

end A174776.P13317395044692879362

namespace A174776

/-- `floor(A004296(n)/13)` -/
def P13317395044692879362.Spec : Prop :=
  ∀ n, P13317395044692879362.a n = A174776 (n + 1)

end A174776

/-! ## A174776.P7781807241490308646

`A041065(2*n+1)%A041065(2*n)`
-/

namespace A174776.P7781807241490308646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A041065 (2 * n + 1)) (A041065 (2 * n))

end

end A174776.P7781807241490308646

namespace A174776

/-- `A041065(2*n+1)%A041065(2*n)` -/
def P7781807241490308646.Spec : Prop :=
  ∀ n, P7781807241490308646.a n = A174776 (n + 1)

end A174776

/-! ## A174776.P7538565986664095647

`(A041287(2*n+1)+A041287(2*n+1))%A041287(2*n)`
-/

namespace A174776.P7538565986664095647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A041287 (2 * n + 1) + A041287 (2 * n + 1)) (A041287 (2 * n))

end

end A174776.P7538565986664095647

namespace A174776

/-- `(A041287(2*n+1)+A041287(2*n+1))%A041287(2*n)` -/
def P7538565986664095647.Spec : Prop :=
  ∀ n, P7538565986664095647.a n = A174776 (n + 1)

end A174776

/-!
# A174777: y-values in the solution to x^2 - 38*y^2 = 1.

The programs for A174777, the canonical program `A174777.P18094369151310487940` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174777 has offset 1).

The definition of A174777 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174777.P7701631916695513915

`ogf(6x/(1-74x+x^2))`
-/

namespace A174777.P7701631916695513915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -74, 1] n

end

end A174777.P7701631916695513915

namespace A174777

/-- `ogf(6x/(1-74x+x^2))` -/
def P7701631916695513915.Spec : Prop :=
  ∀ n, P7701631916695513915.a n = A174777 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7701631916695513915.correct : P7701631916695513915.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174777, Nat.add_sub_cancel, A174777.P7701631916695513915.a, A174777.P18094369151310487940.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174777

/-! ## A174777.P18094369151310487940

`74*a(n-1)-a(n-2)` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174777

/-- `74*a(n-1)-a(n-2)` -/
def P18094369151310487940.Spec : Prop :=
  ∀ n, P18094369151310487940.a n = A174777 (n + 1)

theorem P18094369151310487940.correct : P18094369151310487940.Spec := by
  intro n
  simp only [A174777, Nat.add_sub_cancel]

end A174777

/-! ## A174777.P13508445433006563363

`record[lcm((2-n)%2, A041063(n))]`
-/

namespace A174777.P13508445433006563363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Int.tmod (2 - (n : ℤ)) 2) (A041063 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174777.P13508445433006563363

namespace A174777

/-- `record[lcm((2-n)%2, A041063(n))]` -/
def P13508445433006563363.Spec : Prop :=
  ∀ n, (P13508445433006563363.a n : ℤ) = A174777 (n + 1)

end A174777

/-! ## A174777.P6939007906854719085

`record[A000035(n)*A041063(n)]`
-/

namespace A174777.P6939007906854719085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A041063 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174777.P6939007906854719085

namespace A174777

/-- `record[A000035(n)*A041063(n)]` -/
def P6939007906854719085.Spec : Prop :=
  ∀ n, P6939007906854719085.a n = A174777 (n + 1)

end A174777

/-! ## A174777.P4816183675435057235

`record[lcm(A041063(n), A244415(n+1))]`
-/

namespace A174777.P4816183675435057235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A041063 n) (A244415 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174777.P4816183675435057235

namespace A174777

/-- `record[lcm(A041063(n), A244415(n+1))]` -/
def P4816183675435057235.Spec : Prop :=
  ∀ n, (P4816183675435057235.a n : ℤ) = A174777 (n + 1)

end A174777

/-! ## A174777.P6501961619640161005

`floor(A174750(n+1)/sqrt(38))`
-/

namespace A174777.P6501961619640161005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A174750 (n + 1) : ℝ) / Real.sqrt (38 : ℝ)⌋

end

end A174777.P6501961619640161005

namespace A174777

/-- `floor(A174750(n+1)/sqrt(38))` -/
def P6501961619640161005.Spec : Prop :=
  ∀ n, P6501961619640161005.a n = A174777 (n + 1)

end A174777

/-! ## A174777.P416919203692764250

`A041062(2*n)-A041063(2*n+1)`
-/

namespace A174777.P416919203692764250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041062 (2 * n) - A041063 (2 * n + 1)

end

end A174777.P416919203692764250

namespace A174777

/-- `A041062(2*n)-A041063(2*n+1)` -/
def P416919203692764250.Spec : Prop :=
  ∀ n, P416919203692764250.a n = A174777 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P416919203692764250.correct : P416919203692764250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174777] [A174777.P416919203692764250.a, A174777.P18094369151310487940.a] [A041062, A041062.P8997603985618104748.a, A041063, A041063.P8465138005355590023.a]

end A174777

/-!
# A174778: y-values in the solution to x^2 - 41*y^2 = 1.

The programs for A174778, there is no canonical definition to state claims against.
-/

/-! ## A174778.P14469096518798870551

`record[A041069(3*n+2)*A166486(2*(n+2))]`
-/

namespace A174778.P14469096518798870551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041069 (3 * n + 2) * A166486 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174778.P14469096518798870551

/-!
# A174779: y-values in the solution to x^2 - 42*y^2 = 1.

The programs for A174779, the canonical program `A174779.P123232826738054717` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174779 has offset 1).

The definition of A174779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174779.P13302235417704645212

`ogf(2x/(1-26x+x^2))`
-/

namespace A174779.P13302235417704645212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -26, 1] n

end

end A174779.P13302235417704645212

namespace A174779

/-- `ogf(2x/(1-26x+x^2))` -/
def P13302235417704645212.Spec : Prop :=
  ∀ n, P13302235417704645212.a n = A174779 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13302235417704645212.correct : P13302235417704645212.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174779, Nat.add_sub_cancel, A174779.P13302235417704645212.a, A174779.P123232826738054717.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A174779

/-! ## A174779.P123232826738054717

`26*a(n-1)-a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174779

/-- `26*a(n-1)-a(n-2)` -/
def P123232826738054717.Spec : Prop :=
  ∀ n, P123232826738054717.a n = A174779 (n + 1)

theorem P123232826738054717.correct : P123232826738054717.Spec := by
  intro n
  simp only [A174779, Nat.add_sub_cancel]

end A174779

/-! ## A174779.P10885867375717377092

`2*∑{#}[floor((n-1)/2), (-1)^#*C(n-1-#, #)*26^(n-1-2*#)]`
-/

namespace A174779.P10885867375717377092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k * (Nat.choose ((n : ℤ) - 1 - (k : ℤ)).toNat k : ℤ) : ℚ) * (26 : ℚ) ^ ((n : ℤ) - 1 - (2 * k : ℤ) : ℤ))

end

end A174779.P10885867375717377092

namespace A174779

/-- `2*∑{#}[floor((n-1)/2), (-1)^#*C(n-1-#, #)*26^(n-1-2*#)]` -/
def P10885867375717377092.Spec : Prop :=
  ∀ n, P10885867375717377092.a n = (A174779 (n + 1) : ℚ)

end A174779

/-! ## A174779.P16725041782208647642

`record[n%2*A041071(n)]`
-/

namespace A174779.P16725041782208647642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A041071 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174779.P16725041782208647642

namespace A174779

/-- `record[n%2*A041071(n)]` -/
def P16725041782208647642.Spec : Prop :=
  ∀ n, P16725041782208647642.a n = A174779 (n + 1)

end A174779

/-! ## A174779.P8192802170013995742

`record[2*A000035(n)*A041311(n)]`
-/

namespace A174779.P8192802170013995742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000035 n * A041311 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174779.P8192802170013995742

namespace A174779

/-- `record[2*A000035(n)*A041311(n)]` -/
def P8192802170013995742.Spec : Prop :=
  ∀ n, P8192802170013995742.a n = A174779 (n + 1)

end A174779

/-! ## A174779.P14338422686508699362

`A157461(n+1)-A153111(n+1)`
-/

namespace A174779.P14338422686508699362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157461 (n + 1) - A153111 (n + 1)

end

end A174779.P14338422686508699362

namespace A174779

/-- `A157461(n+1)-A153111(n+1)` -/
def P14338422686508699362.Spec : Prop :=
  ∀ n, P14338422686508699362.a n = A174779 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14338422686508699362.correct : P14338422686508699362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174779] [A174779.P14338422686508699362.a, A174779.P123232826738054717.a] [A153111, A153111.P13111447201502058640.a, A157461, A157461.P2308746714508906715.a]

end A174779

/-! ## A174779.P3668937498231499107

`2*(∑[A097308(n)]-A253458(n+1))`
-/

namespace A174779.P3668937498231499107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097308 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - A253458 (n + 1))

end

end A174779.P3668937498231499107

namespace A174779

/-- `2*(∑[A097308(n)]-A253458(n+1))` -/
def P3668937498231499107.Spec : Prop :=
  ∀ n, P3668937498231499107.a n = A174779 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3668937498231499107.correct : P3668937498231499107.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174779] [A174779.P3668937498231499107.f1, A174779.P3668937498231499107.a, A174779.P123232826738054717.a] [A097308, A097308.P16571362007131473664.a, A253458, A253458.P8123019171078557188.a]

end A174779

/-! ## A174779.P3692863119759688914

`2*(A253457(n+1)-A253458(n+1))`
-/

namespace A174779.P3692863119759688914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A253457 (n + 1) - A253458 (n + 1))

end

end A174779.P3692863119759688914

namespace A174779

/-- `2*(A253457(n+1)-A253458(n+1))` -/
def P3692863119759688914.Spec : Prop :=
  ∀ n, P3692863119759688914.a n = A174779 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3692863119759688914.correct : P3692863119759688914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174779] [A174779.P3692863119759688914.a, A174779.P123232826738054717.a] [A253457, A253457.P18356821852052065236.a, A253458, A253458.P8123019171078557188.a]

end A174779

/-! ## A174779.P4799474116014979031

`A041071(2*n+1)-2*A041071(2*n)`
-/

namespace A174779.P4799474116014979031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041071 (2 * n + 1) - 2 * A041071 (2 * n)

end

end A174779.P4799474116014979031

namespace A174779

/-- `A041071(2*n+1)-2*A041071(2*n)` -/
def P4799474116014979031.Spec : Prop :=
  ∀ n, P4799474116014979031.a n = A174779 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4799474116014979031.correct : P4799474116014979031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174779] [A174779.P4799474116014979031.a, A174779.P123232826738054717.a] [A041071, A041071.P12381320668189739814.a]

end A174779

/-!
# A174782: Sum of the numerators for computing the fourth moment of the probability mass function for the number of involutions with k 2-cycles in n elements (A000085) assuming equal likelihood.

The programs for A174782, there is no canonical definition to state claims against.
-/

/-! ## A174782.P715260860758513738

`A295342(4^n)%(4^n)`
-/

namespace A174782.P715260860758513738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A295342 (4 ^ n)) (4 ^ n : ℤ)

end

end A174782.P715260860758513738

/-!
# A174783: Expansion of (1+2x-sqrt(1-4x^2))/(2(1-x^2)*sqrt(1-4x^2)).

The programs for A174783, the canonical program `A174783.P10800559810702339464` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174783 has offset 0).

The definition of A174783 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 338 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174783.P10800559810702339464

`∑[A086905(abs(1-n))]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174783

/-- `∑[A086905(abs(1-n))]` -/
def P10800559810702339464.Spec : Prop :=
  ∀ n, P10800559810702339464.a n = A174783 n

theorem P10800559810702339464.correct : P10800559810702339464.Spec := by
  intro n
  simp only [A174783]

end A174783

/-! ## A174783.P6359148770616933820

`A124642(n)-and(1, n+1)`
-/

namespace A174783.P6359148770616933820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124642 n - (Nat.land 1 (n + 1) : ℤ)

end

end A174783.P6359148770616933820

namespace A174783

/-- `A124642(n)-and(1, n+1)` -/
def P6359148770616933820.Spec : Prop :=
  ∀ n, P6359148770616933820.a n = A174783 n

end A174783

/-! ## A174783.P13811133812648891846

`A210736(n)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A174783.P13811133812648891846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A210736 n + a (n - 2)

end

end A174783.P13811133812648891846

namespace A174783

/-- `A210736(n)+a(n-2)` -/
def P13811133812648891846.Spec : Prop :=
  ∀ n, P13811133812648891846.a n = A174783 n

end A174783

/-! ## A174783.P14019745633030552748

`A086905(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A174783.P14019745633030552748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A086905 (n - 1) + a (n - 1)

end

end A174783.P14019745633030552748

namespace A174783

/-- `A086905(n-1)+a(n-1)` -/
def P14019745633030552748.Spec : Prop :=
  ∀ n, P14019745633030552748.a n = A174783 n

end A174783

/-! ## A174783.P1498505051276086382

`A001405(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A174783.P1498505051276086382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A001405 (n - 1) + a (n - 2)

end

end A174783.P1498505051276086382

namespace A174783

/-- `A001405(n-1)+a(n-2)` -/
def P1498505051276086382.Spec : Prop :=
  ∀ n, P1498505051276086382.a n = A174783 n

end A174783

/-! ## A174783.P12033479975983455240

`A124642(n)-A059841(n)`
-/

namespace A174783.P12033479975983455240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124642 n - A059841 n

end

end A174783.P12033479975983455240

namespace A174783

/-- `A124642(n)-A059841(n)` -/
def P12033479975983455240.Spec : Prop :=
  ∀ n, P12033479975983455240.a n = A174783 n

end A174783

/-! ## A174783.P3043239184710698646

`∑[A001405(n)-A086905(n)]`
-/

namespace A174783.P3043239184710698646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n - A086905 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174783.P3043239184710698646

namespace A174783

/-- `∑[A001405(n)-A086905(n)]` -/
def P3043239184710698646.Spec : Prop :=
  ∀ n, P3043239184710698646.a n = A174783 n

end A174783

/-! ## A174783.P5078303287321192380

`(A036256(n)-A086905(n))/2`
-/

namespace A174783.P5078303287321192380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036256 n - A086905 n : ℚ) / 2

end

end A174783.P5078303287321192380

namespace A174783

/-- `(A036256(n)-A086905(n))/2` -/
def P5078303287321192380.Spec : Prop :=
  ∀ n, P5078303287321192380.a n = (A174783 n : ℚ)

end A174783

/-! ## A174783.P17032325312619885340

`A000975(n)-A191394(n)`
-/

namespace A174783.P17032325312619885340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n - A191394 n

end

end A174783.P17032325312619885340

namespace A174783

/-- `A000975(n)-A191394(n)` -/
def P17032325312619885340.Spec : Prop :=
  ∀ n, P17032325312619885340.a n = A174783 n

/-- Found by the tactic `unfold_references`. -/
theorem P17032325312619885340.correct : P17032325312619885340.Spec := by
  intro n
  simp only [A174783, Nat.add_sub_cancel, A174783.P17032325312619885340.a, A174783.P10800559810702339464.f1, A174783.P10800559810702339464.a, A000975, A000975.P3065139855509220403.a, A086905, A086905.P11871838996965489775.f1, A086905.P11871838996965489775.a, A191394, A191394.P2196182716254979201.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A174783

/-! ## A174783.P2803590695798854677

`A000975(n)+A124642(n)-Δ[A000975(n)]`
-/

namespace A174783.P2803590695798854677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n + (A124642 n - (f1 (n + 1) - f1 n))

end

end A174783.P2803590695798854677

namespace A174783

/-- `A000975(n)+A124642(n)-Δ[A000975(n)]` -/
def P2803590695798854677.Spec : Prop :=
  ∀ n, P2803590695798854677.a n = A174783 n

end A174783

/-! ## A174783.P17094862273785774282

`xor(A191394(n)+A000975(n+1), A000225(n+1))`
-/

namespace A174783.P17094862273785774282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A191394 n + A000975 (n + 1)) (A000225 (n + 1))

end

end A174783.P17094862273785774282

namespace A174783

/-- `xor(A191394(n)+A000975(n+1), A000225(n+1))` -/
def P17094862273785774282.Spec : Prop :=
  ∀ n, P17094862273785774282.a n = A174783 n

end A174783

/-!
# A174784: Expansion of x*(1-x+x^3+x^4)/(1+x^6) (Period 12).

The programs for A174784, the canonical program `A174784.P12149605233749751763` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174784 has offset 0).

The definition of A174784 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174784.P12149605233749751763

`ogf((x-x^2+x^4+x^5)/(1+x^6))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174784

/-- `ogf((x-x^2+x^4+x^5)/(1+x^6))` -/
def P12149605233749751763.Spec : Prop :=
  ∀ n, P12149605233749751763.a n = A174784 n

theorem P12149605233749751763.correct : P12149605233749751763.Spec := by
  intro n
  simp only [A174784]

end A174784

/-!
# A174785: Expansion of g.f. (1+2*x-x^2+x^3-x^4-x^5)/(1+x^3)^2.

The programs for A174785, the canonical program `A174785.P9588334725308078340` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174785 has offset 0).

The definition of A174785 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x-x^2+x^3-x^4-x^5)/(1+2x^3+x^6))` (program `A174785.P9588334725308078340`, by `A174785.P9588334725308078340.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174785.P9588334725308078340

`ogf((1+2x-x^2+x^3-x^4-x^5)/(1+2x^3+x^6))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174785

/-- `ogf((1+2x-x^2+x^3-x^4-x^5)/(1+2x^3+x^6))` -/
def P9588334725308078340.Spec : Prop :=
  ∀ n, P9588334725308078340.a n = A174785 n

theorem P9588334725308078340.correct : P9588334725308078340.Spec := by
  intro n
  simp only [A174785]

end A174785

/-! ## A174785.P4510415472968220995

`((n+2)*a(n-1)%n-a(n-2))%(2*n)` with `a(0)=1, a(1)=2`
-/

namespace A174785.P4510415472968220995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.tmod ((n + 2 : ℤ) * Int.tmod (a (n - 1)) (n : ℤ) - a (n - 2)) (2 * n : ℤ)

end

end A174785.P4510415472968220995

namespace A174785

/-- `((n+2)*a(n-1)%n-a(n-2))%(2*n)` -/
def P4510415472968220995.Spec : Prop :=
  ∀ n, P4510415472968220995.a n = A174785 n

end A174785

/-! ## A174785.P9845259001046434279

`A187307(∑[n%3])`
-/

namespace A174785.P9845259001046434279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187307 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A174785.P9845259001046434279

namespace A174785

/-- `A187307(∑[n%3])` -/
def P9845259001046434279.Spec : Prop :=
  ∀ n, P9845259001046434279.a n = A174785 n

end A174785

/-! ## A174785.P9740859769300788154

`A130151(n+1)+n*A131531(n+2)`
-/

namespace A174785.P9740859769300788154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130151 (n + 1) + (n : ℤ) * A131531 (n + 2)

end

end A174785.P9740859769300788154

namespace A174785

/-- `A130151(n+1)+n*A131531(n+2)` -/
def P9740859769300788154.Spec : Prop :=
  ∀ n, P9740859769300788154.a n = A174785 n

end A174785

/-! ## A174785.P10729540430838791643

`A157128(A140282(n))`
-/

namespace A174785.P10729540430838791643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157128 (A140282 n).toNat

end

end A174785.P10729540430838791643

namespace A174785

/-- `A157128(A140282(n))` -/
def P10729540430838791643.Spec : Prop :=
  ∀ n, P10729540430838791643.a n = A174785 n

end A174785

/-!
# A174786: Numbers n congruent to 3 (mod 6) such that n+2 and n+8 are primes.

The programs for A174786, the canonical program `A174786.P6932952363311441244` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174786 has offset 1).

The definition of A174786 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A174786.P14823270081292877774

`6*A307561(n+1)-3`
-/

namespace A174786.P14823270081292877774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A307561 (n + 1) - 3

end

end A174786.P14823270081292877774

namespace A174786

/-- `6*A307561(n+1)-3` -/
def P14823270081292877774.Spec : Prop :=
  ∀ n, P14823270081292877774.a n = A174786 (n + 1)

end A174786

/-! ## A174786.P6932952363311441244

`p?[A003627(n+1)-6]-2`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174786

/-- `p?[A003627(n+1)-6]-2` -/
def P6932952363311441244.Spec : Prop :=
  ∀ n, P6932952363311441244.a n = A174786 (n + 1)

theorem P6932952363311441244.correct : P6932952363311441244.Spec := by
  intro n
  simp only [A174786, Nat.add_sub_cancel]

end A174786

/-! ## A174786.P5921840008838889983

`p?[A007528(n+1)-6]-2`
-/

namespace A174786.P5921840008838889983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007528 (n + 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A174786.P5921840008838889983

namespace A174786

/-- `p?[A007528(n+1)-6]-2` -/
def P5921840008838889983.Spec : Prop :=
  ∀ n, P5921840008838889983.a n = A174786 (n + 1)

end A174786

/-! ## A174786.P13703402394901310537

`p?[A245200(n+3)-7]-2`
-/

namespace A174786.P13703402394901310537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245200 (n + 3) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A174786.P13703402394901310537

namespace A174786

/-- `p?[A245200(n+3)-7]-2` -/
def P13703402394901310537.Spec : Prop :=
  ∀ n, P13703402394901310537.a n = A174786 (n + 1)

end A174786

/-! ## A174786.P10642233650862614968

`record[(A007528(n+2)-8)%A007528(n+1)]`
-/

namespace A174786.P10642233650862614968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007528 (n + 2) - 8) (A007528 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A174786.P10642233650862614968

namespace A174786

/-- `record[(A007528(n+2)-8)%A007528(n+1)]` -/
def P10642233650862614968.Spec : Prop :=
  ∀ n, P10642233650862614968.a n = A174786 (n + 1)

end A174786

/-! ## A174786.P12364582521105797928

`p?[p?[A007494(n)]-6]-2`
-/

namespace A174786.P12364582521105797928
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A174786.P12364582521105797928

namespace A174786

/-- `p?[p?[A007494(n)]-6]-2` -/
def P12364582521105797928.Spec : Prop :=
  ∀ n, P12364582521105797928.a n = A174786 (n + 1)

end A174786

/-! ## A174786.P11791910147500209938

`3*eq[3, A047160(3*n+5)]`
-/

namespace A174786.P11791910147500209938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047160 (3 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A174786.P11791910147500209938

namespace A174786

/-- `3*eq[3, A047160(3*n+5)]` -/
def P11791910147500209938.Spec : Prop :=
  ∀ n, (P11791910147500209938.a n : ℤ) = A174786 (n + 1)

end A174786

/-! ## A174786.P5227850911691587511

`eq[A033559(n+4), A131193(n)]`
-/

namespace A174786.P5227850911691587511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033559 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131193 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A174786.P5227850911691587511

namespace A174786

/-- `eq[A033559(n+4), A131193(n)]` -/
def P5227850911691587511.Spec : Prop :=
  ∀ n, (P5227850911691587511.a n : ℤ) = A174786 (n + 1)

end A174786

/-!
# A174787: Cumulative sums of A174725.

The programs for A174787, there is no canonical definition to state claims against.
-/

/-! ## A174787.P12558875882411059938

`∑[A174725(1+n)]`
-/

namespace A174787.P12558875882411059938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174725 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174787.P12558875882411059938

/-! ## A174787.P12852932825154521808

`A174725(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A174787.P12852932825154521808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A174725 (n + 1) + a (n - 1)

end

end A174787.P12852932825154521808

/-! ## A174787.P13855884793242358233

`∑[A174726(n+1)+∏{e}[n+1, -floor(1/#)]]`
-/

namespace A174787.P13855884793242358233
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174726 (n + 1) + ∏ p ∈ Nat.primeFactors (f2 n), (-⌊1 / (Nat.factorization (f2 n) p : ℚ)⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174787.P13855884793242358233

/-! ## A174787.P16222309673487594500

`∑[A002033(n)-A174726(n+1)]`
-/

namespace A174787.P16222309673487594500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 n - A174726 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174787.P16222309673487594500

/-! ## A174787.P7712990768469776835

`A174788(n+1)+A002321(n+1)`
-/

namespace A174787.P7712990768469776835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174788 (n + 1) + A002321 (n + 1)

end

end A174787.P7712990768469776835

/-! ## A174787.P14385120625154843496

`A025523(n+1)-A174788(n+1)`
-/

namespace A174787.P14385120625154843496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025523 (n + 1) - A174788 (n + 1)

end

end A174787.P14385120625154843496

/-! ## A174787.P13000570589795334947

`∑[A174726(n+1)+A007423(n+1)-1]`
-/

namespace A174787.P13000570589795334947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174726 (n + 1) + (A007423 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174787.P13000570589795334947

/-! ## A174787.P10906391404818654651

`∑[∑{d}[n+1, A007427(#)*A067824((n+1)/#)]]`
-/

namespace A174787.P10906391404818654651
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A007427 d * A067824 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174787.P10906391404818654651

/-! ## A174787.P7034182607077416246

`A025523(n+1)-∑[ceil(A174892(n+1)/2)]`
-/

namespace A174787.P7034182607077416246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A174892 (n + 1) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025523 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174787.P7034182607077416246

/-!
# A174788: Cumulative sums of A174726.

The programs for A174788, there is no canonical definition to state claims against.
-/

/-! ## A174788.P9024158469008210757

`∑[A174726(1+n)]`
-/

namespace A174788.P9024158469008210757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174726 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174788.P9024158469008210757

/-! ## A174788.P17993930605251521623

`A174726(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A174788.P17993930605251521623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A174726 (n + 1) + a (n - 1)

end

end A174788.P17993930605251521623

/-! ## A174788.P4810569611418807164

`∑[A174725(n+1)-∏{e}[n+1, -floor(1/#)]]`
-/

namespace A174788.P4810569611418807164
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174725 (n + 1) - ∏ p ∈ Nat.primeFactors (f2 n), (-⌊1 / (Nat.factorization (f2 n) p : ℚ)⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174788.P4810569611418807164

/-! ## A174788.P14364762177916965164

`∑[A002033(n)-A174725(n+1)]`
-/

namespace A174788.P14364762177916965164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 n - A174725 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174788.P14364762177916965164

/-! ## A174788.P1917917072274312506

`∑[A002033(n)]-A174787(n+1)`
-/

namespace A174788.P1917917072274312506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A174787 (n + 1)

end

end A174788.P1917917072274312506

/-! ## A174788.P7077836967561261943

`A174787(n+1)-A002321(n+1)`
-/

namespace A174788.P7077836967561261943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174787 (n + 1) - A002321 (n + 1)

end

end A174788.P7077836967561261943

/-! ## A174788.P4826318327131365552

`A025523(n+1)-A174787(n+1)`
-/

namespace A174788.P4826318327131365552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025523 (n + 1) - A174787 (n + 1)

end

end A174788.P4826318327131365552

/-! ## A174788.P15474170536910319414

`∑[A174725(n+1)-A008683(n+1)]`
-/

namespace A174788.P15474170536910319414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174725 (n + 1) - A008683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174788.P15474170536910319414

/-! ## A174788.P3073005623405288116

`∑[(A002033(n)-A008683(n+1))/2]`
-/

namespace A174788.P3073005623405288116
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002033 n - A008683 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174788.P3073005623405288116

/-! ## A174788.P3417153651389040792

`∑[(A074206(n+1)-A008683(n+1))/2]`
-/

namespace A174788.P3417153651389040792
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074206 (n + 1) - A008683 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174788.P3417153651389040792

/-! ## A174788.P15482187375797335491

`∑[A004525(A002033(n))]-1`
-/

namespace A174788.P15482187375797335491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A002033 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A174788.P15482187375797335491

/-!
# A174790: Triangle read by rows: T(n,m) = 1 + ((-1 + binomial(n, m))*(n!)^2)/(m!*(n - m)!).

The programs for A174790, the canonical program `A174790.P10006297166459949537` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174790 has offset 0).

The definition of A174790 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174790.P10006297166459949537

`1+(C(row(n), col(n))-1)*row(n)!²/(col(n)!*(row(n)-col(n))!)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174790

/-- `1+(C(row(n), col(n))-1)*row(n)!²/(col(n)!*(row(n)-col(n))!)` -/
def P10006297166459949537.Spec : Prop :=
  ∀ n, P10006297166459949537.a n = (A174790 n : ℚ)

end A174790

/-! ## A174790.P8977408457964312129

`1+(-1+C(row(n), col(n)))*row(n)!²/(col(n)!*(row(n)-col(n))!)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A174790.P8977408457964312129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + ((-1 + (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)) * (Nat.factorial (SequenceMachineLib.triRow n) ^ 2 : ℤ) : ℚ) / (Nat.factorial (SequenceMachineLib.triCol n) * Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ)

end

end A174790.P8977408457964312129

namespace A174790

/-- `1+(-1+C(row(n), col(n)))*row(n)!²/(col(n)!*(row(n)-col(n))!)` -/
def P8977408457964312129.Spec : Prop :=
  ∀ n, P8977408457964312129.a n = (A174790 n : ℚ)

end A174790

/-! ## A174790.P14035934368862858239

`1+(A007318(C(row(n)+1, 2)+col(n))-1)*A001044(row(n))/(A000142(col(n))*A000142(row(n)-col(n)))`
-/

namespace A174790.P14035934368862858239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + ((A007318 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) - 1) * A001044 (SequenceMachineLib.triRow n) : ℚ) / (A000142 (SequenceMachineLib.triCol n) * A000142 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) : ℚ)

end

end A174790.P14035934368862858239

namespace A174790

/-- `1+(A007318(C(row(n)+1, 2)+col(n))-1)*A001044(row(n))/(A000142(col(n))*A000142(row(n)-col(n)))` -/
def P14035934368862858239.Spec : Prop :=
  ∀ n, P14035934368862858239.a n = (A174790 n : ℚ)

end A174790

/-! ## A174790.P789769330789454941

`A174689(n)+1-A174690(n)`
-/

namespace A174790.P789769330789454941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174689 n + (1 - A174690 n)

end

end A174790.P789769330789454941

namespace A174790

/-- `A174689(n)+1-A174690(n)` -/
def P789769330789454941.Spec : Prop :=
  ∀ n, P789769330789454941.a n = A174790 n

end A174790

/-! ## A174790.P10428492186523786925

`A014473(n)*A196347(n)+1`
-/

namespace A174790.P10428492186523786925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n * A196347 n + 1

end

end A174790.P10428492186523786925

namespace A174790

/-- `A014473(n)*A196347(n)+1` -/
def P10428492186523786925.Spec : Prop :=
  ∀ n, P10428492186523786925.a n = A174790 n

end A174790

/-! ## A174790.P263171927968980591

`A007318(n)*(A174690(n)-1)+1`
-/

namespace A174790.P263171927968980591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * (A174690 n - 1) + 1

end

end A174790.P263171927968980591

namespace A174790

/-- `A007318(n)*(A174690(n)-1)+1` -/
def P263171927968980591.Spec : Prop :=
  ∀ n, P263171927968980591.a n = A174790 n

end A174790

/-! ## A174790.P16038462833007220274

`1-A014473(n)*A196347(n)*A057428(n)`
-/

namespace A174790.P16038462833007220274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A014473 n * A196347 n * A057428 n

end

end A174790.P16038462833007220274

namespace A174790

/-- `1-A014473(n)*A196347(n)*A057428(n)` -/
def P16038462833007220274.Spec : Prop :=
  ∀ n, P16038462833007220274.a n = A174790 n

end A174790

/-! ## A174790.P15495300537822413054

`A005408(n)-(2*n-A014473(n)*A196347(n))`
-/

namespace A174790.P15495300537822413054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - ((2 * n : ℤ) - A014473 n * A196347 n)

end

end A174790.P15495300537822413054

namespace A174790

/-- `A005408(n)-(2*n-A014473(n)*A196347(n))` -/
def P15495300537822413054.Spec : Prop :=
  ∀ n, P15495300537822413054.a n = A174790 n

end A174790

/-!
# A174791: Triangle ready by rows: T(n,k) = n! * binomial(n,k) * (Eulerian(n+1,k) - 1) + 1.

The programs for A174791, there is no canonical definition to state claims against.
-/

/-! ## A174791.P13515539585333821663

`A174693(n)+1-A174690(n)`
-/

namespace A174791.P13515539585333821663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174693 n + (1 - A174690 n)

end

end A174791.P13515539585333821663

/-! ## A174791.P6305824401425924129

`(A174691(n)-1)*A007318(n)+1`
-/

namespace A174791.P6305824401425924129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A174691 n - 1) * A007318 n + 1

end

end A174791.P6305824401425924129

/-! ## A174791.P3294038330237815247

`A340432(A128744(n+2))`
-/

namespace A174791.P3294038330237815247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340432 (A128744 (n + 2)).toNat

end

end A174791.P3294038330237815247

/-!
# A174792: Expansion of x*(1 - x^2)/(1 - x + 7*x^2 + x^3).

The programs for A174792, the canonical program `A174792.P6055394577739256998` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174792 has offset 0).

The definition of A174792 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-x^3)/(1-x+7x^2+x^3))` (program `A174792.P6055394577739256998`, by `A174792.P6055394577739256998.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174792.P6055394577739256998

`ogf((x-x^3)/(1-x+7x^2+x^3))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174792

/-- `ogf((x-x^3)/(1-x+7x^2+x^3))` -/
def P6055394577739256998.Spec : Prop :=
  ∀ n, P6055394577739256998.a n = A174792 n

theorem P6055394577739256998.correct : P6055394577739256998.Spec := by
  intro n
  simp only [A174792]

end A174792

/-! ## A174792.P9774537374820801883

`a(n-1)-7*a(n-2)-a(n-3)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=-7`
-/

namespace A174792.P9774537374820801883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, -7] fun n a =>
  a (n - 1) - 7 * a (n - 2) - a (n - 3)

end

end A174792.P9774537374820801883

namespace A174792

/-- `a(n-1)-7*a(n-2)-a(n-3)` -/
def P9774537374820801883.Spec : Prop :=
  ∀ n, P9774537374820801883.a n = A174792 n

/-- Found by the tactic `generating_function`. -/
theorem P9774537374820801883.correct : P9774537374820801883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174792, Nat.add_sub_cancel, A174792.P9774537374820801883.a, A174792.P6055394577739256998.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174792

/-! ## A174792.P1889841848576501847

`A050935(A270545(n)+n)`
-/

namespace A174792.P1889841848576501847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050935 (A270545 n + (n : ℤ)).toNat

end

end A174792.P1889841848576501847

namespace A174792

/-- `A050935(A270545(n)+n)` -/
def P1889841848576501847.Spec : Prop :=
  ∀ n, P1889841848576501847.a n = A174792 n

end A174792

/-!
# A174793: Triangle read by rows: R(n,k) = n mod 2^Omega(k), where Omega( ) is number of prime divisors counted with multiplicity and 1 <= k <= n.

The programs for A174793, the canonical program `A174793.P12417411942468083534` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174793 has offset 1).

The definition of A174793 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)%(2^A001222(col(n)+1))` (program `A174793.P12417411942468083534`, by `A174793.P12417411942468083534.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A174793.P12417411942468083534

`(row(n)+1)%(2^A001222(col(n)+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A174793

/-- `(row(n)+1)%(2^A001222(col(n)+1))` -/
def P12417411942468083534.Spec : Prop :=
  ∀ n, P12417411942468083534.a n = A174793 (n + 1)

theorem P12417411942468083534.correct : P12417411942468083534.Spec := by
  intro n
  simp only [A174793, Nat.add_sub_cancel]

end A174793

/-! ## A174793.P11965247076070438115

`∑[char[∑[n]]]%A061142(1-C(∑[char[∑[n]]], 2)+n)`
-/

namespace A174793.P11965247076070438115
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A061142 (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 : ℤ) + (n : ℤ)).toNat)

end

end A174793.P11965247076070438115

namespace A174793

/-- `∑[char[∑[n]]]%A061142(1-C(∑[char[∑[n]]], 2)+n)` -/
def P11965247076070438115.Spec : Prop :=
  ∀ n, P11965247076070438115.a n = A174793 (n + 1)

end A174793

/-! ## A174793.P7269281007019982747

`∑[char[∑[n]]]%A061142(A002260(n+1))`
-/

namespace A174793.P7269281007019982747
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A061142 (A002260 (n + 1)).toNat)

end

end A174793.P7269281007019982747

namespace A174793

/-- `∑[char[∑[n]]]%A061142(A002260(n+1))` -/
def P7269281007019982747.Spec : Prop :=
  ∀ n, P7269281007019982747.a n = A174793 (n + 1)

end A174793

/-! ## A174793.P3163091316939126794

`A123578(n)%A165872(A002260(n+1))`
-/

namespace A174793.P3163091316939126794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123578 n) (A165872 (A002260 (n + 1)).toNat)

end

end A174793.P3163091316939126794

namespace A174793

/-- `A123578(n)%A165872(A002260(n+1))` -/
def P3163091316939126794.Spec : Prop :=
  ∀ n, P3163091316939126794.a n = A174793 (n + 1)

end A174793

/-! ## A174793.P9635482121618677637

`A002024(n+1)%A061142(A002262(n)+1)`
-/

namespace A174793.P9635482121618677637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002024 (n + 1)) (A061142 (A002262 n + 1).toNat)

end

end A174793.P9635482121618677637

namespace A174793

/-- `A002024(n+1)%A061142(A002262(n)+1)` -/
def P9635482121618677637.Spec : Prop :=
  ∀ n, P9635482121618677637.a n = A174793 (n + 1)

end A174793

/-! ## A174793.P98232526093423162

`A107436(n+1)%A165872(A002260(n+1))`
-/

namespace A174793.P98232526093423162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A107436 (n + 1)) (A165872 (A002260 (n + 1)).toNat)

end

end A174793.P98232526093423162

namespace A174793

/-- `A107436(n+1)%A165872(A002260(n+1))` -/
def P98232526093423162.Spec : Prop :=
  ∀ n, P98232526093423162.a n = A174793 (n + 1)

end A174793

/-!
# A174794: a(0) = 0 and a(n) = (4*n^3 - 12*n^2 + 20*n - 9)/3 for n >= 1.

The programs for A174794, the canonical program `A174794.P3517877612730500993` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A174794 has offset 0).

The definition of A174794 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A174794.P14839094951449786689

`ogf((x+x^2+3x^3+3x^4)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A174794.P14839094951449786689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 3, 3] [1, -4, 6, -4, 1] n

end

end A174794.P14839094951449786689

namespace A174794

/-- `ogf((x+x^2+3x^3+3x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P14839094951449786689.Spec : Prop :=
  ∀ n, P14839094951449786689.a n = A174794 n

/-- Found by the tactic `generating_function`. -/
theorem P14839094951449786689.correct : P14839094951449786689.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A174794, Nat.add_sub_cancel, A174794.P14839094951449786689.a, A174794.P3517877612730500993.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A174794

/-! ## A174794.P3517877612730500993

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=17, a(4)=45`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A174794

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P3517877612730500993.Spec : Prop :=
  ∀ n, P3517877612730500993.a n = A174794 n

theorem P3517877612730500993.correct : P3517877612730500993.Spec := by
  intro n
  simp only [A174794]

end A174794

/-! ## A174794.P13217804129628063904

`∑[∑[a(n-1)+8]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=8`
-/

namespace A174794.P13217804129628063904
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 8] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174794.P13217804129628063904

namespace A174794

/-- `∑[∑[a(n-1)+8]]` -/
def P13217804129628063904.Spec : Prop :=
  ∀ n, (P13217804129628063904.a n : ℤ) = A174794 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13217804129628063904.correct : P13217804129628063904.Spec := by
  sequence_tactic Tactics.keepers_merged [A174794] [A174794.P13217804129628063904.f2, A174794.P13217804129628063904.f1, A174794.P13217804129628063904.a, A174794.P3517877612730500993.a] []

end A174794

/-! ## A174794.P13619666443316865715

`∑[∑[ogf((x+x^2+3x^3+3x^4)/(1-2x+x^2))]]`
-/

namespace A174794.P13619666443316865715
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 3, 3] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174794.P13619666443316865715

namespace A174794

/-- `∑[∑[ogf((x+x^2+3x^3+3x^4)/(1-2x+x^2))]]` -/
def P13619666443316865715.Spec : Prop :=
  ∀ n, P13619666443316865715.a n = A174794 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13619666443316865715.correct : P13619666443316865715.Spec := by
  sequence_tactic Tactics.keepers_merged [A174794] [A174794.P13619666443316865715.f2, A174794.P13619666443316865715.f1, A174794.P13619666443316865715.a, A174794.P3517877612730500993.a] []

end A174794

/-! ## A174794.P12465259376279308583

`(2*n-3)²+a(n-1)+3` with `a(0)=0, a(1)=1`
-/

namespace A174794.P12465259376279308583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((2 * n : ℤ) - 3) ^ 2 + (a (n - 1) + 3)

end

end A174794.P12465259376279308583

namespace A174794

/-- `(2*n-3)²+a(n-1)+3` -/
def P12465259376279308583.Spec : Prop :=
  ∀ n, P12465259376279308583.a n = A174794 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12465259376279308583.correct : P12465259376279308583.Spec := by
  sequence_tactic Tactics.keepers_merged [A174794] [A174794.P12465259376279308583.a, A174794.P3517877612730500993.a] []

end A174794

/-! ## A174794.P16670187516818507125

`a(n-1)+(n-3+n)²+3` with `a(0)=0, a(1)=1`
-/

namespace A174794.P16670187516818507125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (((n : ℤ) - 3 + (n : ℤ)) ^ 2 + 3)

end

end A174794.P16670187516818507125

namespace A174794

/-- `a(n-1)+(n-3+n)²+3` -/
def P16670187516818507125.Spec : Prop :=
  ∀ n, P16670187516818507125.a n = A174794 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16670187516818507125.correct : P16670187516818507125.Spec := by
  sequence_tactic Tactics.keepers_merged [A174794] [A174794.P16670187516818507125.a, A174794.P3517877612730500993.a] []

end A174794

/-! ## A174794.P3598136686132552826

`A059270(A289207(n))+A000330(n)`
-/

namespace A174794.P3598136686132552826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 (A289207 n).toNat + A000330 n

end

end A174794.P3598136686132552826

namespace A174794

/-- `A059270(A289207(n))+A000330(n)` -/
def P3598136686132552826.Spec : Prop :=
  ∀ n, P3598136686132552826.a n = A174794 n

end A174794

/-! ## A174794.P11755101567795965736

`A035597(A004273(n)-n)+A004273(n)`
-/

namespace A174794.P11755101567795965736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035597 (A004273 n - (n : ℤ)).toNat + A004273 n

end

end A174794.P11755101567795965736

namespace A174794

/-- `A035597(A004273(n)-n)+A004273(n)` -/
def P11755101567795965736.Spec : Prop :=
  ∀ n, P11755101567795965736.a n = A174794 n

end A174794

/-! ## A174794.P11869371507332810332

`A004006(A052928(A004273(n)))+n`
-/

namespace A174794.P11869371507332810332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004006 (A052928 (A004273 n).toNat).toNat + (n : ℤ)

end

end A174794.P11869371507332810332

namespace A174794

/-- `A004006(A052928(A004273(n)))+n` -/
def P11869371507332810332.Spec : Prop :=
  ∀ n, P11869371507332810332.a n = A174794 n

end A174794

/-! ## A174794.P8876901326925464090

`A004006(A097141(2*n))+n`
-/

namespace A174794.P8876901326925464090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004006 (A097141 (2 * n)).toNat + (n : ℤ)

end

end A174794.P8876901326925464090

namespace A174794

/-- `A004006(A097141(2*n))+n` -/
def P8876901326925464090.Spec : Prop :=
  ∀ n, P8876901326925464090.a n = A174794 n

end A174794

/-! ## A174794.P14927179718801533922

`A050407(2*n)+A289207(2*n)+A289207(n+1)`
-/

namespace A174794.P14927179718801533922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050407 (2 * n) + (A289207 (2 * n) + A289207 (n + 1))

end

end A174794.P14927179718801533922

namespace A174794

/-- `A050407(2*n)+A289207(2*n)+A289207(n+1)` -/
def P14927179718801533922.Spec : Prop :=
  ∀ n, P14927179718801533922.a n = A174794 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14927179718801533922.correct : P14927179718801533922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A174794] [A174794.P14927179718801533922.a, A174794.P3517877612730500993.a] [A050407, A050407.P1701616867197434212.a, A289207, A289207.P330536298103613015.a]

end A174794

/-! ## A174794.P4259667121959509008

`∑[∑[A274039(A004279(2*n+1))]]`
-/

namespace A174794.P4259667121959509008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274039 (A004279 (2 * n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174794.P4259667121959509008

namespace A174794

/-- `∑[∑[A274039(A004279(2*n+1))]]` -/
def P4259667121959509008.Spec : Prop :=
  ∀ n, P4259667121959509008.a n = A174794 n

end A174794

/-!
# A174795: Number of admissible sequences of order j; related to 5x+1 problem.

The programs for A174795, there is no canonical definition to state claims against.
-/

/-! ## A174795.P16154369122065020953

`A235602(A047043(n+2))`
-/

namespace A174795.P16154369122065020953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235602 (A047043 (n + 2)).toNat

end

end A174795.P16154369122065020953

/-! ## A174795.P6220175270426535129

`A047042(A037442(n+1))`
-/

namespace A174795.P6220175270426535129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047042 (A037442 (n + 1)).toNat

end

end A174795.P6220175270426535129

/-!
# A174796: Number of admissible sequences of order j; related to 7x+1 problem.

The programs for A174796, there is no canonical definition to state claims against.
-/

/-! ## A174796.P5874428578568909962

`A006013(n)-A329425(A052785(n))`
-/

namespace A174796.P5874428578568909962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006013 n - A329425 (A052785 n).toNat

end

end A174796.P5874428578568909962

/-!
# A174797: Numbers n such that both semiprime(n) and semiprime(n+1) are even.

The programs for A174797, there is no canonical definition to state claims against.
-/

/-! ## A174797.P6029856740615051849

`A072000(A328036(1+n))`
-/

namespace A174797.P6029856740615051849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A328036 (1 + n)).toNat

end

end A174797.P6029856740615051849

/-! ## A174797.P175894447321008134

`A058933(A328036(n+1))`
-/

namespace A174797.P175894447321008134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A328036 (n + 1)).toNat

end

end A174797.P175894447321008134

/-! ## A174797.P3751591567464357679

`∩[A115392(n+1)-1, A115392(n+1)]`
-/

namespace A174797.P3751591567464357679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115392 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A174797.P3751591567464357679

/-! ## A174797.P959556645003845493

`A115392(A174798(n+1))`
-/

namespace A174797.P959556645003845493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115392 (A174798 (n + 1)).toNat

end

end A174797.P959556645003845493

/-! ## A174797.P1127659347089104544

`lt[A176570(n+1), A164914(n+1)]+1`
-/

namespace A174797.P1127659347089104544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176570 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164914 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A174797.P1127659347089104544

/-!
# A174798: Numbers n such that 2*prime(n) and 2*prime(n+1) are consecutive semiprimes.

The programs for A174798, there is no canonical definition to state claims against.
-/

/-! ## A174798.P16759489246762349840

`A087794(A174797(1+n))`
-/

namespace A174798.P16759489246762349840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087794 (A174797 (1 + n)).toNat

end

end A174798.P16759489246762349840

/-! ## A174798.P6528834812714415055

`A003963(A328036(1+n))`
-/

namespace A174798.P6528834812714415055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A328036 (1 + n)).toNat

end

end A174798.P6528834812714415055

/-! ## A174798.P9001817896145091728

`A176506(A174797(1+n)+1)`
-/

namespace A174798.P9001817896145091728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176506 (A174797 (1 + n) + 1).toNat

end

end A174798.P9001817896145091728

/-! ## A174798.P6610376709701481255

`A056172(A328036(n+1)+1)`
-/

namespace A174798.P6610376709701481255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (A328036 (n + 1) + 1).toNat

end

end A174798.P6610376709701481255

/-! ## A174798.P14828820083666202258

`A242096(A328036(n+1)+1)`
-/

namespace A174798.P14828820083666202258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242096 (A328036 (n + 1) + 1).toNat

end

end A174798.P14828820083666202258

/-! ## A174798.P3088439084106595822

`A061395(2*A328036(n+1))`
-/

namespace A174798.P3088439084106595822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A328036 (n + 1)).toNat

end

end A174798.P3088439084106595822

/-! ## A174798.P621858786434847048

`A000720(A328036(n+1)/2)`
-/

namespace A174798.P621858786434847048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (SequenceMachineLib.roundAway ((A328036 (n + 1) : ℚ) / 2)).toNat

end

end A174798.P621858786434847048

/-! ## A174798.P9768121963169578031

`A026238(A328036(n+1)/2)`
-/

namespace A174798.P9768121963169578031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (SequenceMachineLib.roundAway ((A328036 (n + 1) : ℚ) / 2)).toNat

end

end A174798.P9768121963169578031

/-! ## A174798.P18279458285856819705

`A055396(A328036(n+1)/2)`
-/

namespace A174798.P18279458285856819705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (SequenceMachineLib.roundAway ((A328036 (n + 1) : ℚ) / 2)).toNat

end

end A174798.P18279458285856819705

/-! ## A174798.P12848277246144787328

`A058933(A328036(n+1)/2)`
-/

namespace A174798.P12848277246144787328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (SequenceMachineLib.roundAway ((A328036 (n + 1) : ℚ) / 2)).toNat

end

end A174798.P12848277246144787328

/-!
# A174799: Partial sums of A051034.

The programs for A174799, there is no canonical definition to state claims against.
-/

/-! ## A174799.P4512313565744347784

`∑[A051034(2+n)]`
-/

namespace A174799.P4512313565744347784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051034 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174799.P4512313565744347784

/-! ## A174799.P383257846527486907

`A051034(n+2)+a(n-1)` with `a(0)=1`
-/

namespace A174799.P383257846527486907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A051034 (n + 2) + a (n - 1)

end

end A174799.P383257846527486907

/-! ## A174799.P7719996439684061152

`∑[A046072(A288814(4+n))]`
-/

namespace A174799.P7719996439684061152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046072 (A288814 (4 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174799.P7719996439684061152

/-! ## A174799.P14723020405037359218

`∑[A072491(A195663(∑[n])+1)]`
-/

namespace A174799.P14723020405037359218
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072491 (A195663 (∑ j ∈ Finset.range (n + 1), f2 j) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174799.P14723020405037359218

/-! ## A174799.P5140901712817537166

`∑[A072491(A195663(∑[n+1]))]`
-/

namespace A174799.P5140901712817537166
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072491 (A195663 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174799.P5140901712817537166

/-! ## A174799.P15323150350825205036

`∑[A334028(10*A049711(n+3))]`
-/

namespace A174799.P15323150350825205036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334028 (10 * A049711 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A174799.P15323150350825205036

