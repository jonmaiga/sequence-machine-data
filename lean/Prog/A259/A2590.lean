import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A259000: Number of (n+2)X(2+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259000, there is no canonical definition to state claims against.
-/

/-! ## A259000.P13835205818208252717

`A259006(∑[n+2])`
-/

namespace A259000.P13835205818208252717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A259000.P13835205818208252717

/-! ## A259000.P10463016860888214272

`record[A259006(A000096(A134478(n)))]`
-/

namespace A259000.P10463016860888214272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (A000096 (A134478 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259000.P10463016860888214272

/-! ## A259000.P11449339306430279083

`record[A259006(A000096(A003963(n+1)))]`
-/

namespace A259000.P11449339306430279083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (A000096 (A003963 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259000.P11449339306430279083

/-! ## A259000.P13779783775815500266

`record[A259006(A000096(A004739(n+1)))]`
-/

namespace A259000.P13779783775815500266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (A000096 (A004739 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259000.P13779783775815500266

/-! ## A259000.P11311243573125028833

`record[A259006(A000096(A032742(n+1)))]`
-/

namespace A259000.P11311243573125028833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (A000096 (A032742 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259000.P11311243573125028833

/-! ## A259000.P2623644215435215533

`record[A259006(A000096(A300250(n+1)))]`
-/

namespace A259000.P2623644215435215533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (A000096 (A300250 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259000.P2623644215435215533

/-!
# A259001: Number of (n+2)X(3+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259001, there is no canonical definition to state claims against.
-/

/-! ## A259001.P13527889393125659035

`A259006(∑[n+3]+1)`
-/

namespace A259001.P13527889393125659035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A259001.P13527889393125659035

/-!
# A259002: Number of (n+2)X(4+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259002, there is no canonical definition to state claims against.
-/

/-! ## A259002.P7694305226013921903

`A259006(∑[n+4]+3)`
-/

namespace A259002.P7694305226013921903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A259002.P7694305226013921903

/-!
# A259003: Number of (n+2)X(5+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259003, there is no canonical definition to state claims against.
-/

/-! ## A259003.P11250008006351030726

`A259006(∑[n+5]+6)`
-/

namespace A259003.P11250008006351030726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A259003.P11250008006351030726

/-!
# A259004: Number of (n+2)X(6+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259004, there is no canonical definition to state claims against.
-/

/-! ## A259004.P10367353390492587871

`A259006((n+4)²-∑[n+1]+1)`
-/

namespace A259004.P10367353390492587871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (((n + 4) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + 1).toNat

end

end A259004.P10367353390492587871

/-! ## A259004.P11026259200377186879

`A259006(eq[8, A258709(n)])%A099542(n+1)²`
-/

namespace A259004.P11026259200377186879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A259006 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A099542 (n + 1) ^ 2)

end

end A259004.P11026259200377186879

/-!
# A259005: Number of (n+2)X(7+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259005, there is no canonical definition to state claims against.
-/

/-! ## A259005.P10803283453707603636

`A259006(∑[n+7]+15)`
-/

namespace A259005.P10803283453707603636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (∑ j ∈ Finset.range (n + 1), f1 j + 15)

end

end A259005.P10803283453707603636

/-!
# A259007: Number of (2+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259007, there is no canonical definition to state claims against.
-/

/-! ## A259007.P5281043814528216844

`A259006(∑[n+1]+2)`
-/

namespace A259007.P5281043814528216844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A259007.P5281043814528216844

/-!
# A259008: Number of (3+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259008, there is no canonical definition to state claims against.
-/

/-! ## A259008.P14499746333109347252

`A259006(∑[n+2]+4)`
-/

namespace A259008.P14499746333109347252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A259008.P14499746333109347252

/-!
# A259009: Number of (4+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259009, there is no canonical definition to state claims against.
-/

/-! ## A259009.P11731369624688110936

`A259006(A052905(n)+9)`
-/

namespace A259009.P11731369624688110936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (A052905 n + 9).toNat

end

end A259009.P11731369624688110936

/-!
# A259010: Number of (5+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259010, there is no canonical definition to state claims against.
-/

/-! ## A259010.P16529001145153232298

`A259006(∑[n+4]+11)`
-/

namespace A259010.P16529001145153232298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A259010.P16529001145153232298

/-!
# A259011: Number of (6+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259011, there is no canonical definition to state claims against.
-/

/-! ## A259011.P1764061115858902744

`A259006(A166136(n+4))`
-/

namespace A259011.P1764061115858902744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (A166136 (n + 4)).toNat

end

end A259011.P1764061115858902744

/-!
# A259012: Number of (7+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two medians of the central row and column plus the two sums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A259012, there is no canonical definition to state claims against.
-/

/-! ## A259012.P17138690470888974864

`A259006(A167614(n+5)+4)`
-/

namespace A259012.P17138690470888974864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259006 (A167614 (n + 5) + 4).toNat

end

end A259012.P17138690470888974864

/-!
# A259013: a(n) is the smallest number of grains of sand placed at the center square of a (2n-1) X (2n-1) table so that some grains drop off the table by the end of the diffusion process.

The programs for A259013, there is no canonical definition to state claims against.
-/

/-! ## A259013.P6078756404378746742

`∑[∑[A182861(A217709(n+1))]]`
-/

namespace A259013.P6078756404378746742
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182861 (A217709 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259013.P6078756404378746742

/-! ## A259013.P14199331584449769310

`4*A180198(A008013(n))`
-/

namespace A259013.P14199331584449769310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A180198 (A008013 n).toNat

end

end A259013.P14199331584449769310

/-!
# A259015: The number of fixed polycubes of size n that span n-4 dimensions.

The programs for A259015, there is no canonical definition to state claims against.
-/

/-! ## A259015.P78891589934524856

`A195739(∑[n+4]+3)`
-/

namespace A259015.P78891589934524856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195739 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A259015.P78891589934524856

/-!
# A259016: A(n,k) = k-th pi-based antiderivative of n; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A259016, there is no canonical definition to state claims against.
-/

/-! ## A259016.P8471297847448142456

`A225541(2*n*A243203(n))`
-/

namespace A259016.P8471297847448142456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225541 (2 * ((n : ℤ) * A243203 n)).toNat

end

end A259016.P8471297847448142456

/-! ## A259016.P6304045165844653501

`A001222(A001095(A129246(n+1)))`
-/

namespace A259016.P6304045165844653501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001095 (A129246 (n + 1)).toNat).toNat

end

end A259016.P6304045165844653501

/-! ## A259016.P4124774024863959150

`A007895(lcm(A001405(n), A248813(n)))`
-/

namespace A259016.P4124774024863959150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (Int.lcm (A001405 n) (A248813 n))

end

end A259016.P4124774024863959150

/-!
# A259020: Numbers k such that k^2 + 1 is a divisorial prime (A258455).

The programs for A259020, there is no canonical definition to state claims against.
-/

/-! ## A259020.P12125244933710726373

`floor(sqrt(A258455(n+2)))`
-/

namespace A259020.P12125244933710726373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A258455 (n + 2))

end

end A259020.P12125244933710726373

/-! ## A259020.P18084235648911964519

`round(sqrt(A258455(n+2)-A010815(n)))`
-/

namespace A259020.P18084235648911964519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A258455 (n + 2) - A010815 n : ℝ))

end

end A259020.P18084235648911964519

/-! ## A259020.P10986963061641761584

`round(sqrt(A258455(n+2)-A015918(n)))`
-/

namespace A259020.P10986963061641761584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A258455 (n + 2) - A015918 n : ℝ))

end

end A259020.P10986963061641761584

/-! ## A259020.P14894849475598631997

`∪[A259021(n+1), A259023(n+1)²]`
-/

namespace A259020.P14894849475598631997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259021 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259023 (n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A259020.P14894849475598631997

/-! ## A259020.P8047324293051117252

`round(sqrt(A258455(n+2)-A000005(n+1)))`
-/

namespace A259020.P8047324293051117252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A258455 (n + 2) - A000005 (n + 1) : ℝ))

end

end A259020.P8047324293051117252

/-!
# A259021: Numbers k such that k^2 = Product_{d|k} d (= A007955(k)) and simultaneously k^2 + 1 is a divisorial prime (A258455).

The programs for A259021, there is no canonical definition to state claims against.
-/

/-! ## A259021.P16809709539374982226

`floor(sqrt(A258896(1+n)))`
-/

namespace A259021.P16809709539374982226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A258896 (1 + n))

end

end A259021.P16809709539374982226

/-! ## A259021.P11299086203841752813

`sqrt(A258896(n+1)-1)`
-/

namespace A259021.P11299086203841752813
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A258896 (n + 1) - 1 : ℝ)

end

end A259021.P11299086203841752813

/-! ## A259021.P10721926327808314729

`floor(sqrt(A052292(n+1)%A004803(n+1)))`
-/

namespace A259021.P10721926327808314729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (Int.tmod (A052292 (n + 1)) (A004803 (n + 1)))

end

end A259021.P10721926327808314729

/-! ## A259021.P2039482018337016091

`A000005(gcd(n, a(n-1))+1)*A052291(n+1)` with `a(0)=1`
-/

namespace A259021.P2039482018337016091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000005 (Int.gcd (n : ℤ) (a (n - 1)) + 1) * A052291 (n + 1)

end

end A259021.P2039482018337016091

/-! ## A259021.P12072757255456863337

`(2*A052291(n+1))%∑[A052291(n+2)]`
-/

namespace A259021.P12072757255456863337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052291 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A052291 (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A259021.P12072757255456863337

/-! ## A259021.P3921792307411463998

`∩[A097381(n+1), A207574(n+1)]`
-/

namespace A259021.P3921792307411463998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207574 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259021.P3921792307411463998

/-! ## A259021.P11249148931054236745

`∩[A118369(n+1), A207574(n+1)]`
-/

namespace A259021.P11249148931054236745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207574 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259021.P11249148931054236745

/-! ## A259021.P2636577472881155350

`∩[A207574(n+1), A268752(n+1)]`
-/

namespace A259021.P2636577472881155350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259021.P2636577472881155350

/-! ## A259021.P1049447655058867941

`∩[A005574(n+1), A207574(n+1)]`
-/

namespace A259021.P1049447655058867941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207574 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259021.P1049447655058867941

/-! ## A259021.P228120268203209332

`A007913(2*A052291(n+1))`
-/

namespace A259021.P228120268203209332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (2 * A052291 (n + 1)).toNat

end

end A259021.P228120268203209332

/-! ## A259021.P16917505981658564957

`filter[A005574(n+1), A354927(#)]`
-/

namespace A259021.P16917505981658564957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A259021.P16917505981658564957

/-! ## A259021.P226033334727583613

`filter[A097381(n+1), A354927(#)]`
-/

namespace A259021.P226033334727583613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097381 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A259021.P226033334727583613

/-! ## A259021.P16540633224891363761

`filter[A118369(n+1), A354927(#)]`
-/

namespace A259021.P16540633224891363761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A259021.P16540633224891363761

/-! ## A259021.P13081255142683073557

`filter[A207574(n+1), A295405(#)]`
-/

namespace A259021.P13081255142683073557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295405 (f1 j).toNat = 1) n)

end

end A259021.P13081255142683073557

/-! ## A259021.P6431150563104913195

`filter[A268752(n+1), A354927(#)]`
-/

namespace A259021.P6431150563104913195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268752 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A259021.P6431150563104913195

/-! ## A259021.P5936431316439853053

`A083346(2*A052291(n+1))`
-/

namespace A259021.P5936431316439853053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083346 (2 * A052291 (n + 1)).toNat

end

end A259021.P5936431316439853053

/-! ## A259021.P16327433694298267995

`A304404(2*A052291(n+1))`
-/

namespace A259021.P16327433694298267995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304404 (2 * A052291 (n + 1)).toNat

end

end A259021.P16327433694298267995

/-! ## A259021.P14525279176879780896

`∩[A088686(n+1), A097381(n+1)]`
-/

namespace A259021.P14525279176879780896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097381 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259021.P14525279176879780896

/-! ## A259021.P18135620670128210468

`∩[A088686(n+1), A118369(n+1)]`
-/

namespace A259021.P18135620670128210468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259021.P18135620670128210468

/-! ## A259021.P15761014997139271418

`filter[A007422(n+1), A295405(#)]`
-/

namespace A259021.P15761014997139271418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295405 (f1 j).toNat = 1) n)

end

end A259021.P15761014997139271418

/-!
# A259022: Period 9 sequence [ 1, -1, -1, 1, 0, -1, 1, 1, -1, ...].

The programs for A259022, the canonical program `A259022.P7120595784233711919` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259022 has offset 0).

The definition of A259022 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259022.P7120595784233711919

`ogf((1-x-x^2+x^3-x^5+x^6+x^7-x^8)/(1-x^9))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259022

/-- `ogf((1-x-x^2+x^3-x^5+x^6+x^7-x^8)/(1-x^9))` -/
def P7120595784233711919.Spec : Prop :=
  ∀ n, P7120595784233711919.a n = A259022 n

theorem P7120595784233711919.correct : P7120595784233711919.Spec := by
  intro n
  simp only [A259022]

end A259022

/-!
# A259023: Numbers n such that Product_{d|n} d = k^2 for some k > n and simultaneously number k^2 + 1 is a divisorial prime (A258455).

The programs for A259023, there is no canonical definition to state claims against.
-/

/-! ## A259023.P14285542842151620885

`∩[A076771(n+1), A118369(n+1)]`
-/

namespace A259023.P14285542842151620885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P14285542842151620885

/-! ## A259023.P3915704461961975065

`∩[2*A009188(n+1), A118369(n+1)]`
-/

namespace A259023.P3915704461961975065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A009188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P3915704461961975065

/-! ## A259023.P6565892797774666146

`∩[A118369(n+1), A282671(n+1)]`
-/

namespace A259023.P6565892797774666146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282671 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P6565892797774666146

/-! ## A259023.P5394993048059283925

`∩[A091375(n+1), A118369(n+1)]`
-/

namespace A259023.P5394993048059283925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P5394993048059283925

/-! ## A259023.P5588700404209381123

`∩[A118369(n+1), A387723(n+1)]`
-/

namespace A259023.P5588700404209381123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P5588700404209381123

/-! ## A259023.P15121173856683129538

`∩[A118369(n+1), A173664(n+1)]`
-/

namespace A259023.P15121173856683129538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173664 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P15121173856683129538

/-! ## A259023.P6441996051039643543

`∩[A118369(n+1), A122181(n+1)]`
-/

namespace A259023.P6441996051039643543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122181 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P6441996051039643543

/-! ## A259023.P11529317540073551386

`∩[A118369(n+1), A376384(n+1)]`
-/

namespace A259023.P11529317540073551386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P11529317540073551386

/-! ## A259023.P4581779502423863050

`∩[A118369(n+1), A119911(n+1)]`
-/

namespace A259023.P4581779502423863050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119911 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P4581779502423863050

/-! ## A259023.P12660122266095380703

`∩[A007624(n+1), A118369(n+1)]`
-/

namespace A259023.P12660122266095380703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P12660122266095380703

/-! ## A259023.P1491246067371738669

`∩[A118369(n+1), A399670(n+1)]`
-/

namespace A259023.P1491246067371738669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P1491246067371738669

/-! ## A259023.P11127421284567437976

`∩[A033942(n+1), A118369(n+1)]`
-/

namespace A259023.P11127421284567437976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P11127421284567437976

/-! ## A259023.P10242527089706344933

`∩[A058080(n+1), A118369(n+1)]`
-/

namespace A259023.P10242527089706344933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P10242527089706344933

/-! ## A259023.P9756221328563196587

`∩[A066423(n+1), A118369(n+1)]`
-/

namespace A259023.P9756221328563196587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P9756221328563196587

/-! ## A259023.P6845559356633185232

`∩[A009188(n+1), A118369(n+1)]`
-/

namespace A259023.P6845559356633185232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259023.P6845559356633185232

/-!
# A259024: a(4*n) = a(n). a(4*n + 2) = 0. a(4*n + 1) = - A259022(n+2). a(4*n + 3) = - A259022(n-2).

The programs for A259024, the canonical program `A259024.P17201124140699928540` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259024 has offset 1).

The definition of A259024 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259024.P16637060649742603449

`Δ[A259029(A028310(n))]+C(2, n+2)`
-/

namespace A259024.P16637060649742603449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.choose 2 (n + 2) : ℤ)

end

end A259024.P16637060649742603449

namespace A259024

/-- `Δ[A259029(A028310(n))]+C(2, n+2)` -/
def P16637060649742603449.Spec : Prop :=
  ∀ n, P16637060649742603449.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P16049626119669934310

`∑{d}[n+1, A113448(#)*A355689((n+1)/#)]`
-/

namespace A259024.P16049626119669934310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A113448 d * A355689 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A259024.P16049626119669934310

namespace A259024

/-- `∑{d}[n+1, A113448(#)*A355689((n+1)/#)]` -/
def P16049626119669934310.Spec : Prop :=
  ∀ n, P16049626119669934310.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P6966573220430532132

`A000007(n)+Δ[A259029(A028310(n))]`
-/

namespace A259024.P6966573220430532132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A259024.P6966573220430532132

namespace A259024

/-- `A000007(n)+Δ[A259029(A028310(n))]` -/
def P6966573220430532132.Spec : Prop :=
  ∀ n, P6966573220430532132.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P8641199781959093832

`Δ[A259029(A028310(n))+A040000(n)]`
-/

namespace A259024.P8641199781959093832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259024.P8641199781959093832

namespace A259024

/-- `Δ[A259029(A028310(n))+A040000(n)]` -/
def P8641199781959093832.Spec : Prop :=
  ∀ n, P8641199781959093832.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P8162278078001815936

`Δ[A259029(A028310(n))]^A002487(n)`
-/

namespace A259024.P8162278078001815936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A002487 n : ℤ)

end

end A259024.P8162278078001815936

namespace A259024

/-- `Δ[A259029(A028310(n))]^A002487(n)` -/
def P8162278078001815936.Spec : Prop :=
  ∀ n, P8162278078001815936.a n = (A259024 (n + 1) : ℚ)

end A259024

/-! ## A259024.P15977273717577651632

`Δ[A259029(A028310(n))]^A004200(n)`
-/

namespace A259024.P15977273717577651632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A004200 n : ℤ)

end

end A259024.P15977273717577651632

namespace A259024

/-- `Δ[A259029(A028310(n))]^A004200(n)` -/
def P15977273717577651632.Spec : Prop :=
  ∀ n, P15977273717577651632.a n = (A259024 (n + 1) : ℚ)

end A259024

/-! ## A259024.P13318321330239535204

`Δ[A259029(A028310(n))]^A004273(n)`
-/

namespace A259024.P13318321330239535204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A004273 n : ℤ)

end

end A259024.P13318321330239535204

namespace A259024

/-- `Δ[A259029(A028310(n))]^A004273(n)` -/
def P13318321330239535204.Spec : Prop :=
  ∀ n, P13318321330239535204.a n = (A259024 (n + 1) : ℚ)

end A259024

/-! ## A259024.P12198595069439964760

`Δ[A259029(A028310(n))]^A004396(n)`
-/

namespace A259024.P12198595069439964760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A004396 n : ℤ)

end

end A259024.P12198595069439964760

namespace A259024

/-- `Δ[A259029(A028310(n))]^A004396(n)` -/
def P12198595069439964760.Spec : Prop :=
  ∀ n, P12198595069439964760.a n = (A259024 (n + 1) : ℚ)

end A259024

/-! ## A259024.P17201124140699928540

`A084091(n+1)-A084091(A175676(n+1))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A259024

/-- `A084091(n+1)-A084091(A175676(n+1))` -/
def P17201124140699928540.Spec : Prop :=
  ∀ n, P17201124140699928540.a n = A259024 (n + 1)

theorem P17201124140699928540.correct : P17201124140699928540.Spec := by
  intro n
  simp only [A259024, Nat.add_sub_cancel]

end A259024

/-! ## A259024.P15508336260540650703

`A259029(n+1)+A000007(n)-A259029(A028310(n))`
-/

namespace A259024.P15508336260540650703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (n + 1) + (A000007 n - A259029 (A028310 n).toNat)

end

end A259024.P15508336260540650703

namespace A259024

/-- `A259029(n+1)+A000007(n)-A259029(A028310(n))` -/
def P15508336260540650703.Spec : Prop :=
  ∀ n, P15508336260540650703.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P4627801016351363943

`A259029(n+1)+A057428(n)*A259029(A028310(n))`
-/

namespace A259024.P4627801016351363943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (n + 1) + A057428 n * A259029 (A028310 n).toNat

end

end A259024.P4627801016351363943

namespace A259024

/-- `A259029(n+1)+A057428(n)*A259029(A028310(n))` -/
def P4627801016351363943.Spec : Prop :=
  ∀ n, P4627801016351363943.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P2284300757310767549

`A259029(n+1)-A057427(n)*A259029(A028310(n))`
-/

namespace A259024.P2284300757310767549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (n + 1) - A057427 n * A259029 (A028310 n).toNat

end

end A259024.P2284300757310767549

namespace A259024

/-- `A259029(n+1)-A057427(n)*A259029(A028310(n))` -/
def P2284300757310767549.Spec : Prop :=
  ∀ n, P2284300757310767549.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P8909223159869572662

`Δ[A259029(A028310(n))+A057427(n)]`
-/

namespace A259024.P8909223159869572662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259024.P8909223159869572662

namespace A259024

/-- `Δ[A259029(A028310(n))+A057427(n)]` -/
def P8909223159869572662.Spec : Prop :=
  ∀ n, P8909223159869572662.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P9922862855930984738

`Δ[A259029(A028310(n))-A057428(n)]`
-/

namespace A259024.P9922862855930984738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A028310 n).toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259024.P9922862855930984738

namespace A259024

/-- `Δ[A259029(A028310(n))-A057428(n)]` -/
def P9922862855930984738.Spec : Prop :=
  ∀ n, P9922862855930984738.a n = A259024 (n + 1)

end A259024

/-! ## A259024.P6388154547806436717

`A102283(A357872(n+1))`
-/

namespace A259024.P6388154547806436717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 (A357872 (n + 1)).toNat

end

end A259024.P6388154547806436717

namespace A259024

/-- `A102283(A357872(n+1))` -/
def P6388154547806436717.Spec : Prop :=
  ∀ n, P6388154547806436717.a n = A259024 (n + 1)

end A259024

/-!
# A259025: Numbers k such that k is the average of four consecutive primes k-11, k-1, k+1 and k+11.

The programs for A259025, there is no canonical definition to state claims against.
-/

/-! ## A259025.P13303447816478209549

`A052376(n+1)+11`
-/

namespace A259025.P13303447816478209549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052376 (n + 1) + 11

end

end A259025.P13303447816478209549

/-! ## A259025.P14393657604010041674

`∩[A031928(n+1)-1, A256753(n+1)]`
-/

namespace A259025.P14393657604010041674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031928 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259025.P14393657604010041674

/-! ## A259025.P11831867100713943844

`A354363(A052376(n+1))`
-/

namespace A259025.P11831867100713943844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354363 (A052376 (n + 1)).toNat

end

end A259025.P11831867100713943844

/-! ## A259025.P3234680366508494825

`∩[A256753(n+1), A354363(A031928(n+1))]`
-/

namespace A259025.P3234680366508494825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256753 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354363 (A031928 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259025.P3234680366508494825

/-! ## A259025.P6119237349403629297

`A269360(A052376(n+1))`
-/

namespace A259025.P6119237349403629297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269360 (A052376 (n + 1)).toNat

end

end A259025.P6119237349403629297

/-!
# A259029: Partial sums of A259024.

The programs for A259029, the canonical program `A259029.P15918626079212210067` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259029 has offset 1).

The definition of A259029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259029.P2953422941118746673

`∑[A259024(1+n)]`
-/

namespace A259029.P2953422941118746673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259024 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259029.P2953422941118746673

namespace A259029

/-- `∑[A259024(1+n)]` -/
def P2953422941118746673.Spec : Prop :=
  ∀ n, P2953422941118746673.a n = A259029 (n + 1)

end A259029

/-! ## A259029.P8957623227506717352

`A259024(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A259029.P8957623227506717352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A259024 (n + 1) + a (n - 1)

end

end A259029.P8957623227506717352

namespace A259029

/-- `A259024(n+1)+a(n-1)` -/
def P8957623227506717352.Spec : Prop :=
  ∀ n, P8957623227506717352.a n = A259029 (n + 1)

end A259029

/-! ## A259029.P15918626079212210067

`∑[∑{d}[n+1, A113448(#)*A355689((n+1)/#)]]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A259029

/-- `∑[∑{d}[n+1, A113448(#)*A355689((n+1)/#)]]` -/
def P15918626079212210067.Spec : Prop :=
  ∀ n, P15918626079212210067.a n = A259029 (n + 1)

theorem P15918626079212210067.correct : P15918626079212210067.Spec := by
  intro n
  simp only [A259029, Nat.add_sub_cancel]

end A259029

/-! ## A259029.P6608960344008965163

`∑[A084091(n+1)-A084091(A175676(n+1))]`
-/

namespace A259029.P6608960344008965163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084091 (n + 1) - A084091 (A175676 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259029.P6608960344008965163

namespace A259029

/-- `∑[A084091(n+1)-A084091(A175676(n+1))]` -/
def P6608960344008965163.Spec : Prop :=
  ∀ n, P6608960344008965163.a n = A259029 (n + 1)

end A259029

/-!
# A259030: a(n) is multiplicative with a(2^e) = -(1 - (-1)^e) / 2 if e > 0, a(p^e) = Kronecker(5, p)^e if p > 2.

The programs for A259030, the canonical program `A259030.P661161244229555766` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259030 has offset 1).

The definition of A259030 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2500 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259030.P661161244229555766

`A080891(A259445(n+1)+A065883(3*(n+1)))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A259030

/-- `A080891(A259445(n+1)+A065883(3*(n+1)))` -/
def P661161244229555766.Spec : Prop :=
  ∀ n, P661161244229555766.a n = A259030 (n + 1)

theorem P661161244229555766.correct : P661161244229555766.Spec := by
  intro n
  simp only [A259030, Nat.add_sub_cancel]

end A259030

/-! ## A259030.P12411318576916114947

`A091337(A250120(2*(n+1))*A350388(n+1))`
-/

namespace A259030.P12411318576916114947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (A250120 (2 * (n + 1)) * A350388 (n + 1)).toNat

end

end A259030.P12411318576916114947

namespace A259030

/-- `A091337(A250120(2*(n+1))*A350388(n+1))` -/
def P12411318576916114947.Spec : Prop :=
  ∀ n, P12411318576916114947.a n = A259030 (n + 1)

end A259030

/-! ## A259030.P10140081020887770192

`A259024(A037468(∑[A000124(n)]))`
-/

namespace A259030.P10140081020887770192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259024 (A037468 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A259030.P10140081020887770192

namespace A259030

/-- `A259024(A037468(∑[A000124(n)]))` -/
def P10140081020887770192.Spec : Prop :=
  ∀ n, P10140081020887770192.a n = A259030 (n + 1)

end A259030

/-! ## A259030.P2850510348224537758

`A008683(A049978(n+1)+char[2])`
-/

namespace A259030.P2850510348224537758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A049978 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A259030.P2850510348224537758

namespace A259030

/-- `A008683(A049978(n+1)+char[2])` -/
def P2850510348224537758.Spec : Prop :=
  ∀ n, P2850510348224537758.a n = A259030 (n + 1)

end A259030

/-! ## A259030.P3243116918234652176

`A129407(A047880(n))`
-/

namespace A259030.P3243116918234652176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129407 (A047880 n).toNat

end

end A259030.P3243116918234652176

namespace A259030

/-- `A129407(A047880(n))` -/
def P3243116918234652176.Spec : Prop :=
  ∀ n, P3243116918234652176.a n = A259030 (n + 1)

end A259030

/-!
# A259031: Smallest m such that |A259029(m)| = n.

The programs for A259031, there is no canonical definition to state claims against.
-/

/-! ## A259031.P9533770060936646489

`4^n*a(C(2, n))` with `a(0)=3, a(1)=1`
-/

namespace A259031.P9533770060936646489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n a =>
  4 ^ n * a (Nat.choose 2 n)

end

end A259031.P9533770060936646489

/-! ## A259031.P3053994566875459375

`lcm(3, 4*a(n-1))` with `a(0)=3, a(1)=1, a(2)=16`
-/

namespace A259031.P3053994566875459375
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 1, 16] fun n a =>
  Nat.lcm 3 (4 * a (n - 1))

end

end A259031.P3053994566875459375

/-! ## A259031.P17747856700298594307

`4^n*a(floor(2/n))` with `a(0)=3, a(1)=1`
-/

namespace A259031.P17747856700298594307
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n a =>
  4 ^ n * a ⌊2 / (n : ℚ)⌋.toNat

end

end A259031.P17747856700298594307

/-! ## A259031.P1701051852865428960

`12*a(n-1)/3` with `a(0)=3, a(1)=1, a(2)=16, a(3)=192`
-/

namespace A259031.P1701051852865428960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 1, 16, 192] fun n a =>
  12 * a (n - 1) / 3

end

end A259031.P1701051852865428960

/-! ## A259031.P1140561397633097125

`a(C(2, n))*A000079(n)²` with `a(0)=3, a(1)=1`
-/

namespace A259031.P1140561397633097125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n a =>
  a (Nat.choose 2 n) * A000079 n ^ 2

end

end A259031.P1140561397633097125

/-!
# A259032: Numbers k such that digital root of k is 2*(digital root of k-th prime).

The programs for A259032, there is no canonical definition to state claims against.
-/

/-! ## A259032.P131009387413532982

`eq[2*A010878(A008578(n+1)), A010878(n)]`
-/

namespace A259032.P131009387413532982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A010878 (A008578 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010878 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259032.P131009387413532982

/-! ## A259032.P8796450505044708742

`eq[2*A010888(A008578(n+1)), A010888(n)]`
-/

namespace A259032.P8796450505044708742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A010888 (A008578 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010888 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259032.P8796450505044708742

/-!
# A259033: Expansion of psi(x^3)^2 * f(-x^2)^4 / f(-x)^6 in powers of where psi(), f() are Ramanujan theta function.

The programs for A259033, there is no canonical definition to state claims against.
-/

/-! ## A259033.P10422890352845079633

`A263528(3*n+2)`
-/

namespace A259033.P10422890352845079633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263528 (3 * n + 2)

end

end A259033.P10422890352845079633

/-! ## A259033.P14602923525408755160

`A260150(2*n+1)/4`
-/

namespace A259033.P14602923525408755160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260150 (2 * n + 1) : ℚ) / 4

end

end A259033.P14602923525408755160

/-! ## A259033.P5633900469229537727

`A261203(A016789(n))/4`
-/

namespace A259033.P5633900469229537727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261203 (A016789 n).toNat : ℚ) / 4

end

end A259033.P5633900469229537727

/-! ## A259033.P9948575303889626759

`-(A261369(2*n+1)/2)`
-/

namespace A259033.P9948575303889626759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A261369 (2 * n + 1) : ℚ) / 2)

end

end A259033.P9948575303889626759

/-! ## A259033.P3276238648181584428

`A261156(A016969(n))/8`
-/

namespace A259033.P3276238648181584428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261156 (A016969 n).toNat : ℚ) / 8

end

end A259033.P3276238648181584428

/-!
# A259035: Partial sums of A073602.

The programs for A259035, there is no canonical definition to state claims against.
-/

/-! ## A259035.P17540743381664349583

`A258052(n+1)*A000040(n+1)`
-/

namespace A259035.P17540743381664349583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258052 (n + 1) * A000040 (n + 1)

end

end A259035.P17540743381664349583

/-! ## A259035.P16818238571570879320

`∑[A073602(1+n)]`
-/

namespace A259035.P16818238571570879320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073602 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259035.P16818238571570879320

/-! ## A259035.P1984309009798032974

`Δ[A007504(n)]*A258052(n+1)`
-/

namespace A259035.P1984309009798032974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A258052 (n + 1)

end

end A259035.P1984309009798032974

/-! ## A259035.P18278679147942896619

`p?[A258076(n)]*A258052(n+1)`
-/

namespace A259035.P18278679147942896619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258076 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A258052 (n + 1)

end

end A259035.P18278679147942896619

/-! ## A259035.P3640764530726903072

`p?[A258078(n)]*A258052(n+1)`
-/

namespace A259035.P3640764530726903072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258078 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A258052 (n + 1)

end

end A259035.P3640764530726903072

/-!
# A259036: Smallest divisor of n^2+1 >= sqrt(n^2+1).

The programs for A259036, there is no canonical definition to state claims against.
-/

/-! ## A259036.P13701610705503534095

`A033677(A002522(n))`
-/

namespace A259036.P13701610705503534095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A002522 n).toNat

end

end A259036.P13701610705503534095

/-! ## A259036.P15826974005703634335

`A002522(n)/A152823(round(sqrt(n²+1)))`
-/

namespace A259036.P15826974005703634335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002522 n : ℚ) / (A152823 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ)

end

end A259036.P15826974005703634335

/-! ## A259036.P7761546184109908811

`A033677(fp[sqrt(n)])`
-/

namespace A259036.P7761546184109908811
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0)

end

end A259036.P7761546184109908811

/-! ## A259036.P17473768690545008371

`A140271(fp[sqrt(n)])`
-/

namespace A259036.P17473768690545008371
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140271 (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0)

end

end A259036.P17473768690545008371

/-! ## A259036.P13839093463995783758

`A382493(1+n²)+1`
-/

namespace A259036.P13839093463995783758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382493 (1 + n ^ 2) + 1

end

end A259036.P13839093463995783758

/-! ## A259036.P13882574599158519787

`A162348(2*(1+n²))`
-/

namespace A259036.P13882574599158519787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (2 * (1 + n ^ 2))

end

end A259036.P13882574599158519787

/-! ## A259036.P2968909395903307138

`(n²+1)/A033676(n²+1)`
-/

namespace A259036.P2968909395903307138
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 1 : ℚ) / (A033676 (n ^ 2 + 1) : ℚ)

end

end A259036.P2968909395903307138

/-! ## A259036.P7099967963059139928

`(n²+1)/A060775(n²+1)`
-/

namespace A259036.P7099967963059139928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 1 : ℚ) / (A060775 (n ^ 2 + 1) : ℚ)

end

end A259036.P7099967963059139928

/-! ## A259036.P13499151696608615027

`∏{e}[A000040(n+1), A033677(A000290(n)+#)]`
-/

namespace A259036.P13499151696608615027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A033677 (A000290 n + (Nat.factorization (f1 n).natAbs p : ℤ)).toNat

end

end A259036.P13499151696608615027

/-!
# A259037: Non-unitary amicable numbers.

The programs for A259037, there is no canonical definition to state claims against.
-/

/-! ## A259037.P1290999097675739775

`∪[A259038(n+1), A048146(A259038(n+1))]`
-/

namespace A259037.P1290999097675739775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (A259038 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A259037.P1290999097675739775

/-! ## A259037.P4674395945310024929

`filter[A329884(n+2), A188433(#)]`
-/

namespace A259037.P4674395945310024929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329884 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188433 (f1 j).toNat = 1) n)

end

end A259037.P4674395945310024929

/-! ## A259037.P17587665960861534800

`∪[A259038(n+1), A087156(A259039(n+1))]`
-/

namespace A259037.P17587665960861534800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087156 (A259039 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A259037.P17587665960861534800

/-!
# A259038: Smaller of a non-unitary amicable pair.

The programs for A259038, there is no canonical definition to state claims against.
-/

/-! ## A259038.P12231329040065663386

`∩[A259037(n+1), A335196(n+1)]`
-/

namespace A259038.P12231329040065663386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335196 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259038.P12231329040065663386

/-! ## A259038.P17688450303266959830

`∩[A329884(n+1), A335196(n+1)]`
-/

namespace A259038.P17688450303266959830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335196 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A259038.P17688450303266959830

/-! ## A259038.P14348068198231202377

`A048146(A259039(n+1))`
-/

namespace A259038.P14348068198231202377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (A259039 (n + 1)).toNat

end

end A259038.P14348068198231202377

/-! ## A259038.P17528317955255612235

`A259037(abs(Δ[n*∏{digits}[n, #]]))`
-/

namespace A259038.P17528317955255612235
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).prod

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259037 |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|.toNat

end

end A259038.P17528317955255612235

/-!
# A259039: Larger of a non-unitary amicable pair.

The programs for A259039, there is no canonical definition to state claims against.
-/

/-! ## A259039.P13614115393625791395

`A048146(A259038(n+1))`
-/

namespace A259039.P13614115393625791395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (A259038 (n + 1)).toNat

end

end A259039.P13614115393625791395

/-! ## A259039.P9927435432693919971

`record[A048146(A259037(n+1))]`
-/

namespace A259039.P9927435432693919971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (A259037 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259039.P9927435432693919971

/-! ## A259039.P129047384330818765

`A259037(A029731(n+3)+n)`
-/

namespace A259039.P129047384330818765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259037 (A029731 (n + 3) + (n : ℤ)).toNat

end

end A259039.P129047384330818765

/-! ## A259039.P7979577953969065314

`A329884(A060151(3*n+5)%A218207(n+5))`
-/

namespace A259039.P7979577953969065314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329884 (Int.tmod (A060151 (3 * n + 5)) (A218207 (n + 5))).toNat

end

end A259039.P7979577953969065314

/-!
# A259040: Numbers k such that digital root of k is 3*(digital root of k-th prime).

The programs for A259040, there is no canonical definition to state claims against.
-/

/-! ## A259040.P15664978762670067696

`eq[3*A010888(A008578(1+n)), A010888(n)]`
-/

namespace A259040.P15664978762670067696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A010888 (A008578 (1 + n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010888 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A259040.P15664978762670067696

/-!
# A259042: Period 8 sequence [0, 1, 1, 1, 2, 1, 1, 1, ...].

The programs for A259042, the canonical program `A259042.P2693544731725615247` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259042 has offset 0).

The definition of A259042 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259042.P2693544731725615247

`ogf((x+x^4)/(1-x+x^4-x^5))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259042

/-- `ogf((x+x^4)/(1-x+x^4-x^5))` -/
def P2693544731725615247.Spec : Prop :=
  ∀ n, P2693544731725615247.a n = A259042 n

theorem P2693544731725615247.correct : P2693544731725615247.Spec := by
  intro n
  simp only [A259042]

end A259042

/-!
# A259043: a(n) = if n < 10 then n else a(floor(n/10) + n mod 10) + n mod 10.

The programs for A259043, the canonical program `A259043.P2463092962191859036` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259043 has offset 0).

The definition of A259043 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(floor(n/10)+n%10)+n%10` (program `A259043.P2463092962191859036`, by `A259043.P2463092962191859036.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259043.P2463092962191859036

`a(floor(n/10)+n%10)+n%10` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=5, a(6)=6, a(7)=7, a(8)=8, a(9)=9`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259043

/-- `a(floor(n/10)+n%10)+n%10` -/
def P2463092962191859036.Spec : Prop :=
  ∀ n, (P2463092962191859036.a n : ℤ) = A259043 n

theorem P2463092962191859036.correct : P2463092962191859036.Spec := by
  intro n
  simp only [A259043]

end A259043

/-! ## A259043.P198756491048115264

`A217928(A247107(n))`
-/

namespace A259043.P198756491048115264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217928 (A247107 n).toNat

end

end A259043.P198756491048115264

namespace A259043

/-- `A217928(A247107(n))` -/
def P198756491048115264.Spec : Prop :=
  ∀ n, P198756491048115264.a n = A259043 n

end A259043

/-!
# A259044: Period 8 sequence [ 0, 1, 0, 1, 1, 1, 0, 1, ...].

The programs for A259044, the canonical program `A259044.P874145854315701552` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259044 has offset 0).

The definition of A259044 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259044.P874145854315701552

`ogf((x+x^3+x^4+x^5+x^7)/(1-x^8))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259044

/-- `ogf((x+x^3+x^4+x^5+x^7)/(1-x^8))` -/
def P874145854315701552.Spec : Prop :=
  ∀ n, P874145854315701552.a n = A259044 n

theorem P874145854315701552.correct : P874145854315701552.Spec := by
  intro n
  simp only [A259044]

end A259044

/-!
# A259046: Smallest m such that A259043(m) = n.

The programs for A259046, there is no canonical definition to state claims against.
-/

/-! ## A259046.P1938373620364289521

`fo[A259043(n)]`
-/

namespace A259046.P1938373620364289521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259043 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A259046.P1938373620364289521

/-!
# A259048: u(1) = v(1) = 1, u(n) = u(n-1) + v(n-1), v(n) = u(n-1)^2 + v(n-1)^2, a(n) = u(n).

The programs for A259048, the canonical program `A259048.P12472016699539820263` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259048 has offset 1).

The definition of A259048 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259048.P12472016699539820263

`a(n-1)²+a(n-1)-2*a(n-1)*a(n-2)+2*a(n-2)²` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259048

/-- `a(n-1)²+a(n-1)-2*a(n-1)*a(n-2)+2*a(n-2)²` -/
def P12472016699539820263.Spec : Prop :=
  ∀ n, P12472016699539820263.a n = A259048 (n + 1)

theorem P12472016699539820263.correct : P12472016699539820263.Spec := by
  intro n
  simp only [A259048, Nat.add_sub_cancel]

end A259048

/-!
# A259049: Number of self-complementary plane partitions in a (2n)-cube.

The programs for A259049, there is no canonical definition to state claims against.
-/

/-! ## A259049.P6931647939194885157

`A008793(n)²`
-/

namespace A259049.P6931647939194885157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008793 n ^ 2

end

end A259049.P6931647939194885157

/-! ## A259049.P7071538626255691912

`A120258(∑[4*n])²`
-/

namespace A259049.P7071538626255691912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120258 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A259049.P7071538626255691912

/-! ## A259049.P6802830883819735447

`A059475(n)*A059476(n)`
-/

namespace A259049.P6802830883819735447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059475 n * A059476 n

end

end A259049.P6802830883819735447

/-! ## A259049.P14092577172235668435

`(A006366(n)*A049503(n))²`
-/

namespace A259049.P14092577172235668435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006366 n * A049503 n) ^ 2

end

end A259049.P14092577172235668435

/-! ## A259049.P13888055763604429615

`(A005130(n)*A059475(n))²`
-/

namespace A259049.P13888055763604429615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005130 n * A059475 n) ^ 2

end

end A259049.P13888055763604429615

/-!
# A259050: Numbers k such that 3*R_k + 10^k - 2 is prime, where R_k = 11...11 is the repunit (A002275) of length k.

The programs for A259050, there is no canonical definition to state claims against.
-/

/-! ## A259050.P10673884926201052417

`A056244(n+1)+1`
-/

namespace A259050.P10673884926201052417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056244 (n + 1) + 1

end

end A259050.P10673884926201052417

/-! ## A259050.P17374659795293119607

`A082697(A028310(n))-A054977(n)`
-/

namespace A259050.P17374659795293119607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082697 (A028310 n).toNat - A054977 n

end

end A259050.P17374659795293119607

/-! ## A259050.P6330082354967492976

`record[A056244(A070939(n))-A321804(n)]`
-/

namespace A259050.P6330082354967492976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056244 (A070939 n).toNat - A321804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259050.P6330082354967492976

/-!
# A259051: Triangle T(n,m) for the number of ways to put n stones into an m X n square grid such that each of the m rows contains at least one stone.

The programs for A259051, there is no canonical definition to state claims against.
-/

/-! ## A259051.P2259800530806454895

`A258371(C(row(n)+1, 2)+col(n)+1)/C(row(n)+1, col(n)+1)`
-/

namespace A259051.P2259800530806454895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258371 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1)) : ℚ) / (Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n + 1) : ℚ)

end

end A259051.P2259800530806454895

/-! ## A259051.P12941311794483259204

`A258371(n+1)/A135278(n)`
-/

namespace A259051.P12941311794483259204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258371 (n + 1) : ℚ) / (A135278 n : ℚ)

end

end A259051.P12941311794483259204

/-! ## A259051.P10418809201586744858

`A258371(n+1)/A074909(n+1)`
-/

namespace A259051.P10418809201586744858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258371 (n + 1) : ℚ) / (A074909 (n + 1) : ℚ)

end

end A259051.P10418809201586744858

/-! ## A259051.P12005916233797902751

`A258371(n+1)/A007318(A014132(n+1))`
-/

namespace A259051.P12005916233797902751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258371 (n + 1) : ℚ) / (A007318 (A014132 (n + 1)).toNat : ℚ)

end

end A259051.P12005916233797902751

/-! ## A259051.P7956969453704006772

`abs(A140756(n+1)/A003506(n+1)*A258371(n+1))`
-/

namespace A259051.P7956969453704006772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A140756 (n + 1) : ℚ) / (A003506 (n + 1) : ℚ) * (A258371 (n + 1) : ℚ)|

end

end A259051.P7956969453704006772

/-! ## A259051.P4457265091724608757

`A258371(n+1)/A003506(n+1)*A000005(A059268(n))`
-/

namespace A259051.P4457265091724608757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258371 (n + 1) : ℚ) / (A003506 (n + 1) : ℚ) * (A000005 (A059268 n).toNat : ℚ)

end

end A259051.P4457265091724608757

/-!
# A259054: a(n) = 4*n^2 - 4*n + 19, n >= 1.

The programs for A259054, the canonical program `A259054.P1873933039071315874` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259054 has offset 1).

The definition of A259054 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(n+1)²-4*(n+1)+19` (program `A259054.P1873933039071315874`, by `A259054.P1873933039071315874.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259054.P12125196673273328464

`ogf((19-30x+19x^2)/(1-3x+3x^2-x^3))`
-/

namespace A259054.P12125196673273328464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [19, -30, 19] [1, -3, 3, -1] n

end

end A259054.P12125196673273328464

namespace A259054

/-- `ogf((19-30x+19x^2)/(1-3x+3x^2-x^3))` -/
def P12125196673273328464.Spec : Prop :=
  ∀ n, P12125196673273328464.a n = A259054 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12125196673273328464.correct : P12125196673273328464.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259054, Nat.add_sub_cancel, A259054.P12125196673273328464.a, A259054.P1873933039071315874.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259054

/-! ## A259054.P1873933039071315874

`4*(n+1)²-4*(n+1)+19`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259054

/-- `4*(n+1)²-4*(n+1)+19` -/
def P1873933039071315874.Spec : Prop :=
  ∀ n, P1873933039071315874.a n = A259054 (n + 1)

theorem P1873933039071315874.correct : P1873933039071315874.Spec := by
  intro n
  simp only [A259054, Nat.add_sub_cancel]

end A259054

/-! ## A259054.P11418924475843828226

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=19, a(1)=27, a(2)=43`
-/

namespace A259054.P11418924475843828226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [19, 27, 43] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A259054.P11418924475843828226

namespace A259054

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P11418924475843828226.Spec : Prop :=
  ∀ n, P11418924475843828226.a n = A259054 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P11418924475843828226.correct : P11418924475843828226.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A259054, Nat.add_sub_cancel, A259054.P11418924475843828226.a, A259054.P1873933039071315874.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A259054, Nat.add_sub_cancel, A259054.P11418924475843828226.a, A259054.P1873933039071315874.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A259054

/-! ## A259054.P10585004678827434138

`record[xor(1, n)²]+18`
-/

namespace A259054.P10585004678827434138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 18

end

end A259054.P10585004678827434138

namespace A259054

/-- `record[xor(1, n)²]+18` -/
def P10585004678827434138.Spec : Prop :=
  ∀ n, (P10585004678827434138.a n : ℤ) = A259054 (n + 1)

end A259054

/-! ## A259054.P10739170750286960038

`xor(1, 2*n)²+18`
-/

namespace A259054.P10739170750286960038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * n) ^ 2 + 18

end

end A259054.P10739170750286960038

namespace A259054

/-- `xor(1, 2*n)²+18` -/
def P10739170750286960038.Spec : Prop :=
  ∀ n, (P10739170750286960038.a n : ℤ) = A259054 (n + 1)

end A259054

/-! ## A259054.P6583680426206692646

`or(1, ∑[8*n])+18`
-/

namespace A259054.P6583680426206692646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + 18

end

end A259054.P6583680426206692646

namespace A259054

/-- `or(1, ∑[8*n])+18` -/
def P6583680426206692646.Spec : Prop :=
  ∀ n, (P6583680426206692646.a n : ℤ) = A259054 (n + 1)

end A259054

/-! ## A259054.P2713524731005036478

`xor(1, ∑[8*n])+18`
-/

namespace A259054.P2713524731005036478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + 18

end

end A259054.P2713524731005036478

namespace A259054

/-- `xor(1, ∑[8*n])+18` -/
def P2713524731005036478.Spec : Prop :=
  ∀ n, (P2713524731005036478.a n : ℤ) = A259054 (n + 1)

end A259054

/-! ## A259054.P15351185387319190843

`record[xor(1, n)^2]+18`
-/

namespace A259054.P15351185387319190843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 18

end

end A259054.P15351185387319190843

namespace A259054

/-- `record[xor(1, n)^2]+18` -/
def P15351185387319190843.Spec : Prop :=
  ∀ n, (P15351185387319190843.a n : ℤ) = A259054 (n + 1)

end A259054

/-! ## A259054.P11588296611704255347

`filter[n², #%2]+18`
-/

namespace A259054.P11588296611704255347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j % 2 = 1) n) + 18

end

end A259054.P11588296611704255347

namespace A259054

/-- `filter[n², #%2]+18` -/
def P11588296611704255347.Spec : Prop :=
  ∀ n, (P11588296611704255347.a n : ℤ) = A259054 (n + 1)

end A259054

/-! ## A259054.P15059655284696853580

`filter[n², gcd(2, #)]+18`
-/

namespace A259054.P15059655284696853580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.gcd 2 (f1 j) = 1) n) + 18

end

end A259054.P15059655284696853580

namespace A259054

/-- `filter[n², gcd(2, #)]+18` -/
def P15059655284696853580.Spec : Prop :=
  ∀ n, (P15059655284696853580.a n : ℤ) = A259054 (n + 1)

end A259054

/-! ## A259054.P7565895893961896920

`or(2, Δ[n²]²+16)`
-/

namespace A259054.P7565895893961896920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2 + 16)

end

end A259054.P7565895893961896920

namespace A259054

/-- `or(2, Δ[n²]²+16)` -/
def P7565895893961896920.Spec : Prop :=
  ∀ n, P7565895893961896920.a n = A259054 (n + 1)

end A259054

/-! ## A259054.P16210118307218048855

`8*C(n+1, 2)+19`
-/

namespace A259054.P16210118307218048855
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose (n + 1) 2 + 19

end

end A259054.P16210118307218048855

namespace A259054

/-- `8*C(n+1, 2)+19` -/
def P16210118307218048855.Spec : Prop :=
  ∀ n, (P16210118307218048855.a n : ℤ) = A259054 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16210118307218048855.correct : P16210118307218048855.Spec := by
  intro n
  simp only [A259054, Nat.add_sub_cancel, A259054.P16210118307218048855.a, A259054.P1873933039071315874.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A259054

/-! ## A259054.P5841397770422836617

`∑[a(n-1)+8]` with `a(0)=19, a(1)=8`
-/

namespace A259054.P5841397770422836617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [19, 8] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259054.P5841397770422836617

namespace A259054

/-- `∑[a(n-1)+8]` -/
def P5841397770422836617.Spec : Prop :=
  ∀ n, (P5841397770422836617.a n : ℤ) = A259054 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5841397770422836617.correct : P5841397770422836617.Spec := by
  sequence_tactic Tactics.keepers_merged [A259054] [A259054.P5841397770422836617.f1, A259054.P5841397770422836617.a, A259054.P1873933039071315874.a] []

end A259054

/-! ## A259054.P18102103910076931899

`8*n+a(n-1)` with `a(0)=19`
-/

namespace A259054.P18102103910076931899
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [19] fun n a =>
  8 * n + a (n - 1)

end

end A259054.P18102103910076931899

namespace A259054

/-- `8*n+a(n-1)` -/
def P18102103910076931899.Spec : Prop :=
  ∀ n, (P18102103910076931899.a n : ℤ) = A259054 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P18102103910076931899.correct : P18102103910076931899.Spec := by
  intro n
  induction n with
  | zero => simp [A259054, A259054.P18102103910076931899.a, A259054.P1873933039071315874.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A259054, Nat.add_sub_cancel, A259054.P18102103910076931899.a, A259054.P1873933039071315874.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A259054

/-! ## A259054.P13544642064193604202

`19-∑[a(n-1)-8]` with `a(0)=0`
-/

namespace A259054.P13544642064193604202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  19 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259054.P13544642064193604202

namespace A259054

/-- `19-∑[a(n-1)-8]` -/
def P13544642064193604202.Spec : Prop :=
  ∀ n, P13544642064193604202.a n = A259054 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13544642064193604202.correct : P13544642064193604202.Spec := by
  sequence_tactic Tactics.keepers_merged [A259054] [A259054.P13544642064193604202.f1, A259054.P13544642064193604202.a, A259054.P1873933039071315874.a] []

end A259054

/-! ## A259054.P4278742051357305135

`abs(xor(3, -Δ[n²]²)-15)`
-/

namespace A259054.P4278742051357305135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 3 (-(((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2)) - 15|

end

end A259054.P4278742051357305135

namespace A259054

/-- `abs(xor(3, -Δ[n²]²)-15)` -/
def P4278742051357305135.Spec : Prop :=
  ∀ n, P4278742051357305135.a n = A259054 (n + 1)

end A259054

/-! ## A259054.P14125052335980314731

`record[A093178(n)²+18]`
-/

namespace A259054.P14125052335980314731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 n ^ 2 + 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259054.P14125052335980314731

namespace A259054

/-- `record[A093178(n)²+18]` -/
def P14125052335980314731.Spec : Prop :=
  ∀ n, P14125052335980314731.a n = A259054 (n + 1)

end A259054

/-! ## A259054.P2488295385565283092

`A241848(Δ[n²])`
-/

namespace A259054.P2488295385565283092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241848 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A259054.P2488295385565283092

namespace A259054

/-- `A241848(Δ[n²])` -/
def P2488295385565283092.Spec : Prop :=
  ∀ n, P2488295385565283092.a n = A259054 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2488295385565283092.correct : P2488295385565283092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259054] [A259054.P2488295385565283092.f1, A259054.P2488295385565283092.a, A259054.P1873933039071315874.a] [A241848, A241848.P10518508374331350270.a]

end A259054

/-! ## A259054.P9293121320302635220

`record[A152020(n+1)+18]`
-/

namespace A259054.P9293121320302635220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152020 (n + 1) + 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259054.P9293121320302635220

namespace A259054

/-- `record[A152020(n+1)+18]` -/
def P9293121320302635220.Spec : Prop :=
  ∀ n, P9293121320302635220.a n = A259054 (n + 1)

end A259054

/-! ## A259054.P8943226861482803306

`record[A168077(n+1)+18]`
-/

namespace A259054.P8943226861482803306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168077 (n + 1) + 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259054.P8943226861482803306

namespace A259054

/-- `record[A168077(n+1)+18]` -/
def P8943226861482803306.Spec : Prop :=
  ∀ n, P8943226861482803306.a n = A259054 (n + 1)

end A259054

/-!
# A259055: a(n) = 9*n^2 + 18*n + 7.

The programs for A259055, the canonical program `A259055.P8394724405653825334` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259055 has offset 0).

The definition of A259055 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*n²+18*n+7` (program `A259055.P8394724405653825334`, by `A259055.P8394724405653825334.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259055.P3881897628941314796

`9*(n+1)²-2`
-/

namespace A259055.P3881897628941314796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 * (n + 1) ^ 2 : ℤ) - 2

end

end A259055.P3881897628941314796

namespace A259055

/-- `9*(n+1)²-2` -/
def P3881897628941314796.Spec : Prop :=
  ∀ n, P3881897628941314796.a n = A259055 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3881897628941314796.correct : P3881897628941314796.Spec := by
  intro n
  simp only [A259055, Nat.add_sub_cancel, A259055.P3881897628941314796.a, A259055.P8394724405653825334.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A259055

/-! ## A259055.P12330232445668248688

`ogf((7+13x-2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A259055.P12330232445668248688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 13, -2] [1, -3, 3, -1] n

end

end A259055.P12330232445668248688

namespace A259055

/-- `ogf((7+13x-2x^2)/(1-3x+3x^2-x^3))` -/
def P12330232445668248688.Spec : Prop :=
  ∀ n, P12330232445668248688.a n = A259055 n

/-- Found by the tactic `generating_function`. -/
theorem P12330232445668248688.correct : P12330232445668248688.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259055, Nat.add_sub_cancel, A259055.P12330232445668248688.a, A259055.P8394724405653825334.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259055

/-! ## A259055.P8394724405653825334

`9*n²+18*n+7`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259055

/-- `9*n²+18*n+7` -/
def P8394724405653825334.Spec : Prop :=
  ∀ n, (P8394724405653825334.a n : ℤ) = A259055 n

theorem P8394724405653825334.correct : P8394724405653825334.Spec := by
  intro n
  simp only [A259055]

end A259055

/-! ## A259055.P8486467428664708472

`9+a(n-1)+6*sqrt(a(n-1)+2)` with `a(0)=7`
-/

namespace A259055.P8486467428664708472
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [7] fun n a =>
  9 + a (n - 1) + 6 * Real.sqrt (a (n - 1) + 2)

end

end A259055.P8486467428664708472

namespace A259055

/-- `9+a(n-1)+6*sqrt(a(n-1)+2)` -/
def P8486467428664708472.Spec : Prop :=
  ∀ n, P8486467428664708472.a n = (A259055 n : ℝ)

end A259055

/-! ## A259055.P11585844138873117583

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=7, a(1)=34, a(2)=79`
-/

namespace A259055.P11585844138873117583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 34, 79] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A259055.P11585844138873117583

namespace A259055

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P11585844138873117583.Spec : Prop :=
  ∀ n, P11585844138873117583.a n = A259055 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11585844138873117583.correct : P11585844138873117583.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A259055, Nat.add_sub_cancel, A259055.P11585844138873117583.a, A259055.P8394724405653825334.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A259055, Nat.add_sub_cancel, A259055.P11585844138873117583.a, A259055.P8394724405653825334.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A259055

/-! ## A259055.P13188964388043663600

`filter[n²-2, #%3]`
-/

namespace A259055.P13188964388043663600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 3 = 1) n)

end

end A259055.P13188964388043663600

namespace A259055

/-- `filter[n²-2, #%3]` -/
def P13188964388043663600.Spec : Prop :=
  ∀ n, P13188964388043663600.a n = A259055 n

end A259055

/-! ## A259055.P17185876802305719890

`∑[a(n-1)+18]` with `a(0)=7, a(1)=27`
-/

namespace A259055.P17185876802305719890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 27] fun n f1 =>
  f1 (n - 1) + 18

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A259055.P17185876802305719890

namespace A259055

/-- `∑[a(n-1)+18]` -/
def P17185876802305719890.Spec : Prop :=
  ∀ n, (P17185876802305719890.a n : ℤ) = A259055 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17185876802305719890.correct : P17185876802305719890.Spec := by
  sequence_tactic Tactics.keepers_merged [A259055] [A259055.P17185876802305719890.f1, A259055.P17185876802305719890.a, A259055.P8394724405653825334.a] []

end A259055

/-! ## A259055.P4475651986115244829

`record[(3*(1-n))²-2]`
-/

namespace A259055.P4475651986115244829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (1 - (n : ℤ))) ^ 2 - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A259055.P4475651986115244829

namespace A259055

/-- `record[(3*(1-n))²-2]` -/
def P4475651986115244829.Spec : Prop :=
  ∀ n, P4475651986115244829.a n = A259055 n

end A259055

/-! ## A259055.P15356566877939452342

`ceil((3/sinh(1/(n+1)))²)`
-/

namespace A259055.P15356566877939452342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 / Real.sinh (1 / (n + 1 : ℚ) : ℝ)) ^ 2⌉

end

end A259055.P15356566877939452342

namespace A259055

/-- `ceil((3/sinh(1/(n+1)))²)` -/
def P15356566877939452342.Spec : Prop :=
  ∀ n, P15356566877939452342.a n = A259055 n

end A259055

/-! ## A259055.P14212482197392829410

`a(n-1)+9*(2*n+1)` with `a(0)=7`
-/

namespace A259055.P14212482197392829410
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  a (n - 1) + 9 * (2 * n + 1)

end

end A259055.P14212482197392829410

namespace A259055

/-- `a(n-1)+9*(2*n+1)` -/
def P14212482197392829410.Spec : Prop :=
  ∀ n, (P14212482197392829410.a n : ℤ) = A259055 n

/-- Found by the tactic `induction_first_order`. -/
theorem P14212482197392829410.correct : P14212482197392829410.Spec := by
  intro n
  induction n with
  | zero => simp [A259055, A259055.P14212482197392829410.a, A259055.P8394724405653825334.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A259055, Nat.add_sub_cancel, A259055.P14212482197392829410.a, A259055.P8394724405653825334.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A259055

/-! ## A259055.P2843187842226454631

`(A157910(n+1)-3)/2`
-/

namespace A259055.P2843187842226454631
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157910 (n + 1) - 3 : ℚ) / 2

end

end A259055.P2843187842226454631

namespace A259055

/-- `(A157910(n+1)-3)/2` -/
def P2843187842226454631.Spec : Prop :=
  ∀ n, P2843187842226454631.a n = (A259055 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2843187842226454631.correct : P2843187842226454631.Spec := by
  intro n
  simp only [A259055, Nat.add_sub_cancel, A259055.P2843187842226454631.a, A259055.P8394724405653825334.a, A157910, A157910.P11116691083865188033.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259055

/-! ## A259055.P13427624788953051369

`(A158462(n+1)-2)/4`
-/

namespace A259055.P13427624788953051369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158462 (n + 1) - 2 : ℚ) / 4

end

end A259055.P13427624788953051369

namespace A259055

/-- `(A158462(n+1)-2)/4` -/
def P13427624788953051369.Spec : Prop :=
  ∀ n, P13427624788953051369.a n = (A259055 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13427624788953051369.correct : P13427624788953051369.Spec := by
  intro n
  simp only [A259055, Nat.add_sub_cancel, A259055.P13427624788953051369.a, A259055.P8394724405653825334.a, A158462, A158462.P6216805547940033243.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259055

/-! ## A259055.P8871876397821426650

`(A157889(n+1)-5)/2`
-/

namespace A259055.P8871876397821426650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157889 (n + 1) - 5 : ℚ) / 2

end

end A259055.P8871876397821426650

namespace A259055

/-- `(A157889(n+1)-5)/2` -/
def P8871876397821426650.Spec : Prop :=
  ∀ n, P8871876397821426650.a n = (A259055 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8871876397821426650.correct : P8871876397821426650.Spec := by
  intro n
  simp only [A259055, Nat.add_sub_cancel, A259055.P8871876397821426650.a, A259055.P8394724405653825334.a, A157889, A157889.P17648701603193564117.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259055

/-! ## A259055.P12560525995672676707

`abs(2-(A016777(n+1)-1)²)`
-/

namespace A259055.P12560525995672676707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (A016777 (n + 1) - 1) ^ 2|

end

end A259055.P12560525995672676707

namespace A259055

/-- `abs(2-(A016777(n+1)-1)²)` -/
def P12560525995672676707.Spec : Prop :=
  ∀ n, P12560525995672676707.a n = A259055 n

end A259055

/-! ## A259055.P6491913966010066713

`A017222(n)%A016946(n)`
-/

namespace A259055.P6491913966010066713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017222 n) (A016946 n)

end

end A259055.P6491913966010066713

namespace A259055

/-- `A017222(n)%A016946(n)` -/
def P6491913966010066713.Spec : Prop :=
  ∀ n, P6491913966010066713.a n = A259055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6491913966010066713.correct : P6491913966010066713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259055] [A259055.P6491913966010066713.a, A259055.P8394724405653825334.a] [A016946, A016946.P16494615086453922637.a, A017222, A017222.P1298584065895099024.a]

end A259055

/-! ## A259055.P17277625340418210902

`xor(A010684(n), A157872(n+1))`
-/

namespace A259055.P17277625340418210902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010684 n) (A157872 (n + 1))

end

end A259055.P17277625340418210902

namespace A259055

/-- `xor(A010684(n), A157872(n+1))` -/
def P17277625340418210902.Spec : Prop :=
  ∀ n, P17277625340418210902.a n = A259055 n

end A259055

/-! ## A259055.P7695862503060446431

`Δ[A220443(n)-Δ[n²]]`
-/

namespace A259055.P7695862503060446431
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220443 n - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A259055.P7695862503060446431

namespace A259055

/-- `Δ[A220443(n)-Δ[n²]]` -/
def P7695862503060446431.Spec : Prop :=
  ∀ n, P7695862503060446431.a n = A259055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7695862503060446431.correct : P7695862503060446431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259055] [A259055.P7695862503060446431.f2, A259055.P7695862503060446431.f1, A259055.P7695862503060446431.a, A259055.P8394724405653825334.a] [A220443, A220443.P13166015038943470805.a]

end A259055

/-! ## A259055.P18144140536260518602

`A008865(3*(n+1))`
-/

namespace A259055.P18144140536260518602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (3 * (n + 1))

end

end A259055.P18144140536260518602

namespace A259055

/-- `A008865(3*(n+1))` -/
def P18144140536260518602.Spec : Prop :=
  ∀ n, P18144140536260518602.a n = A259055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18144140536260518602.correct : P18144140536260518602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259055] [A259055.P18144140536260518602.a, A259055.P8394724405653825334.a] [A008865, A008865.P16699731729816255732.a]

end A259055

/-! ## A259055.P6438976265419740852

`A014616(6*n+3)`
-/

namespace A259055.P6438976265419740852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014616 (6 * n + 3)

end

end A259055.P6438976265419740852

namespace A259055

/-- `A014616(6*n+3)` -/
def P6438976265419740852.Spec : Prop :=
  ∀ n, P6438976265419740852.a n = A259055 n

end A259055

/-! ## A259055.P7322771789698630116

`A397268(6*n+3)`
-/

namespace A259055.P7322771789698630116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397268 (6 * n + 3)

end

end A259055.P7322771789698630116

namespace A259055

/-- `A397268(6*n+3)` -/
def P7322771789698630116.Spec : Prop :=
  ∀ n, P7322771789698630116.a n = A259055 n

end A259055

/-!
# A259056: a(n) gives the determinant of a bisymmetric n X n matrix involving the entries 1, 2, ..., A002620(n+1).

The programs for A259056, there is no canonical definition to state claims against.
-/

/-! ## A259056.P437385432864124786

`(n+1-A016897(n+1))*a(n-2)` with `a(0)=1, a(1)=-3`
-/

namespace A259056.P437385432864124786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -3] fun n a =>
  ((n + 1 : ℤ) - A016897 (n + 1)) * a (n - 2)

end

end A259056.P437385432864124786

/-!
# A259057: One-third of the even-indexed entries of A259056.

The programs for A259057, there is no canonical definition to state claims against.
-/

/-! ## A259057.P9102091512800500299

`A259056(2*(n+1))/3`
-/

namespace A259057.P9102091512800500299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259056 (2 * (n + 1)) : ℚ) / 3

end

end A259057.P9102091512800500299

/-! ## A259057.P14391779225457313744

`∏[-record[A178182(n+4)]]`
-/

namespace A259057.P14391779225457313744
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178182 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A259057.P14391779225457313744

/-! ## A259057.P16762344822842465019

`∏[-record[A188134(n+4)]]`
-/

namespace A259057.P16762344822842465019
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188134 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A259057.P16762344822842465019

/-! ## A259057.P5737083576075975330

`-((-4)^n*A051577(n))`
-/

namespace A259057.P5737083576075975330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((-4) ^ n * A051577 n)

end

end A259057.P5737083576075975330

/-! ## A259057.P570507090355481387

`(1+xor(A008586(2*n+3), -1))*a(n-1)` with `a(0)=-1`
-/

namespace A259057.P570507090355481387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  (1 + Int.xor (A008586 (2 * n + 3)) (-1)) * a (n - 1)

end

end A259057.P570507090355481387

/-!
# A259058: Numbers that are representable in at least two ways as sums of four distinct nonvanishing squares.

The programs for A259058, the canonical program `A259058.P8009878685727681394` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259058 has offset 0).

The definition of A259058 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259058.P12002053711102630297

`ogf((454-832x+386x^2)/(1-3x+3x^2-x^3))`
-/

namespace A259058.P12002053711102630297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [454, -832, 386] [1, -3, 3, -1] n

end

end A259058.P12002053711102630297

namespace A259058

/-- `ogf((454-832x+386x^2)/(1-3x+3x^2-x^3))` -/
def P12002053711102630297.Spec : Prop :=
  ∀ n, P12002053711102630297.a n = A259058 n

/-- Found by the tactic `generating_function`. -/
theorem P12002053711102630297.correct : P12002053711102630297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259058, Nat.add_sub_cancel, A259058.P12002053711102630297.a, A259058.P8009878685727681394.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259058

/-! ## A259058.P8009878685727681394

`4*n²+72*n+454`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259058

/-- `4*n²+72*n+454` -/
def P8009878685727681394.Spec : Prop :=
  ∀ n, (P8009878685727681394.a n : ℤ) = A259058 n

theorem P8009878685727681394.correct : P8009878685727681394.Spec := by
  intro n
  simp only [A259058]

end A259058

/-! ## A259058.P2735396775564993409

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=454, a(1)=530, a(2)=614`
-/

namespace A259058.P2735396775564993409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [454, 530, 614] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A259058.P2735396775564993409

namespace A259058

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P2735396775564993409.Spec : Prop :=
  ∀ n, P2735396775564993409.a n = A259058 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2735396775564993409.correct : P2735396775564993409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A259058, Nat.add_sub_cancel, A259058.P2735396775564993409.a, A259058.P8009878685727681394.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A259058, Nat.add_sub_cancel, A259058.P2735396775564993409.a, A259058.P8009878685727681394.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A259058

/-! ## A259058.P12786269076312588485

`2*A259059(n)`
-/

namespace A259058.P12786269076312588485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A259059 n

end

end A259058.P12786269076312588485

namespace A259058

/-- `2*A259059(n)` -/
def P12786269076312588485.Spec : Prop :=
  ∀ n, P12786269076312588485.a n = A259058 n

/-- Found by the tactic `unfold_references`. -/
theorem P12786269076312588485.correct : P12786269076312588485.Spec := by
  intro n
  simp only [A259058, Nat.add_sub_cancel, A259058.P12786269076312588485.a, A259058.P8009878685727681394.a, A259059, A259059.P6758390429979517194.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259058

/-! ## A259058.P18334917583971102435

`2/abs(A070748(n+1)/A259059(n))`
-/

namespace A259058.P18334917583971102435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / |(A070748 (n + 1) : ℚ) / (A259059 n : ℚ)|

end

end A259058.P18334917583971102435

namespace A259058

/-- `2/abs(A070748(n+1)/A259059(n))` -/
def P18334917583971102435.Spec : Prop :=
  ∀ n, P18334917583971102435.a n = (A259058 n : ℚ)

end A259058

/-! ## A259058.P8057898499303688987

`2*(A067728(n+9)-A004771(n))`
-/

namespace A259058.P8057898499303688987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A067728 (n + 9) - A004771 n)

end

end A259058.P8057898499303688987

namespace A259058

/-- `2*(A067728(n+9)-A004771(n))` -/
def P8057898499303688987.Spec : Prop :=
  ∀ n, P8057898499303688987.a n = A259058 n

/-- Found by the tactic `unfold_references`. -/
theorem P8057898499303688987.correct : P8057898499303688987.Spec := by
  intro n
  simp only [A259058, Nat.add_sub_cancel, A259058.P8057898499303688987.a, A259058.P8009878685727681394.a, A004771, A004771.P15562682025386998074.a, A067728, A067728.P6158032751772494089.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259058

/-! ## A259058.P3673820571159900754

`A004277(A259059(n))`
-/

namespace A259058.P3673820571159900754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A259059 n).toNat

end

end A259058.P3673820571159900754

namespace A259058

/-- `A004277(A259059(n))` -/
def P3673820571159900754.Spec : Prop :=
  ∀ n, P3673820571159900754.a n = A259058 n

end A259058

/-!
# A259059: One half of numbers representable in at least two different ways as sums of four distinct nonvanishing squares. See A259058 for these numbers and their representations.

The programs for A259059, the canonical program `A259059.P6758390429979517194` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259059 has offset 0).

The definition of A259059 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259059.P12216962992015557387

`ogf((227-416x+193x^2)/(1-3x+3x^2-x^3))`
-/

namespace A259059.P12216962992015557387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [227, -416, 193] [1, -3, 3, -1] n

end

end A259059.P12216962992015557387

namespace A259059

/-- `ogf((227-416x+193x^2)/(1-3x+3x^2-x^3))` -/
def P12216962992015557387.Spec : Prop :=
  ∀ n, P12216962992015557387.a n = A259059 n

/-- Found by the tactic `generating_function`. -/
theorem P12216962992015557387.correct : P12216962992015557387.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A259059, Nat.add_sub_cancel, A259059.P12216962992015557387.a, A259059.P6758390429979517194.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A259059

/-! ## A259059.P6758390429979517194

`2*n²+36*n+227`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259059

/-- `2*n²+36*n+227` -/
def P6758390429979517194.Spec : Prop :=
  ∀ n, (P6758390429979517194.a n : ℤ) = A259059 n

theorem P6758390429979517194.correct : P6758390429979517194.Spec := by
  intro n
  simp only [A259059]

end A259059

/-! ## A259059.P13348367995615846166

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=227, a(1)=265, a(2)=307`
-/

namespace A259059.P13348367995615846166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [227, 265, 307] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A259059.P13348367995615846166

namespace A259059

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P13348367995615846166.Spec : Prop :=
  ∀ n, P13348367995615846166.a n = A259059 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13348367995615846166.correct : P13348367995615846166.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A259059, Nat.add_sub_cancel, A259059.P13348367995615846166.a, A259059.P6758390429979517194.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A259059, Nat.add_sub_cancel, A259059.P13348367995615846166.a, A259059.P6758390429979517194.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A259059

/-! ## A259059.P10497618029593412462

`A259058(n)/2`
-/

namespace A259059.P10497618029593412462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259058 n : ℚ) / 2

end

end A259059.P10497618029593412462

namespace A259059

/-- `A259058(n)/2` -/
def P10497618029593412462.Spec : Prop :=
  ∀ n, P10497618029593412462.a n = (A259059 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10497618029593412462.correct : P10497618029593412462.Spec := by
  intro n
  simp only [A259059, Nat.add_sub_cancel, A259059.P10497618029593412462.a, A259059.P6758390429979517194.a, A259058, A259058.P8009878685727681394.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259059

/-! ## A259059.P9794139731773861507

`A000265(A259058(n))`
-/

namespace A259059.P9794139731773861507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A259058 n).toNat

end

end A259059.P9794139731773861507

namespace A259059

/-- `A000265(A259058(n))` -/
def P9794139731773861507.Spec : Prop :=
  ∀ n, P9794139731773861507.a n = A259059 n

end A259059

/-! ## A259059.P14517962476935965348

`A014682(lcm(2, A259058(n)))`
-/

namespace A259059.P14517962476935965348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (Int.lcm 2 (A259058 n))

end

end A259059.P14517962476935965348

namespace A259059

/-- `A014682(lcm(2, A259058(n)))` -/
def P14517962476935965348.Spec : Prop :=
  ∀ n, P14517962476935965348.a n = A259059 n

end A259059

/-! ## A259059.P2419118787522252957

`A007913(2*A259058(n))`
-/

namespace A259059.P2419118787522252957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (2 * A259058 n).toNat

end

end A259059.P2419118787522252957

namespace A259059

/-- `A007913(2*A259058(n))` -/
def P2419118787522252957.Spec : Prop :=
  ∀ n, P2419118787522252957.a n = A259059 n

end A259059

/-!
# A259060: Numbers that are representable in at least two ways as sums of four distinct nonvanishing cubes.

The programs for A259060, the canonical program `A259060.P3756686449010239055` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259060 has offset 0).

The definition of A259060 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A259060.P3756686449010239055

`2*(n+9)*(2*n²+36*n+357)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259060

/-- `2*(n+9)*(2*n²+36*n+357)` -/
def P3756686449010239055.Spec : Prop :=
  ∀ n, (P3756686449010239055.a n : ℤ) = A259060 n

theorem P3756686449010239055.correct : P3756686449010239055.Spec := by
  intro n
  simp only [A259060]

end A259060

/-! ## A259060.P9875047212888313130

`4*A261241(n)/2`
-/

namespace A259060.P9875047212888313130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A261241 n : ℚ) / 2

end

end A259060.P9875047212888313130

namespace A259060

/-- `4*A261241(n)/2` -/
def P9875047212888313130.Spec : Prop :=
  ∀ n, P9875047212888313130.a n = (A259060 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9875047212888313130.correct : P9875047212888313130.Spec := by
  intro n
  simp only [A259060, Nat.add_sub_cancel, A259060.P9875047212888313130.a, A259060.P3756686449010239055.a, A261241, A261241.P11956704635984135016.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259060

/-! ## A259060.P3467093857987568867

`A261241(n)+A261241(n)`
-/

namespace A259060.P3467093857987568867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261241 n + A261241 n

end

end A259060.P3467093857987568867

namespace A259060

/-- `A261241(n)+A261241(n)` -/
def P3467093857987568867.Spec : Prop :=
  ∀ n, P3467093857987568867.a n = A259060 n

/-- Found by the tactic `unfold_references`. -/
theorem P3467093857987568867.correct : P3467093857987568867.Spec := by
  intro n
  simp only [A259060, Nat.add_sub_cancel, A259060.P3467093857987568867.a, A259060.P3756686449010239055.a, A261241, A261241.P11956704635984135016.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A259060

/-!
# A259062: E.g.f.: Series_Reversion( -x + 2*x*exp(-x) ).

The programs for A259062, there is no canonical definition to state claims against.
-/

/-! ## A259062.P4290111986071418012

`(1+n)*A258872(n)`
-/

namespace A259062.P4290111986071418012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A258872 n

end

end A259062.P4290111986071418012

/-! ## A259062.P5839752515751487817

`A258872(n)*A335603(Δ[A007504(n)])`
-/

namespace A259062.P5839752515751487817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258872 n * A335603 (f1 (n + 1) - f1 n).toNat

end

end A259062.P5839752515751487817

/-! ## A259062.P2693903892921129583

`A258872(n)*A286552(A000079(n))`
-/

namespace A259062.P2693903892921129583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258872 n * A286552 (A000079 n).toNat

end

end A259062.P2693903892921129583

/-! ## A259062.P14614163828256443501

`A258872(n)*A286552(A007283(n))`
-/

namespace A259062.P14614163828256443501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258872 n * A286552 (A007283 n).toNat

end

end A259062.P14614163828256443501

/-! ## A259062.P2796338570391238606

`A258872(n)*A302025(A077168(n))`
-/

namespace A259062.P2796338570391238606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258872 n * A302025 (A077168 n).toNat

end

end A259062.P2796338570391238606

/-!
# A259063: E.g.f.: Series_Reversion( 3*x - 2*x*exp(x) ).

The programs for A259063, there is no canonical definition to state claims against.
-/

/-! ## A259063.P16588510613977727397

`(1+n)*A258922(n)`
-/

namespace A259063.P16588510613977727397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A258922 n

end

end A259063.P16588510613977727397

/-! ## A259063.P17347503441430945985

`A258922(n)-A001489(n)*A258922(n)`
-/

namespace A259063.P17347503441430945985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258922 n - A001489 n * A258922 n

end

end A259063.P17347503441430945985

/-! ## A259063.P14350880017001732621

`∑{e}[A007283(n), #*A258922(n)]`
-/

namespace A259063.P14350880017001732621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p : ℤ) * A258922 n

end

end A259063.P14350880017001732621

/-! ## A259063.P3315409247225876986

`A258922(n)*A286552(A000079(n))`
-/

namespace A259063.P3315409247225876986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258922 n * A286552 (A000079 n).toNat

end

end A259063.P3315409247225876986

/-! ## A259063.P12655063266579076746

`A258922(n)*A263017(A000079(n))`
-/

namespace A259063.P12655063266579076746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258922 n * A263017 (A000079 n).toNat

end

end A259063.P12655063266579076746

/-!
# A259064: E.g.f.: Series_Reversion( 4*x - 3*x*exp(x) ).

The programs for A259064, there is no canonical definition to state claims against.
-/

/-! ## A259064.P14350477764738409436

`(1+n)*A258923(n)`
-/

namespace A259064.P14350477764738409436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A258923 n

end

end A259064.P14350477764738409436

/-! ## A259064.P11871867337473878002

`∑{e}[A007283(n), #*A258923(n)]`
-/

namespace A259064.P11871867337473878002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p : ℤ) * A258923 n

end

end A259064.P11871867337473878002

/-! ## A259064.P16996655064912948721

`A258923(n)*A286552(A000079(n))`
-/

namespace A259064.P16996655064912948721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258923 n * A286552 (A000079 n).toNat

end

end A259064.P16996655064912948721

/-! ## A259064.P17197073933532589349

`A258923(n)*A263017(A000079(n))`
-/

namespace A259064.P17197073933532589349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258923 n * A263017 (A000079 n).toNat

end

end A259064.P17197073933532589349

/-! ## A259064.P15355838831721666518

`A258923(n)*A286552(A007283(n))`
-/

namespace A259064.P15355838831721666518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258923 n * A286552 (A007283 n).toNat

end

end A259064.P15355838831721666518

/-!
# A259067: Sum of digits of Honaker primes (A033548).

The programs for A259067, the canonical program `A259067.P7320704414048657284` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259067 has offset 1).

The definition of A259067 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A033549, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A259067.P7320704414048657284

`A007953(A033549(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A259067

/-- `A007953(A033549(n+1))` -/
def P7320704414048657284.Spec : Prop :=
  ∀ n, P7320704414048657284.a n = A259067 (n + 1)

theorem P7320704414048657284.correct : P7320704414048657284.Spec := by
  intro n
  simp only [A259067, Nat.add_sub_cancel]

end A259067

/-! ## A259067.P15350063016172319640

`A007953(A033548(n+1))`
-/

namespace A259067.P15350063016172319640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A033548 (n + 1)).toNat

end

end A259067.P15350063016172319640

namespace A259067

/-- `A007953(A033548(n+1))` -/
def P15350063016172319640.Spec : Prop :=
  ∀ n, P15350063016172319640.a n = A259067 (n + 1)

end A259067

/-! ## A259067.P7525230027564306826

`∑{digits}[A033548(1+n), #]`
-/

namespace A259067.P7525230027564306826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033548 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A259067.P7525230027564306826

namespace A259067

/-- `∑{digits}[A033548(1+n), #]` -/
def P7525230027564306826.Spec : Prop :=
  ∀ n, (P7525230027564306826.a n : ℤ) = A259067 (n + 1)

end A259067

/-! ## A259067.P12001117079089054627

`∑{digits}[A033549(n+1), #]`
-/

namespace A259067.P12001117079089054627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033549 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A259067.P12001117079089054627

namespace A259067

/-- `∑{digits}[A033549(n+1), #]` -/
def P12001117079089054627.Spec : Prop :=
  ∀ n, (P12001117079089054627.a n : ℤ) = A259067 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12001117079089054627.correct : P12001117079089054627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A259067] [A259067.P12001117079089054627.f1, A259067.P12001117079089054627.a, A259067.P7320704414048657284.a] [A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A033549, A033549.P17073948200287688934.f1, A033549.P17073948200287688934.f2, A033549.P17073948200287688934.a, A154313, A154313.P13388019512966685260.f1, A154313.P13388019512966685260.f2, A154313.P13388019512966685260.a, A258876, A258876.P5938820012190541234.f1, A258876.P5938820012190541234.f2, A258876.P5938820012190541234.a, A048896, A048896.P6461019053085857547.a, A090431, A090431.P17020642547868931048.f1, A090431.P17020642547868931048.f2, A090431.P17020642547868931048.a, A162177, A162177.P8282933836838632122.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A048881, A048881.P16567064232951496228.a, A158611, A158611.P9275629407611603775.a]

end A259067

/-! ## A259067.P9349611669539365430

`∑{digits}[record[A033548(A152271(n))], #]`
-/

namespace A259067.P9349611669539365430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033548 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A259067.P9349611669539365430

namespace A259067

/-- `∑{digits}[record[A033548(A152271(n))], #]` -/
def P9349611669539365430.Spec : Prop :=
  ∀ n, (P9349611669539365430.a n : ℤ) = A259067 (n + 1)

end A259067

/-! ## A259067.P6974810099949073005

`A007605(A033549(n+1))`
-/

namespace A259067.P6974810099949073005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007605 (A033549 (n + 1)).toNat

end

end A259067.P6974810099949073005

namespace A259067

/-- `A007605(A033549(n+1))` -/
def P6974810099949073005.Spec : Prop :=
  ∀ n, P6974810099949073005.a n = A259067 (n + 1)

end A259067

/-! ## A259067.P16415578007091081333

`A065073(A033549(n+1))-A033548(n+1)`
-/

namespace A259067.P16415578007091081333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065073 (A033549 (n + 1)).toNat - A033548 (n + 1)

end

end A259067.P16415578007091081333

namespace A259067

/-- `A065073(A033549(n+1))-A033548(n+1)` -/
def P16415578007091081333.Spec : Prop :=
  ∀ n, P16415578007091081333.a n = A259067 (n + 1)

end A259067

/-!
# A259074: Triangle T(n,k) = Sum_{j=0..(n-k)/3} C(n-3*j-1,k-1)*C(n-k-3*j,j).

The programs for A259074, the canonical program `A259074.P6937025027487376524` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259074 has offset 1).

The definition of A259074 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259074.P6937025027487376524

`T(n-1,k)+T(2*(row(n)-2)-row(n), col(n))+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259074

/-- `T(n-1,k)+T(2*(row(n)-2)-row(n), col(n))+T(n-1,k-1)` -/
def P6937025027487376524.Spec : Prop :=
  ∀ n, (P6937025027487376524.a n : ℤ) = A259074 (n + 1)

theorem P6937025027487376524.correct : P6937025027487376524.Spec := by
  intro n
  simp only [A259074, Nat.add_sub_cancel]

end A259074

/-! ## A259074.P3972542418908105838

`A225639(A217653(n))+A051137(n)`
-/

namespace A259074.P3972542418908105838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225639 (A217653 n).toNat + A051137 n

end

end A259074.P3972542418908105838

namespace A259074

/-- `A225639(A217653(n))+A051137(n)` -/
def P3972542418908105838.Spec : Prop :=
  ∀ n, P3972542418908105838.a n = A259074 (n + 1)

end A259074

/-! ## A259074.P2317272647041286548

`A186034(A022167(n+2))+A007318(n)`
-/

namespace A259074.P2317272647041286548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186034 (A022167 (n + 2)).toNat + A007318 n

end

end A259074.P2317272647041286548

namespace A259074

/-- `A186034(A022167(n+2))+A007318(n)` -/
def P2317272647041286548.Spec : Prop :=
  ∀ n, P2317272647041286548.a n = A259074 (n + 1)

end A259074

/-! ## A259074.P15356074632269378313

`A124763(A099594(n+2))+A007318(n)`
-/

namespace A259074.P15356074632269378313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124763 (A099594 (n + 2)).toNat + A007318 n

end

end A259074.P15356074632269378313

namespace A259074

/-- `A124763(A099594(n+2))+A007318(n)` -/
def P15356074632269378313.Spec : Prop :=
  ∀ n, P15356074632269378313.a n = A259074 (n + 1)

end A259074

/-! ## A259074.P17533322510827792148

`A173920(A173917(n+2))+A007318(n)`
-/

namespace A259074.P17533322510827792148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173920 (A173917 (n + 2)).toNat + A007318 n

end

end A259074.P17533322510827792148

namespace A259074

/-- `A173920(A173917(n+2))+A007318(n)` -/
def P17533322510827792148.Spec : Prop :=
  ∀ n, P17533322510827792148.a n = A259074 (n + 1)

end A259074

/-!
# A259075: Smallest base b > 1 such that both prime(n) and prime(n+1) are base-b Wieferich primes, i.e., p = prime(n) satisfies b^(p-1) == 1 (mod p^2) and q = prime(n+1) satisfies b^(q-1) == 1 (mod q^2).

The programs for A259075, there is no canonical definition to state claims against.
-/

/-! ## A259075.P5457261539794304978

`A250206(A006094(n+1))`
-/

namespace A259075.P5457261539794304978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250206 (A006094 (n + 1)).toNat

end

end A259075.P5457261539794304978

/-! ## A259075.P639134407484334300

`A319059(∑[n+1])`
-/

namespace A259075.P639134407484334300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319059 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A259075.P639134407484334300

/-! ## A259075.P6690850865651788550

`A286816(∑[n+2])`
-/

namespace A259075.P6690850865651788550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286816 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A259075.P6690850865651788550

/-!
# A259076: Powers of 80.

The programs for A259076, the canonical program `A259076.P15529394902504511682` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259076 has offset 0).

The definition of A259076 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A259076.anchor (n : ℕ) : A259076 n = 80 ^ n` in `Proof.A259.A259076`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A259076.P15529394902504511682

`80^n`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259076

/-- `80^n` -/
def P15529394902504511682.Spec : Prop :=
  ∀ n, (P15529394902504511682.a n : ℤ) = A259076 n

theorem P15529394902504511682.correct : P15529394902504511682.Spec := by
  intro n
  simp only [A259076]

end A259076

/-!
# A259079: Octagonal numbers (A000567) that are other octagonal numbers divided by 2.

The programs for A259079, there is no canonical definition to state claims against.
-/

/-! ## A259079.P17482053381109903255

`8*A107736(n+1)`
-/

namespace A259079.P17482053381109903255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A107736 (n + 1)

end

end A259079.P17482053381109903255

/-! ## A259079.P11510713743207656377

`A247215(3*(n+1)+n)`
-/

namespace A259079.P11510713743207656377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247215 (3 * (n + 1) + n)

end

end A259079.P11510713743207656377

/-! ## A259079.P14662187881906973102

`A008845(A016825(n))/6`
-/

namespace A259079.P14662187881906973102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008845 (A016825 n).toNat : ℚ) / 6

end

end A259079.P14662187881906973102

/-!
# A259084: a(n) = largest k such that the decimal representation of prime(n)^k does not contain the digit 0.

The programs for A259084, there is no canonical definition to state claims against.
-/

/-! ## A259084.P15306180436647860310

`A020665(Δ[A007504(n)])`
-/

namespace A259084.P15306180436647860310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020665 (f1 (n + 1) - f1 n).toNat

end

end A259084.P15306180436647860310

/-!
# A259087: Number of n-celled polyominoes which are of rectangular but not square type.

The programs for A259087, there is no canonical definition to state claims against.
-/

/-! ## A259087.P18037195453352251631

`Δ[A173271(n)]-A259088(n+1)`
-/

namespace A259087.P18037195453352251631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A259088 (n + 1)

end

end A259087.P18037195453352251631

/-! ## A259087.P1481670966305341589

`A000105(1+n)-A259088(n+1)`
-/

namespace A259087.P1481670966305341589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000105 (1 + n) - A259088 (n + 1)

end

end A259087.P1481670966305341589

/-! ## A259087.P802668598183737833

`A006765(n+1)+1-A259088(n+1)`
-/

namespace A259087.P802668598183737833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006765 (n + 1) + (1 - A259088 (n + 1))

end

end A259087.P802668598183737833

/-! ## A259087.P1243058523681606977

`A054359(n+1)+A054360(n+1)-A259088(n+1)`
-/

namespace A259087.P1243058523681606977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054359 (n + 1) + (A054360 (n + 1) - A259088 (n + 1))

end

end A259087.P1243058523681606977

/-! ## A259087.P6954802343519539219

`A006749(n+1)+A259090(n+1)-A259088(n+1)`
-/

namespace A259087.P6954802343519539219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006749 (n + 1) + (A259090 (n + 1) - A259088 (n + 1))

end

end A259087.P6954802343519539219

/-!
# A259088: Number of n-celled polyominoes which are of square type.

The programs for A259088, there is no canonical definition to state claims against.
-/

/-! ## A259088.P9235889714825904229

`Δ[A173271(n)]-A259087(n+1)`
-/

namespace A259088.P9235889714825904229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A259087 (n + 1)

end

end A259088.P9235889714825904229

/-! ## A259088.P15331205341153565723

`A000105(1+n)-A259087(n+1)`
-/

namespace A259088.P15331205341153565723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000105 (1 + n) - A259087 (n + 1)

end

end A259088.P15331205341153565723

/-! ## A259088.P194945056411489900

`∑[A283109(n)]+1-A259087(n+1)`
-/

namespace A259088.P194945056411489900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283109 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 - A259087 (n + 1)

end

end A259088.P194945056411489900

/-! ## A259088.P4264460744355904001

`A006765(n+1)+1-A259087(n+1)`
-/

namespace A259088.P4264460744355904001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006765 (n + 1) + (1 - A259087 (n + 1))

end

end A259088.P4264460744355904001

/-! ## A259088.P8524798596296985195

`A054359(n+1)+A054360(n+1)-A259087(n+1)`
-/

namespace A259088.P8524798596296985195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054359 (n + 1) + (A054360 (n + 1) - A259087 (n + 1))

end

end A259088.P8524798596296985195

/-!
# A259089: Least k such that 2^k has at least n consecutive 2's in its decimal representation.

The programs for A259089, there is no canonical definition to state claims against.
-/

/-! ## A259089.P7704252925277821042

`A131536(or(n, A007083(n+2)))`
-/

namespace A259089.P7704252925277821042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131536 (Int.lor (n : ℤ) (A007083 (n + 2))).toNat

end

end A259089.P7704252925277821042

/-!
# A259090: Number of symmetrical n-celled polyominoes.

The programs for A259090, there is no canonical definition to state claims against.
-/

/-! ## A259090.P3994601736352536919

`A000105(n+1)-A006749(n+1)`
-/

namespace A259090.P3994601736352536919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000105 (n + 1) - A006749 (n + 1)

end

end A259090.P3994601736352536919

/-! ## A259090.P16708290074613307958

`A006765(n+1)+1-A006749(n+1)`
-/

namespace A259090.P16708290074613307958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006765 (n + 1) + (1 - A006749 (n + 1))

end

end A259090.P16708290074613307958

/-! ## A259090.P2933865216466871415

`A006746(n+1)+A144554(n+1)+A006748(n+1)`
-/

namespace A259090.P2933865216466871415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006746 (n + 1) + (A144554 (n + 1) + A006748 (n + 1))

end

end A259090.P2933865216466871415

/-! ## A259090.P14755148234628778643

`A006747(n+1)+A144553(n+1)+A030227(n+1)`
-/

namespace A259090.P14755148234628778643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006747 (n + 1) + (A144553 (n + 1) + A030227 (n + 1))

end

end A259090.P14755148234628778643

/-! ## A259090.P7798614006294221748

`A000988(n+1)-(A030228(n+1)+A006749(n+1))`
-/

namespace A259090.P7798614006294221748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000988 (n + 1) - (A030228 (n + 1) + A006749 (n + 1))

end

end A259090.P7798614006294221748

/-! ## A259090.P17855047712057255489

`A030227(n+1)+A030228(n+1)-A006749(n+1)`
-/

namespace A259090.P17855047712057255489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030227 (n + 1) + (A030228 (n + 1) - A006749 (n + 1))

end

end A259090.P17855047712057255489

/-!
# A259094: From the Lecture Hall Theorem: array read by antidiagonals: T(n,k) = number of partitions of n into odd parts of size < 2k.

The programs for A259094, there is no canonical definition to state claims against.
-/

/-! ## A259094.P13884036129093666333

`A097305(A082156(n+1))`
-/

namespace A259094.P13884036129093666333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097305 (A082156 (n + 1)).toNat

end

end A259094.P13884036129093666333

/-! ## A259094.P11071829609451062702

`A356852(A137855(n+1))`
-/

namespace A259094.P11071829609451062702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356852 (A137855 (n + 1)).toNat

end

end A259094.P11071829609451062702

/-! ## A259094.P16361457894205548673

`A043537(A263791(1+n)+1)`
-/

namespace A259094.P16361457894205548673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043537 (A263791 (1 + n) + 1).toNat

end

end A259094.P16361457894205548673

/-! ## A259094.P14611312279454282799

`A183027(A362043(n))`
-/

namespace A259094.P14611312279454282799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183027 (A362043 n).toNat

end

end A259094.P14611312279454282799

/-! ## A259094.P12334987787624578549

`A094916(A245163(n+2))`
-/

namespace A259094.P12334987787624578549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094916 (A245163 (n + 2)).toNat

end

end A259094.P12334987787624578549

/-!
# A259095: Triangle read by rows: T(n,r) = number of arrangements of n pennies in rows, with r contiguous pennies in the bottom row, and each higher row consisting of contiguous pennies, each touching two pennies in the row below (1 <= r <= n).

The programs for A259095, there is no canonical definition to state claims against.
-/

/-! ## A259095.P1808979323953177240

`A004218(ceil(7^A089595(n)))`
-/

namespace A259095.P1808979323953177240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004218 ⌈(7 : ℚ) ^ (A089595 n : ℤ)⌉.toNat

end

end A259095.P1808979323953177240

/-! ## A259095.P10976694674014577194

`A001222(ceil(13^A089595(n)))`
-/

namespace A259095.P10976694674014577194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ⌈(13 : ℚ) ^ (A089595 n : ℤ)⌉.toNat

end

end A259095.P10976694674014577194

/-! ## A259095.P6422682011496419338

`A000005(ceil(13^A089595(n)))-1`
-/

namespace A259095.P6422682011496419338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ⌈(13 : ℚ) ^ (A089595 n : ℤ)⌉.toNat - 1

end

end A259095.P6422682011496419338

/-! ## A259095.P11714689144769239134

`A001202(ceil(10^A089595(n)))%5`
-/

namespace A259095.P11714689144769239134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001202 ⌈(10 : ℚ) ^ (A089595 n : ℤ)⌉.toNat) 5

end

end A259095.P11714689144769239134

/-! ## A259095.P11832746767840061134

`val(A000292(ceil(10^A089595(n))), 5)`
-/

namespace A259095.P11832746767840061134
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000292 ⌈(10 : ℚ) ^ (A089595 n : ℤ)⌉.toNat).toNat 5

end

end A259095.P11832746767840061134

/-!
# A259096: a(n) = A000785(n) - A005575(n-1).

The programs for A259096, there is no canonical definition to state claims against.
-/

/-! ## A259096.P17843432490714948648

`A000785(n+2)-A005575(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A259096.P17843432490714948648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000785 (n + 2) - A005575 (n + 1)

end

end A259096.P17843432490714948648

/-! ## A259096.P9321213268977432720

`floor(A175342(A001519(n))/80)`
-/

namespace A259096.P9321213268977432720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A175342 (A001519 n).toNat : ℚ) / 80⌋

end

end A259096.P9321213268977432720

/-! ## A259096.P14409278323675263524

`A003056(A319759(n)*A328601(n+2))`
-/

namespace A259096.P14409278323675263524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A319759 n * A328601 (n + 2)).toNat

end

end A259096.P14409278323675263524

/-! ## A259096.P16828815323749812647

`A035573(A035584(2*(n+2))^A035591(n+3))`
-/

namespace A259096.P16828815323749812647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035573 (SequenceMachineLib.roundAway ((A035584 (2 * (n + 2)) : ℚ) ^ (A035591 (n + 3) : ℤ))).toNat

end

end A259096.P16828815323749812647

/-!
# A259098: Row sums of A146565.

The programs for A259098, the canonical program `A259098.P3880492415807813911` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A259098 has offset 0).

The definition of A259098 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A259098.P13387310001875059949

`ogf((1-x^2+2x^5)/(1-2x))`
-/

namespace A259098.P13387310001875059949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 0, 0, 2] [1, -2] n

end

end A259098.P13387310001875059949

namespace A259098

/-- `ogf((1-x^2+2x^5)/(1-2x))` -/
def P13387310001875059949.Spec : Prop :=
  ∀ n, P13387310001875059949.a n = A259098 n

end A259098

/-! ## A259098.P3880492415807813911

`2*(char[5]+a(n-1))` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A259098

/-- `2*(char[5]+a(n-1))` -/
def P3880492415807813911.Spec : Prop :=
  ∀ n, (P3880492415807813911.a n : ℤ) = A259098 n

theorem P3880492415807813911.correct : P3880492415807813911.Spec := by
  intro n
  simp only [A259098]

end A259098

/-! ## A259098.P11736893728213745142

`A004524(ceil(3*2^(n-3))+ceil(5*2^(n-2)))`
-/

namespace A259098.P11736893728213745142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (⌈3 * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)⌉ + ⌈5 * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌉).toNat

end

end A259098.P11736893728213745142

namespace A259098

/-- `A004524(ceil(3*2^(n-3))+ceil(5*2^(n-2)))` -/
def P11736893728213745142.Spec : Prop :=
  ∀ n, P11736893728213745142.a n = A259098 n

end A259098

/-! ## A259098.P9520377757226278687

`A245453(A261930(n))`
-/

namespace A259098.P9520377757226278687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245453 (A261930 n).toNat

end

end A259098.P9520377757226278687

namespace A259098

/-- `A245453(A261930(n))` -/
def P9520377757226278687.Spec : Prop :=
  ∀ n, P9520377757226278687.a n = A259098 n

end A259098

/-!
# A259099: Triangle read by rows: Kreweras's "Rule A_4 left thickness" numbers.

The programs for A259099, there is no canonical definition to state claims against.
-/

/-! ## A259099.P5040416388684982173

`A059268(n)*A338331(A168216(n))`
-/

namespace A259099.P5040416388684982173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A338331 (A168216 n).toNat

end

end A259099.P5040416388684982173

/-! ## A259099.P17164708985040925554

`A000005(C(A371185(n+1), A259016(n)))`
-/

namespace A259099.P17164708985040925554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.choose (A371185 (n + 1)).toNat (A259016 n).toNat)

end

end A259099.P17164708985040925554

