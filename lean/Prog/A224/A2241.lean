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
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C045
import Seq.B000.C046
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C005
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B007.C000
import Seq.B008.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A224100: Denominators of poly-Cauchy numbers c_n^(5).

The programs for A224100, there is no canonical definition to state claims against.
-/

/-! ## A224100.P882335113282792412

`A224096(n)²/A290318(∑[n])`
-/

namespace A224100.P882335113282792412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224096 n ^ 2 : ℚ) / (A290318 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A224100.P882335113282792412

/-! ## A224100.P3301638596515958772

`A224096(n)/A290318(A000217(n))*A224096(n)`
-/

namespace A224100.P3301638596515958772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224096 n : ℚ) / (A290318 (A000217 n).toNat : ℚ) * (A224096 n : ℚ)

end

end A224100.P3301638596515958772

/-! ## A224100.P4944733293608159532

`A224096(n)²/A290318(A000217(n))%A188378(n)`
-/

namespace A224100.P4944733293608159532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224096 n ^ 2 : ℚ) / (Int.tmod (A290318 (A000217 n).toNat) (A188378 n) : ℚ)

end

end A224100.P4944733293608159532

/-! ## A224100.P4537340288721402222

`A224096(n)²/(A290318(A000217(n))+A070140(n+1))`
-/

namespace A224100.P4537340288721402222
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224096 n ^ 2 : ℚ) / (A290318 (A000217 n).toNat + A070140 (n + 1) : ℚ)

end

end A224100.P4537340288721402222

/-! ## A224100.P11271227104076379373

`A224096(n)²/A290318(A000217(n))^A319689(n+1)`
-/

namespace A224100.P11271227104076379373
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224096 n ^ 2 : ℚ) / (A290318 (A000217 n).toNat : ℚ) ^ (A319689 (n + 1) : ℤ)

end

end A224100.P11271227104076379373

/-!
# A224103: Denominators of poly-Cauchy numbers of the second kind hat c_n^(3).

The programs for A224103, there is no canonical definition to state claims against.
-/

/-! ## A224103.P11895231387115269653

`lcm(A224096(n), A233511(A025543(n)))`
-/

namespace A224103.P11895231387115269653
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A224096 n) (A233511 (A025543 n).toNat)

end

end A224103.P11895231387115269653

/-! ## A224103.P11500849200616666473

`A224096(A004905(n+1))*A336850(n+1)`
-/

namespace A224103.P11500849200616666473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224096 (A004905 (n + 1)).toNat * A336850 (n + 1)

end

end A224103.P11500849200616666473

/-! ## A224103.P3530535808089924381

`A224098(n)/A003418(A004905(n+1)+1)`
-/

namespace A224103.P3530535808089924381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224098 n : ℚ) / (A003418 (A004905 (n + 1) + 1).toNat : ℚ)

end

end A224103.P3530535808089924381

/-! ## A224103.P3532226456001655747

`A009194(2*n+5)*A224096(A004905(n+1))`
-/

namespace A224103.P3532226456001655747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009194 (2 * n + 5) * A224096 (A004905 (n + 1)).toNat

end

end A224103.P3532226456001655747

/-! ## A224103.P3112076259842263201

`A219247(n)²/A290318(∑[n])*A336850(n+1)`
-/

namespace A224103.P3112076259842263201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219247 n ^ 2 : ℚ) / (A290318 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) * (A336850 (n + 1) : ℚ)

end

end A224103.P3112076259842263201

/-!
# A224105: Denominators of poly-Cauchy numbers of the second kind hat c_n^(4).

The programs for A224105, there is no canonical definition to state claims against.
-/

/-! ## A224105.P10292532422941538734

`A224096(n)²/(A002790(n)*A003418(A032555(n+1)))`
-/

namespace A224105.P10292532422941538734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224096 n ^ 2 : ℚ) / (A002790 n * A003418 (A032555 (n + 1)).toNat : ℚ)

end

end A224105.P10292532422941538734

/-! ## A224105.P14259245414765395008

`(A006233(n)*A007407(A032555(n+1)))²/A224094(n)`
-/

namespace A224105.P14259245414765395008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A006233 n * A007407 (A032555 (n + 1)).toNat) ^ 2 : ℚ) / (A224094 n : ℚ)

end

end A224105.P14259245414765395008

/-! ## A224105.P8365316118366490992

`(A006233(n)*A007407(A276142(n+1)))²/A224094(n)`
-/

namespace A224105.P8365316118366490992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A006233 n * A007407 (A276142 (n + 1)).toNat) ^ 2 : ℚ) / (A224094 n : ℚ)

end

end A224105.P8365316118366490992

/-! ## A224105.P15004206849643323987

`(A109935(A032555(n+1))*A219247(n))²/A224094(n)`
-/

namespace A224105.P15004206849643323987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A109935 (A032555 (n + 1)).toNat * A219247 n) ^ 2 : ℚ) / (A224094 n : ℚ)

end

end A224105.P15004206849643323987

/-! ## A224105.P16198593937026287634

`A003418(A032555(n+1))*A224103(n)/A028234((n+1)²)`
-/

namespace A224105.P16198593937026287634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 (A032555 (n + 1)).toNat * A224103 n : ℚ) / (A028234 ((n + 1) ^ 2) : ℚ)

end

end A224105.P16198593937026287634

/-!
# A224107: Denominators of poly-Cauchy numbers of the second kind hat c_n^(5).

The programs for A224107, there is no canonical definition to state claims against.
-/

/-! ## A224107.P2435872569662263649

`A224100(n)*A300649(A300649(2*n+3))`
-/

namespace A224107.P2435872569662263649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224100 n * A300649 (A300649 (2 * n + 3)).toNat

end

end A224107.P2435872569662263649

/-! ## A224107.P14913087013472045604

`A224103(n)²/(A000189(A126646(n))*A006233(n))`
-/

namespace A224107.P14913087013472045604
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224103 n ^ 2 : ℚ) / (A000189 (A126646 n).toNat * A006233 n : ℚ)

end

end A224107.P14913087013472045604

/-! ## A224107.P12869106110147536297

`A003418(A004905(n+2))*A224098(n)`
-/

namespace A224107.P12869106110147536297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (A004905 (n + 2)).toNat * A224098 n

end

end A224107.P12869106110147536297

/-! ## A224107.P8787090370364274676

`A000290(A109935(n+1))*A002790(n)*A109935(n+1)²`
-/

namespace A224107.P8787090370364274676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A109935 (n + 1)).toNat * A002790 n * A109935 (n + 1) ^ 2

end

end A224107.P8787090370364274676

/-! ## A224107.P12924833963625811188

`A003418(A032555(n+1))*A224098(n)`
-/

namespace A224107.P12924833963625811188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (A032555 (n + 1)).toNat * A224098 n

end

end A224107.P12924833963625811188

/-!
# A224108: Numbers k such that tau(k) divides k, sigma(k) and phi(k).

The programs for A224108, there is no canonical definition to state claims against.
-/

/-! ## A224108.P9917678287824453944

`A031176(A349193(n+1))*A263874(n+1)`
-/

namespace A224108.P9917678287824453944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031176 (A349193 (n + 1)).toNat * A263874 (n + 1)

end

end A224108.P9917678287824453944

/-!
# A224111: Number of nX3 0..3 arrays with row sums and column sums unimodal.

The programs for A224111, there is no canonical definition to state claims against.
-/

/-! ## A224111.P135764285438148722

`A224113(∑[n+2]+4)`
-/

namespace A224111.P135764285438148722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224113 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224111.P135764285438148722

/-!
# A224112: Number of nX4 0..3 arrays with row sums and column sums unimodal.

The programs for A224112, there is no canonical definition to state claims against.
-/

/-! ## A224112.P5086163656425057593

`A224113(A141214(n)+7)`
-/

namespace A224112.P5086163656425057593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224113 (A141214 n + 7).toNat

end

end A224112.P5086163656425057593

/-!
# A224114: T(n,k) = Number of idempotent n X n 0..k matrices of rank 2.

The programs for A224114, there is no canonical definition to state claims against.
-/

/-! ## A224114.P12674535233940318603

`A330101(A101030(n+1))`
-/

namespace A224114.P12674535233940318603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330101 (A101030 (n + 1)).toNat

end

end A224114.P12674535233940318603

/-! ## A224114.P1614494013817603397

`A244644(A271075(n+1))`
-/

namespace A224114.P1614494013817603397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244644 (A271075 (n + 1)).toNat

end

end A224114.P1614494013817603397

/-! ## A224114.P14754935361704836995

`A229744(A396800(n+1))`
-/

namespace A224114.P14754935361704836995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229744 (A396800 (n + 1)).toNat

end

end A224114.P14754935361704836995

/-! ## A224114.P7340399410555925086

`A166301(3*A361839(n))`
-/

namespace A224114.P7340399410555925086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166301 (3 * A361839 n).toNat

end

end A224114.P7340399410555925086

/-! ## A224114.P7801446602422760301

`A243178(2^A079520(n))`
-/

namespace A224114.P7801446602422760301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243178 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A079520 n : ℤ))).toNat

end

end A224114.P7801446602422760301

/-!
# A224115: Number of idempotent 4X4 0..n matrices of rank 2.

The programs for A224115, there is no canonical definition to state claims against.
-/

/-! ## A224115.P13174757968451327335

`A224118(A141214(n)+7)`
-/

namespace A224115.P13174757968451327335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224118 (A141214 n + 7).toNat

end

end A224115.P13174757968451327335

/-! ## A224115.P5688562481373375348

`A224114(A020752(n+1))`
-/

namespace A224115.P5688562481373375348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224114 (A020752 (n + 1)).toNat

end

end A224115.P5688562481373375348

/-!
# A224116: Number of idempotent 5X5 0..n matrices of rank 2.

The programs for A224116, there is no canonical definition to state claims against.
-/

/-! ## A224116.P18103442910462370598

`A224114(A167499(n+3))`
-/

namespace A224116.P18103442910462370598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224114 (A167499 (n + 3)).toNat

end

end A224116.P18103442910462370598

/-!
# A224117: Number of idempotent n X n 0..1 matrices of rank n-2.

The programs for A224117, there is no canonical definition to state claims against.
-/

/-! ## A224117.P11694984366767468774

`A224118(∑[1+n])`
-/

namespace A224117.P11694984366767468774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224118 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A224117.P11694984366767468774

/-! ## A224117.P5395157359745824344

`record[A224118(∑[A057979(n)])]`
-/

namespace A224117.P5395157359745824344
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224118 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224117.P5395157359745824344

/-! ## A224117.P17936273722407799676

`record[A224118(Δ[A160790(n)])]`
-/

namespace A224117.P17936273722407799676
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160790 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224118 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224117.P17936273722407799676

/-! ## A224117.P3917504367083139096

`record[A224118(record[A102547(n)])]`
-/

namespace A224117.P3917504367083139096
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102547 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224118 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224117.P3917504367083139096

/-! ## A224117.P5450541222012012842

`record[A224118(record[A278929(n)])]`
-/

namespace A224117.P5450541222012012842
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278929 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224118 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224117.P5450541222012012842

/-!
# A224118: T(n,k)=Number of idempotent n X n 0..k matrices of rank n-2.

The programs for A224118, there is no canonical definition to state claims against.
-/

/-! ## A224118.P10830158143568778468

`A010434(A271339(n+1)+1)`
-/

namespace A224118.P10830158143568778468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010434 (A271339 (n + 1) + 1).toNat

end

end A224118.P10830158143568778468

/-! ## A224118.P9633991156387302926

`A133134(A271075(n+1)+1)`
-/

namespace A224118.P9633991156387302926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133134 (A271075 (n + 1) + 1).toNat

end

end A224118.P9633991156387302926

/-! ## A224118.P14166226796758879118

`69%A330229(A268956(n+1))`
-/

namespace A224118.P14166226796758879118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 69 (A330229 (A268956 (n + 1)).toNat)

end

end A224118.P14166226796758879118

/-! ## A224118.P9085891610387479446

`A071542(A079520(n)^A059268(n))`
-/

namespace A224118.P9085891610387479446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071542 (SequenceMachineLib.roundAway ((A079520 n : ℚ) ^ (A059268 n : ℤ))).toNat

end

end A224118.P9085891610387479446

/-!
# A224119: Number of idempotent 5X5 0..n matrices of rank 3.

The programs for A224119, there is no canonical definition to state claims against.
-/

/-! ## A224119.P10232890902534437920

`A224118((n²+9*n+4)/2+13)`
-/

namespace A224119.P10232890902534437920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224118 (SequenceMachineLib.roundAway ((n ^ 2 + 9 * n + 4 : ℚ) / 2 + 13)).toNat

end

end A224119.P10232890902534437920

/-!
# A224120: Number of idempotent 6 X 6 0..n matrices of rank 4.

The programs for A224120, there is no canonical definition to state claims against.
-/

/-! ## A224120.P7684708780566916979

`A224118(A167499(n+4)+1)`
-/

namespace A224120.P7684708780566916979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224118 (A167499 (n + 4) + 1).toNat

end

end A224120.P7684708780566916979

/-!
# A224121: Number of nX3 0..3 arrays with row sums nondecreasing and column sums unimodal.

The programs for A224121, there is no canonical definition to state claims against.
-/

/-! ## A224121.P17747141343718264813

`A224123(∑[n+3]+1)`
-/

namespace A224121.P17747141343718264813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224123 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224121.P17747141343718264813

/-! ## A224121.P17188746098749104583

`record[A224123(A365231(n+5)-3)]`
-/

namespace A224121.P17188746098749104583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224123 (A365231 (n + 5) - 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224121.P17188746098749104583

/-!
# A224122: Number of nX4 0..3 arrays with row sums nondecreasing and column sums unimodal.

The programs for A224122, there is no canonical definition to state claims against.
-/

/-! ## A224122.P7943564997156947746

`A224123(∑[n+4]+3)`
-/

namespace A224122.P7943564997156947746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224123 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A224122.P7943564997156947746

/-!
# A224123: T(n,k) is the number of n X k 0..3 arrays with row sums nondecreasing and column sums unimodal.

The programs for A224123, there is no canonical definition to state claims against.
-/

/-! ## A224123.P2130057259908085112

`A224173(n+1)+A023936(A023143(n+1))`
-/

namespace A224123.P2130057259908085112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (n + 1) + A023936 (A023143 (n + 1)).toNat

end

end A224123.P2130057259908085112

/-!
# A224124: Number of 2Xn 0..3 arrays with row sums nondecreasing and column sums unimodal.

The programs for A224124, there is no canonical definition to state claims against.
-/

/-! ## A224124.P6314793231926955891

`A224123(∑[n+1]+2)`
-/

namespace A224124.P6314793231926955891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224123 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A224124.P6314793231926955891

/-!
# A224125: Number of 3Xn 0..3 arrays with row sums nondecreasing and column sums unimodal.

The programs for A224125, there is no canonical definition to state claims against.
-/

/-! ## A224125.P13957691953058209202

`A224123(∑[n+2]+4)`
-/

namespace A224125.P13957691953058209202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224123 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224125.P13957691953058209202

/-!
# A224126: Number of 4Xn 0..3 arrays with row sums nondecreasing and column sums unimodal.

The programs for A224126, there is no canonical definition to state claims against.
-/

/-! ## A224126.P13773274945576448266

`A224123(∑[n+3]+7)`
-/

namespace A224126.P13773274945576448266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224123 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224126.P13773274945576448266

/-!
# A224127: Number of n X n 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224127, there is no canonical definition to state claims against.
-/

/-! ## A224127.P14543668726143267614

`A224133(∑[4*n]+1)`
-/

namespace A224127.P14543668726143267614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224127.P14543668726143267614

/-! ## A224127.P17230328921530373154

`record[A224133(A330613(n+1))]`
-/

namespace A224127.P17230328921530373154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224127.P17230328921530373154

/-! ## A224127.P3621285969341367296

`record[A003982(n)*A224133(n+1)]`
-/

namespace A224127.P3621285969341367296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A224133 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224127.P3621285969341367296

/-! ## A224127.P1468131461100690649

`record[gcd(A114327(n), A224133(n+1))]`
-/

namespace A224127.P1468131461100690649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A224133 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224127.P1468131461100690649

/-! ## A224127.P12852328313264425272

`record[-(A224133(n+1)*A308778(2*n+1))]`
-/

namespace A224127.P12852328313264425272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A224133 (n + 1) * A308778 (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224127.P12852328313264425272

/-!
# A224128: Number of n X 3 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224128, the canonical program `A224128.P16560443898464896810` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224128 has offset 1).

The definition of A224128 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 179 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224128.P5145110851536982232

`ogf((4+2x^2)/(1-4x+2x^2-2x^3))`
-/

namespace A224128.P5145110851536982232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 0, 2] [1, -4, 2, -2] n

end

end A224128.P5145110851536982232

namespace A224128

/-- `ogf((4+2x^2)/(1-4x+2x^2-2x^3))` -/
def P5145110851536982232.Spec : Prop :=
  ∀ n, P5145110851536982232.a n = A224128 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5145110851536982232.correct : P5145110851536982232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224128, Nat.add_sub_cancel, A224128.P5145110851536982232.a, A224128.P16560443898464896810.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A224128

/-! ## A224128.P16560443898464896810

`4*a(n-1)-2*a(n-2)+2*a(n-3)` with `a(0)=4, a(1)=16, a(2)=58`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224128

/-- `4*a(n-1)-2*a(n-2)+2*a(n-3)` -/
def P16560443898464896810.Spec : Prop :=
  ∀ n, P16560443898464896810.a n = A224128 (n + 1)

theorem P16560443898464896810.correct : P16560443898464896810.Spec := by
  intro n
  simp only [A224128, Nat.add_sub_cancel]

end A224128

/-! ## A224128.P10735129161470820270

`A224133(∑[n+3]+1)`
-/

namespace A224128.P10735129161470820270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224128.P10735129161470820270

namespace A224128

/-- `A224133(∑[n+3]+1)` -/
def P10735129161470820270.Spec : Prop :=
  ∀ n, P10735129161470820270.a n = A224128 (n + 1)

end A224128

/-!
# A224129: Number of n X 4 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224129, the canonical program `A224129.P11267183911522357134` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224129 has offset 1).

The definition of A224129 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224129.P16175246858046482807

`ogf((5+6x^2+4x^3)/(1-5x+5x^2-2x^3-4x^4))`
-/

namespace A224129.P16175246858046482807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 0, 6, 4] [1, -5, 5, -2, -4] n

end

end A224129.P16175246858046482807

namespace A224129

/-- `ogf((5+6x^2+4x^3)/(1-5x+5x^2-2x^3-4x^4))` -/
def P16175246858046482807.Spec : Prop :=
  ∀ n, P16175246858046482807.a n = A224129 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16175246858046482807.correct : P16175246858046482807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224129, Nat.add_sub_cancel, A224129.P16175246858046482807.a, A224129.P11267183911522357134.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A224129

/-! ## A224129.P11267183911522357134

`5*a(n-1)-5*a(n-2)+2*a(n-3)+4*a(n-4)` with `a(0)=5, a(1)=25, a(2)=106, a(3)=419`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224129

/-- `5*a(n-1)-5*a(n-2)+2*a(n-3)+4*a(n-4)` -/
def P11267183911522357134.Spec : Prop :=
  ∀ n, P11267183911522357134.a n = A224129 (n + 1)

theorem P11267183911522357134.correct : P11267183911522357134.Spec := by
  intro n
  simp only [A224129, Nat.add_sub_cancel]

end A224129

/-! ## A224129.P2174454997369755693

`A224133(∑[4+n]+3)`
-/

namespace A224129.P2174454997369755693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A224129.P2174454997369755693

namespace A224129

/-- `A224133(∑[4+n]+3)` -/
def P2174454997369755693.Spec : Prop :=
  ∀ n, P2174454997369755693.a n = A224129 (n + 1)

end A224129

/-!
# A224130: Number of n X 5 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224130, the canonical program `A224130.P14768659758911121698` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224130 has offset 1).

The definition of A224130 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 162 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224130.P14768659758911121698

`ogf((6+13x^2+10x^3+8x^4)/(1-6x+9x^2-4x^3-2x^4-8x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224130

/-- `ogf((6+13x^2+10x^3+8x^4)/(1-6x+9x^2-4x^3-2x^4-8x^5))` -/
def P14768659758911121698.Spec : Prop :=
  ∀ n, P14768659758911121698.a n = A224130 (n + 1)

theorem P14768659758911121698.correct : P14768659758911121698.Spec := by
  intro n
  simp only [A224130, Nat.add_sub_cancel]

end A224130

/-! ## A224130.P8054761519698237053

`A224133(A046691(n+3))`
-/

namespace A224130.P8054761519698237053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (A046691 (n + 3)).toNat

end

end A224130.P8054761519698237053

namespace A224130

/-- `A224133(A046691(n+3))` -/
def P8054761519698237053.Spec : Prop :=
  ∀ n, P8054761519698237053.a n = A224130 (n + 1)

end A224130

/-!
# A224131: Number of n X 6 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224131, the canonical program `A224131.P1999286170483365382` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224131 has offset 1).

The definition of A224131 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 159 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224131.P1999286170483365382

`ogf((7+24x^2+19x^3+20x^4+16x^5)/(1-7x+14x^2-9x^3-4x^5-16x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224131

/-- `ogf((7+24x^2+19x^3+20x^4+16x^5)/(1-7x+14x^2-9x^3-4x^5-16x^6))` -/
def P1999286170483365382.Spec : Prop :=
  ∀ n, P1999286170483365382.a n = A224131 (n + 1)

theorem P1999286170483365382.correct : P1999286170483365382.Spec := by
  intro n
  simp only [A224131, Nat.add_sub_cancel]

end A224131

/-! ## A224131.P8547995653040871331

`A224133(A052905(n+3))`
-/

namespace A224131.P8547995653040871331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (A052905 (n + 3)).toNat

end

end A224131.P8547995653040871331

namespace A224131

/-- `A224133(A052905(n+3))` -/
def P8547995653040871331.Spec : Prop :=
  ∀ n, P8547995653040871331.a n = A224131 (n + 1)

end A224131

/-!
# A224132: Number of n X 7 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224132, the canonical program `A224132.P11487305102645089380` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224132 has offset 1).

The definition of A224132 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 156 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224132.P11487305102645089380

`ogf((8+40x^2+32x^3+41x^4+40x^5+32x^6)/(1-8x+20x^2-18x^3+4x^4-2x^5-8x^6-32x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224132

/-- `ogf((8+40x^2+32x^3+41x^4+40x^5+32x^6)/(1-8x+20x^2-18x^3+4x^4-2x^5-8x^6-32x^7))` -/
def P11487305102645089380.Spec : Prop :=
  ∀ n, P11487305102645089380.a n = A224132 (n + 1)

theorem P11487305102645089380.correct : P11487305102645089380.Spec := by
  intro n
  simp only [A224132, Nat.add_sub_cancel]

end A224132

/-! ## A224132.P13478361932966059595

`A224133(A055999(n+4))`
-/

namespace A224132.P13478361932966059595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (A055999 (n + 4)).toNat

end

end A224132.P13478361932966059595

namespace A224132

/-- `A224133(A055999(n+4))` -/
def P13478361932966059595.Spec : Prop :=
  ∀ n, P13478361932966059595.a n = A224132 (n + 1)

end A224132

/-!
# A224133: T(n,k)=Number of nXk 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224133, there is no canonical definition to state claims against.
-/

/-! ## A224133.P9369452855312910311

`A223949(n+1)+A184946(A099927(n))`
-/

namespace A224133.P9369452855312910311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223949 (n + 1) + A184946 (A099927 n).toNat

end

end A224133.P9369452855312910311

/-! ## A224133.P14112361333158283345

`A250361(n+1)-A173068(A059922(n))`
-/

namespace A224133.P14112361333158283345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250361 (n + 1) - A173068 (A059922 n).toNat

end

end A224133.P14112361333158283345

/-! ## A224133.P13901762855858858737

`A250361(n+1)-A166352(A174546(n))`
-/

namespace A224133.P13901762855858858737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250361 (n + 1) - A166352 (A174546 n).toNat

end

end A224133.P13901762855858858737

/-! ## A224133.P2185794059679176419

`A223949(n+1)-A088194(A294950(n))`
-/

namespace A224133.P2185794059679176419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223949 (n + 1) - A088194 (A294950 n).toNat

end

end A224133.P2185794059679176419

/-! ## A224133.P797706462259503505

`A369054(A059024(n+5))+A223949(n+1)`
-/

namespace A224133.P797706462259503505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369054 (A059024 (n + 5)).toNat + A223949 (n + 1)

end

end A224133.P797706462259503505

/-!
# A224134: Number of 3 X n 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224134, the canonical program `A224134.P1472643126715603102` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224134 has offset 1).

The definition of A224134 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224134.P13966937376406699556

`ogf((8-5x-2x^2+4x^3-x^4)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A224134.P13966937376406699556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -5, -2, 4, -1] [1, -4, 6, -4, 1] n

end

end A224134.P13966937376406699556

namespace A224134

/-- `ogf((8-5x-2x^2+4x^3-x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P13966937376406699556.Spec : Prop :=
  ∀ n, P13966937376406699556.a n = A224134 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13966937376406699556.correct : P13966937376406699556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224134, Nat.add_sub_cancel, A224134.P13966937376406699556.a, A224134.P1472643126715603102.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A224134

/-! ## A224134.P1472643126715603102

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=8, a(1)=27, a(2)=58, a(3)=106, a(4)=175`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224134

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1472643126715603102.Spec : Prop :=
  ∀ n, P1472643126715603102.a n = A224134 (n + 1)

theorem P1472643126715603102.correct : P1472643126715603102.Spec := by
  intro n
  simp only [A224134, Nat.add_sub_cancel]

end A224134

/-! ## A224134.P16376043489473438166

`A267370(n)+A224039(n+1)`
-/

namespace A224134.P16376043489473438166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267370 n + A224039 (n + 1)

end

end A224134.P16376043489473438166

namespace A224134

/-- `A267370(n)+A224039(n+1)` -/
def P16376043489473438166.Spec : Prop :=
  ∀ n, P16376043489473438166.a n = A224134 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16376043489473438166.correct : P16376043489473438166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224134] [A224134.P16376043489473438166.a, A224134.P1472643126715603102.a] [A224039, A224039.P3416921023407590360.a, A267370, A267370.P17383826425187002967.a, A002411, A002411.P3000284336972342338.a, A028895, A028895.P13551597639118349483.a]

end A224134

/-! ## A224134.P11473182626309444857

`A224039(n+1)+∑[A140091(n)]`
-/

namespace A224134.P11473182626309444857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224039 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224134.P11473182626309444857

namespace A224134

/-- `A224039(n+1)+∑[A140091(n)]` -/
def P11473182626309444857.Spec : Prop :=
  ∀ n, P11473182626309444857.a n = A224134 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11473182626309444857.correct : P11473182626309444857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224134] [A224134.P11473182626309444857.f1, A224134.P11473182626309444857.a, A224134.P1472643126715603102.a] [A140091, A140091.P14997291960642192641.a, A224039, A224039.P3416921023407590360.a]

end A224134

/-! ## A224134.P16571605010870006195

`∑[A017365(n)+A000217(A004275(n))]`
-/

namespace A224134.P16571605010870006195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017365 n + A000217 (A004275 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224134.P16571605010870006195

namespace A224134

/-- `∑[A017365(n)+A000217(A004275(n))]` -/
def P16571605010870006195.Spec : Prop :=
  ∀ n, P16571605010870006195.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P3026278978039700203

`∑[A033816(n+1)+char[1]]+n`
-/

namespace A224134.P3026278978039700203
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033816 (n + 1) + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A224134.P3026278978039700203

namespace A224134

/-- `∑[A033816(n+1)+char[1]]+n` -/
def P3026278978039700203.Spec : Prop :=
  ∀ n, P3026278978039700203.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P15466124661723141037

`∑[A033816(n+1)]+(n+1)%A008486(n)`
-/

namespace A224134.P15466124661723141037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Int.tmod (n + 1 : ℤ) (A008486 n)

end

end A224134.P15466124661723141037

namespace A224134

/-- `∑[A033816(n+1)]+(n+1)%A008486(n)` -/
def P15466124661723141037.Spec : Prop :=
  ∀ n, P15466124661723141037.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P13685586366697367899

`∑[A017353(n)+A000124(A004275(n))]`
-/

namespace A224134.P13685586366697367899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 n + A000124 (A004275 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224134.P13685586366697367899

namespace A224134

/-- `∑[A017353(n)+A000124(A004275(n))]` -/
def P13685586366697367899.Spec : Prop :=
  ∀ n, P13685586366697367899.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P4716636652966370600

`ceil(∑[A167614(2*(n+1))]-acot(2*n))`
-/

namespace A224134.P4716636652966370600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167614 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ) - SequenceMachineLib.acot (2 * n : ℝ)⌉

end

end A224134.P4716636652966370600

namespace A224134

/-- `ceil(∑[A167614(2*(n+1))]-acot(2*n))` -/
def P4716636652966370600.Spec : Prop :=
  ∀ n, P4716636652966370600.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P8435937525839372548

`∑[A167614(2*(n+1))]-A000007(n)`
-/

namespace A224134.P8435937525839372548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167614 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000007 n

end

end A224134.P8435937525839372548

namespace A224134

/-- `∑[A167614(2*(n+1))]-A000007(n)` -/
def P8435937525839372548.Spec : Prop :=
  ∀ n, P8435937525839372548.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P15862565229629433437

`A253145(2*n)+∑[A167487(2*n)]`
-/

namespace A224134.P15862565229629433437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167487 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224134.P15862565229629433437

namespace A224134

/-- `A253145(2*n)+∑[A167487(2*n)]` -/
def P15862565229629433437.Spec : Prop :=
  ∀ n, P15862565229629433437.a n = A224134 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15862565229629433437.correct : P15862565229629433437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224134] [A224134.P15862565229629433437.f1, A224134.P15862565229629433437.a, A224134.P1472643126715603102.a] [A167487, A167487.P765205423099107319.a, A253145, A253145.P11100362844238910885.a]

end A224134

/-! ## A224134.P539147004558004117

`xor(∑[A167614(2*n+2)], A000007(n))`
-/

namespace A224134.P539147004558004117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167614 (2 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) (A000007 n)

end

end A224134.P539147004558004117

namespace A224134

/-- `xor(∑[A167614(2*n+2)], A000007(n))` -/
def P539147004558004117.Spec : Prop :=
  ∀ n, P539147004558004117.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P2630453932339315585

`∑[A167614(2*(n+1))]-A036987(2*n)`
-/

namespace A224134.P2630453932339315585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167614 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A036987 (2 * n)

end

end A224134.P2630453932339315585

namespace A224134

/-- `∑[A167614(2*(n+1))]-A036987(2*n)` -/
def P2630453932339315585.Spec : Prop :=
  ∀ n, P2630453932339315585.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P1315044667920005301

`∑[A166136(A103517(n))]-A008486(n)`
-/

namespace A224134.P1315044667920005301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166136 (A103517 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A008486 n

end

end A224134.P1315044667920005301

namespace A224134

/-- `∑[A166136(A103517(n))]-A008486(n)` -/
def P1315044667920005301.Spec : Prop :=
  ∀ n, P1315044667920005301.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P2195361647339970291

`∑[A167499(A103517(n))]-A004273(n)`
-/

namespace A224134.P2195361647339970291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167499 (A103517 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A004273 n

end

end A224134.P2195361647339970291

namespace A224134

/-- `∑[A167499(A103517(n))]-A004273(n)` -/
def P2195361647339970291.Spec : Prop :=
  ∀ n, P2195361647339970291.a n = A224134 (n + 1)

end A224134

/-! ## A224134.P5907435046688785633

`A103517(n)+∑[A000124(A144396(n+1))]`
-/

namespace A224134.P5907435046688785633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A144396 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224134.P5907435046688785633

namespace A224134

/-- `A103517(n)+∑[A000124(A144396(n+1))]` -/
def P5907435046688785633.Spec : Prop :=
  ∀ n, P5907435046688785633.a n = A224134 (n + 1)

end A224134

/-!
# A224135: Number of 4 X n 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224135, the canonical program `A224135.P10693889984467424595` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224135 has offset 1).

The definition of A224135 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224135.P10693889984467424595

`ogf((16+x-37x^2+29x^3+15x^4-22x^5+6x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224135

/-- `ogf((16+x-37x^2+29x^3+15x^4-22x^5+6x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10693889984467424595.Spec : Prop :=
  ∀ n, P10693889984467424595.a n = A224135 (n + 1)

theorem P10693889984467424595.correct : P10693889984467424595.Spec := by
  intro n
  simp only [A224135, Nat.add_sub_cancel]

end A224135

/-! ## A224135.P8654346574418604406

`A224133(A145018(n+4))`
-/

namespace A224135.P8654346574418604406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (A145018 (n + 4)).toNat

end

end A224135.P8654346574418604406

namespace A224135

/-- `A224133(A145018(n+4))` -/
def P8654346574418604406.Spec : Prop :=
  ∀ n, P8654346574418604406.a n = A224135 (n + 1)

end A224135

/-!
# A224136: Number of 5 X n 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224136, the canonical program `A224136.P8108037197463754002` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224136 has offset 1).

The definition of A224136 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224136.P8108037197463754002

`ogf((32+51x-230x^2+152x^3+179x^4-228x^5+18x^6+63x^7-21x^8)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224136

/-- `ogf((32+51x-230x^2+152x^3+179x^4-228x^5+18x^6+63x^7-21x^8)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P8108037197463754002.Spec : Prop :=
  ∀ n, P8108037197463754002.a n = A224136 (n + 1)

theorem P8108037197463754002.correct : P8108037197463754002.Spec := by
  intro n
  simp only [A224136, Nat.add_sub_cancel]

end A224136

/-! ## A224136.P16856651457528565628

`A224133(A167499(n+3))`
-/

namespace A224136.P16856651457528565628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (A167499 (n + 3)).toNat

end

end A224136.P16856651457528565628

namespace A224136

/-- `A224133(A167499(n+3))` -/
def P16856651457528565628.Spec : Prop :=
  ∀ n, P16856651457528565628.a n = A224136 (n + 1)

end A224136

/-!
# A224137: Number of 6 X n 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224137, there is no canonical definition to state claims against.
-/

/-! ## A224137.P11351517404118344411

`A224133(A166136(n+4))`
-/

namespace A224137.P11351517404118344411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (A166136 (n + 4)).toNat

end

end A224137.P11351517404118344411

/-!
# A224138: Number of 7 X n 0..1 arrays with rows nondecreasing and antidiagonals unimodal.

The programs for A224138, there is no canonical definition to state claims against.
-/

/-! ## A224138.P4013243480364144729

`A224133(A167487(n+5))`
-/

namespace A224138.P4013243480364144729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224133 (A167487 (n + 5)).toNat

end

end A224138.P4013243480364144729

/-!
# A224139: Double 1's in binary representations of 2*n-1, converting to decimal and dividing by maximal possible power of 3.

The programs for A224139, the canonical program `A224139.P389130663444024273` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224139 has offset 1).

The definition of A224139 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224139.P389130663444024273

`A038502(A048678(Δ[n²]))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A224139

/-- `A038502(A048678(Δ[n²]))` -/
def P389130663444024273.Spec : Prop :=
  ∀ n, P389130663444024273.a n = A224139 (n + 1)

theorem P389130663444024273.correct : P389130663444024273.Spec := by
  intro n
  simp only [A224139, Nat.add_sub_cancel]

end A224139

/-!
# A224140: Number of n X n 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224140, there is no canonical definition to state claims against.
-/

/-! ## A224140.P10142649592188178485

`A224146((n+1)²+n²)`
-/

namespace A224140.P10142649592188178485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 ((n + 1) ^ 2 + n ^ 2)

end

end A224140.P10142649592188178485

/-! ## A224140.P1302485206826331617

`record[gcd(A114327(n), A224146(n+1))]`
-/

namespace A224140.P1302485206826331617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A224146 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224140.P1302485206826331617

/-!
# A224141: Number of n X 3 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224141, the canonical program `A224141.P11936406545894778637` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224141 has offset 1).

The definition of A224141 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224141.P16253574287553063825

`ogf((7-6x+3x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A224141.P16253574287553063825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -6, 3] [1, -4, 6, -4, 1] n

end

end A224141.P16253574287553063825

namespace A224141

/-- `ogf((7-6x+3x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P16253574287553063825.Spec : Prop :=
  ∀ n, P16253574287553063825.a n = A224141 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16253574287553063825.correct : P16253574287553063825.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224141, Nat.add_sub_cancel, A224141.P16253574287553063825.a, A224141.P11936406545894778637.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A224141

/-! ## A224141.P11264568214099948662

`2/3*(n+1)^3+2*(n+1)²+13/3*(n+1)`
-/

namespace A224141.P11264568214099948662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * ((n + 1) ^ 3 : ℚ) + (2 * (n + 1) ^ 2 : ℚ) + (13 : ℚ) / 3 * (n + 1 : ℚ)

end

end A224141.P11264568214099948662

namespace A224141

/-- `2/3*(n+1)^3+2*(n+1)²+13/3*(n+1)` -/
def P11264568214099948662.Spec : Prop :=
  ∀ n, P11264568214099948662.a n = (A224141 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11264568214099948662.correct : P11264568214099948662.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A224141, Nat.add_sub_cancel, A224141.P11264568214099948662.a, A224141.P11936406545894778637.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A224141, Nat.add_sub_cancel, A224141.P11264568214099948662.a, A224141.P11936406545894778637.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A224141

/-! ## A224141.P11936406545894778637

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=7, a(1)=22, a(2)=49, a(3)=92`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224141

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P11936406545894778637.Spec : Prop :=
  ∀ n, P11936406545894778637.a n = A224141 (n + 1)

theorem P11936406545894778637.correct : P11936406545894778637.Spec := by
  intro n
  simp only [A224141, Nat.add_sub_cancel]

end A224141

/-! ## A224141.P17842906208396071657

`∑[∑[a(n-1)+4]]` with `a(0)=7, a(1)=8`
-/

namespace A224141.P17842906208396071657
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [7, 8] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224141.P17842906208396071657

namespace A224141

/-- `∑[∑[a(n-1)+4]]` -/
def P17842906208396071657.Spec : Prop :=
  ∀ n, (P17842906208396071657.a n : ℤ) = A224141 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17842906208396071657.correct : P17842906208396071657.Spec := by
  sequence_tactic Tactics.keepers_merged [A224141] [A224141.P17842906208396071657.f2, A224141.P17842906208396071657.f1, A224141.P17842906208396071657.a, A224141.P11936406545894778637.a] []

end A224141

/-! ## A224141.P18160176452946184609

`-∑[floor(2/Δ[acot(n+1)])]`
-/

namespace A224141.P18160176452946184609
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n + 1 : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / (f2 (n + 1) - f2 n)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A224141.P18160176452946184609

namespace A224141

/-- `-∑[floor(2/Δ[acot(n+1)])]` -/
def P18160176452946184609.Spec : Prop :=
  ∀ n, P18160176452946184609.a n = A224141 (n + 1)

end A224141

/-! ## A224141.P11431804198080178386

`floor(∑[2/Δ[atan(n+1)]+1])`
-/

namespace A224141.P11431804198080178386
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n + 1 : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 / (f2 (n + 1) - f2 n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A224141.P11431804198080178386

namespace A224141

/-- `floor(∑[2/Δ[atan(n+1)]+1])` -/
def P11431804198080178386.Spec : Prop :=
  ∀ n, P11431804198080178386.a n = A224141 (n + 1)

end A224141

/-! ## A224141.P3827610660960407654

`floor(∑[1-2/Δ[acot(n+1)]])`
-/

namespace A224141.P3827610660960407654
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n + 1 : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 - 2 / (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A224141.P3827610660960407654

namespace A224141

/-- `floor(∑[1-2/Δ[acot(n+1)]])` -/
def P3827610660960407654.Spec : Prop :=
  ∀ n, P3827610660960407654.a n = A224141 (n + 1)

end A224141

/-! ## A224141.P10927119462748255976

`∑[3-∑[a(n-1)-4]]` with `a(0)=-4`
-/

namespace A224141.P10927119462748255976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-4] fun n f2 =>
  f2 (n - 1) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224141.P10927119462748255976

namespace A224141

/-- `∑[3-∑[a(n-1)-4]]` -/
def P10927119462748255976.Spec : Prop :=
  ∀ n, P10927119462748255976.a n = A224141 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10927119462748255976.correct : P10927119462748255976.Spec := by
  sequence_tactic Tactics.keepers_merged [A224141] [A224141.P10927119462748255976.f2, A224141.P10927119462748255976.f1, A224141.P10927119462748255976.a, A224141.P11936406545894778637.a] []

end A224141

/-! ## A224141.P2616242905559201507

`∑[lcm(2, (n+1)²+n+2)]+n+1`
-/

namespace A224141.P2616242905559201507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 ((n + 1) ^ 2 + (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A224141.P2616242905559201507

namespace A224141

/-- `∑[lcm(2, (n+1)²+n+2)]+n+1` -/
def P2616242905559201507.Spec : Prop :=
  ∀ n, (P2616242905559201507.a n : ℤ) = A224141 (n + 1)

end A224141

/-! ## A224141.P14183194786826247843

`∑[A027575(n)]/2`
-/

namespace A224141.P14183194786826247843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027575 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A224141.P14183194786826247843

namespace A224141

/-- `∑[A027575(n)]/2` -/
def P14183194786826247843.Spec : Prop :=
  ∀ n, P14183194786826247843.a n = (A224141 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P14183194786826247843.correct : P14183194786826247843.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A224141] [A224141.P14183194786826247843.f1, A224141.P14183194786826247843.a, A224141.P11936406545894778637.a] [A027575, A027575.P8736278701241271768.a]

end A224141

/-!
# A224142: Number of n X 4 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224142, the canonical program `A224142.P5570728876535868379` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224142 has offset 1).

The definition of A224142 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224142.P3858962070974976730

`ogf((11-9x+4x^2+2x^3+x^4-x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A224142.P3858962070974976730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -9, 4, 2, 1, -1] [1, -5, 10, -10, 5, -1] n

end

end A224142.P3858962070974976730

namespace A224142

/-- `ogf((11-9x+4x^2+2x^3+x^4-x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P3858962070974976730.Spec : Prop :=
  ∀ n, P3858962070974976730.a n = A224142 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3858962070974976730.correct : P3858962070974976730.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A224142, Nat.add_sub_cancel, A224142.P3858962070974976730.a, A224142.P5570728876535868379.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A224142

/-! ## A224142.P5570728876535868379

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=11, a(1)=46, a(2)=124, a(3)=272, a(4)=526, a(5)=930`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224142

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P5570728876535868379.Spec : Prop :=
  ∀ n, P5570728876535868379.a n = A224142 (n + 1)

theorem P5570728876535868379.correct : P5570728876535868379.Spec := by
  intro n
  simp only [A224142, Nat.add_sub_cancel]

end A224142

/-! ## A224142.P17700029864866860751

`A224146(∑[n+4]+3)`
-/

namespace A224142.P17700029864866860751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A224142.P17700029864866860751

namespace A224142

/-- `A224146(∑[n+4]+3)` -/
def P17700029864866860751.Spec : Prop :=
  ∀ n, P17700029864866860751.a n = A224142 (n + 1)

end A224142

/-!
# A224143: Number of n X 5 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224143, the canonical program `A224143.P12095731830425158239` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224143 has offset 1).

The definition of A224143 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224143.P12095731830425158239

`ogf((16-10x-x^2+11x^3+8x^4-10x^5+x^6+x^7)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224143

/-- `ogf((16-10x-x^2+11x^3+8x^4-10x^5+x^6+x^7)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P12095731830425158239.Spec : Prop :=
  ∀ n, P12095731830425158239.a n = A224143 (n + 1)

theorem P12095731830425158239.correct : P12095731830425158239.Spec := by
  intro n
  simp only [A224143, Nat.add_sub_cancel]

end A224143

/-! ## A224143.P5321407899975742139

`A224146(∑[n+5]+6)`
-/

namespace A224143.P5321407899975742139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A224143.P5321407899975742139

namespace A224143

/-- `A224146(∑[n+5]+6)` -/
def P5321407899975742139.Spec : Prop :=
  ∀ n, P5321407899975742139.a n = A224143 (n + 1)

end A224143

/-!
# A224144: Number of n X 6 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224144, the canonical program `A224144.P15390923211071681470` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224144 has offset 1).

The definition of A224144 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224144.P15390923211071681470

`ogf((22-6x-20x^2+33x^3+40x^4-53x^5+8x^6+11x^7-2x^8-x^9)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224144

/-- `ogf((22-6x-20x^2+33x^3+40x^4-53x^5+8x^6+11x^7-2x^8-x^9)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P15390923211071681470.Spec : Prop :=
  ∀ n, P15390923211071681470.a n = A224144 (n + 1)

theorem P15390923211071681470.correct : P15390923211071681470.Spec := by
  intro n
  simp only [A224144, Nat.add_sub_cancel]

end A224144

/-! ## A224144.P13958974991002989994

`A224146(∑[n+6]+10)`
-/

namespace A224144.P13958974991002989994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A224144.P13958974991002989994

namespace A224144

/-- `A224146(∑[n+6]+10)` -/
def P13958974991002989994.Spec : Prop :=
  ∀ n, P13958974991002989994.a n = A224144 (n + 1)

end A224144

/-!
# A224145: Number of n X 7 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224145, the canonical program `A224145.P14372003370461981410` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224145 has offset 1).

The definition of A224145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224145.P14372003370461981410

`ogf((29+7x-63x^2+68x^3+152x^4-199x^5+28x^6+71x^7-21x^8-12x^9+3x^10+x^11)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224145

/-- `ogf((29+7x-63x^2+68x^3+152x^4-199x^5+28x^6+71x^7-21x^8-12x^9+3x^10+x^11)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P14372003370461981410.Spec : Prop :=
  ∀ n, P14372003370461981410.a n = A224145 (n + 1)

theorem P14372003370461981410.correct : P14372003370461981410.Spec := by
  intro n
  simp only [A224145, Nat.add_sub_cancel]

end A224145

/-! ## A224145.P7309806833466327856

`A224146(C(n+7, 2)+n+1)`
-/

namespace A224145.P7309806833466327856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (Nat.choose (n + 7) 2 + (n + 1))

end

end A224145.P7309806833466327856

namespace A224145

/-- `A224146(C(n+7, 2)+n+1)` -/
def P7309806833466327856.Spec : Prop :=
  ∀ n, P7309806833466327856.a n = A224145 (n + 1)

end A224145

/-!
# A224146: T(n,k) = Number of n X k 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224146, there is no canonical definition to state claims against.
-/

/-! ## A224146.P11524599621564961581

`A225010(n+1)-A102683(C(n, 6))`
-/

namespace A224146.P11524599621564961581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225010 (n + 1) - A102683 (Nat.choose n 6)

end

end A224146.P11524599621564961581

/-! ## A224146.P3806521988057665710

`A223838(n+1)+A014707(A022171(n))`
-/

namespace A224146.P3806521988057665710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223838 (n + 1) + A014707 (A022171 n).toNat

end

end A224146.P3806521988057665710

/-! ## A224146.P10386793575705868650

`A223838(n+1)+A016346(A022166(n))`
-/

namespace A224146.P10386793575705868650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223838 (n + 1) + A016346 (A022166 n).toNat

end

end A224146.P10386793575705868650

/-! ## A224146.P2467125328161517056

`A225010(n+1)+A016389(A022166(n))`
-/

namespace A224146.P2467125328161517056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225010 (n + 1) + A016389 (A022166 n).toNat

end

end A224146.P2467125328161517056

/-! ## A224146.P17481920814106065941

`A223838(n+1)+A016346(A027336(n))`
-/

namespace A224146.P17481920814106065941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223838 (n + 1) + A016346 (A027336 n).toNat

end

end A224146.P17481920814106065941

/-!
# A224147: Number of 3 X n 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224147, the canonical program `A224147.P4198500791502906969` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224147 has offset 1).

The definition of A224147 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224147.P718108791927869442

`ogf((4-12x+21x^2-23x^3+16x^4-6x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A224147.P718108791927869442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -12, 21, -23, 16, -6, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A224147.P718108791927869442

namespace A224147

/-- `ogf((4-12x+21x^2-23x^3+16x^4-6x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P718108791927869442.Spec : Prop :=
  ∀ n, P718108791927869442.a n = A224147 (n + 1)

end A224147

/-! ## A224147.P4198500791502906969

`∑[∑[∑[∑[∑[n]+2]+n]+1]]+1`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224147

/-- `∑[∑[∑[∑[∑[n]+2]+n]+1]]+1` -/
def P4198500791502906969.Spec : Prop :=
  ∀ n, (P4198500791502906969.a n : ℤ) = A224147 (n + 1)

theorem P4198500791502906969.correct : P4198500791502906969.Spec := by
  intro n
  simp only [A224147, Nat.add_sub_cancel]

end A224147

/-! ## A224147.P14004756979675300270

`A224146(∑[n+2]+4)`
-/

namespace A224147.P14004756979675300270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224147.P14004756979675300270

namespace A224147

/-- `A224146(∑[n+2]+4)` -/
def P14004756979675300270.Spec : Prop :=
  ∀ n, P14004756979675300270.a n = A224147 (n + 1)

end A224147

/-!
# A224148: Number of 4 X n 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224148, the canonical program `A224148.P16128453217858180140` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224148 has offset 1).

The definition of A224148 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224148.P16128453217858180140

`ogf((5-20x+47x^2-76x^3+85x^4-62x^5+29x^6-8x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224148

/-- `ogf((5-20x+47x^2-76x^3+85x^4-62x^5+29x^6-8x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P16128453217858180140.Spec : Prop :=
  ∀ n, P16128453217858180140.a n = A224148 (n + 1)

theorem P16128453217858180140.correct : P16128453217858180140.Spec := by
  intro n
  simp only [A224148, Nat.add_sub_cancel]

end A224148

/-! ## A224148.P17876486797999918013

`A224146(∑[n+3]+7)`
-/

namespace A224148.P17876486797999918013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224148.P17876486797999918013

namespace A224148

/-- `A224146(∑[n+3]+7)` -/
def P17876486797999918013.Spec : Prop :=
  ∀ n, P17876486797999918013.a n = A224148 (n + 1)

end A224148

/-!
# A224149: Number of 5 X n 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224149, the canonical program `A224149.P5065101652544017350` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224149 has offset 1).

The definition of A224149 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224149.P5065101652544017350

`ogf((6-30x+89x^2-189x^3+288x^4-309x^5+236x^6-127x^7+46x^8-10x^9+x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224149

/-- `ogf((6-30x+89x^2-189x^3+288x^4-309x^5+236x^6-127x^7+46x^8-10x^9+x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))` -/
def P5065101652544017350.Spec : Prop :=
  ∀ n, P5065101652544017350.a n = A224149 (n + 1)

theorem P5065101652544017350.correct : P5065101652544017350.Spec := by
  intro n
  simp only [A224149, Nat.add_sub_cancel]

end A224149

/-! ## A224149.P1246437063495067679

`A224146(A167499(n+3))`
-/

namespace A224149.P1246437063495067679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (A167499 (n + 3)).toNat

end

end A224149.P1246437063495067679

namespace A224149

/-- `A224146(A167499(n+3))` -/
def P1246437063495067679.Spec : Prop :=
  ∀ n, P1246437063495067679.a n = A224149 (n + 1)

end A224149

/-!
# A224150: Number of 6 X n 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224150, there is no canonical definition to state claims against.
-/

/-! ## A224150.P5654674400766238064

`A224146(A166136(n+4))`
-/

namespace A224150.P5654674400766238064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (A166136 (n + 4)).toNat

end

end A224150.P5654674400766238064

/-!
# A224151: Number of 7Xn 0..1 arrays with rows and antidiagonals unimodal and columns nondecreasing.

The programs for A224151, there is no canonical definition to state claims against.
-/

/-! ## A224151.P14223481825364995214

`A224146(A056119(n)+28)`
-/

namespace A224151.P14223481825364995214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224146 (A056119 n + 28).toNat

end

end A224151.P14223481825364995214

/-!
# A224152: Number of n X n 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224152, there is no canonical definition to state claims against.
-/

/-! ## A224152.P13372481453644446826

`A224158((n+1)²+n²)`
-/

namespace A224152.P13372481453644446826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 ((n + 1) ^ 2 + n ^ 2)

end

end A224152.P13372481453644446826

/-! ## A224152.P16823578796217956993

`record[A224158(Δ[A235355(n)])]`
-/

namespace A224152.P16823578796217956993
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224152.P16823578796217956993

/-! ## A224152.P3895825398297854607

`record[A224158(A250028((n+2)²))]`
-/

namespace A224152.P3895825398297854607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (A250028 ((n + 2) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224152.P3895825398297854607

/-!
# A224153: Number of n X 3 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224153, the canonical program `A224153.P9010907585131372151` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224153 has offset 1).

The definition of A224153 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224153.P9010907585131372151

`ogf((7-9x^2-12x^3+10x^4-2x^8)/(1-4x+2x^2+x^3+4x^4-14x^5+2x^6+2x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224153

/-- `ogf((7-9x^2-12x^3+10x^4-2x^8)/(1-4x+2x^2+x^3+4x^4-14x^5+2x^6+2x^9))` -/
def P9010907585131372151.Spec : Prop :=
  ∀ n, P9010907585131372151.a n = A224153 (n + 1)

theorem P9010907585131372151.correct : P9010907585131372151.Spec := by
  intro n
  simp only [A224153, Nat.add_sub_cancel]

end A224153

/-! ## A224153.P13749247257081663288

`A224158(∑[3+n]+1)`
-/

namespace A224153.P13749247257081663288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224153.P13749247257081663288

namespace A224153

/-- `A224158(∑[3+n]+1)` -/
def P13749247257081663288.Spec : Prop :=
  ∀ n, P13749247257081663288.a n = A224153 (n + 1)

end A224153

/-!
# A224154: Number of nX4 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224154, there is no canonical definition to state claims against.
-/

/-! ## A224154.P16625962545350828434

`A224158(A027379(n+2))`
-/

namespace A224154.P16625962545350828434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (A027379 (n + 2)).toNat

end

end A224154.P16625962545350828434

/-!
# A224155: Number of nX5 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224155, there is no canonical definition to state claims against.
-/

/-! ## A224155.P16292856744438477507

`A224158(∑[n+5]+6)`
-/

namespace A224155.P16292856744438477507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A224155.P16292856744438477507

/-!
# A224156: Number of nX6 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224156, there is no canonical definition to state claims against.
-/

/-! ## A224156.P7605417384251154067

`A224158(∑[6+n]+10)`
-/

namespace A224156.P7605417384251154067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A224156.P7605417384251154067

/-!
# A224157: Number of nX7 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224157, there is no canonical definition to state claims against.
-/

/-! ## A224157.P14179524998667145775

`A224158(∑[n+7]+15)`
-/

namespace A224157.P14179524998667145775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (∑ j ∈ Finset.range (n + 1), f1 j + 15)

end

end A224157.P14179524998667145775

/-!
# A224158: T(n,k)=Number of nXk 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224158, there is no canonical definition to state claims against.
-/

/-! ## A224158.P8208068274869973511

`A224409(n+1)-A185245(A208914(n+1))`
-/

namespace A224158.P8208068274869973511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224409 (n + 1) - A185245 (A208914 (n + 1)).toNat

end

end A224158.P8208068274869973511

/-! ## A224158.P17337693790016567607

`A224409(n+1)-A185245(A046682(n))`
-/

namespace A224158.P17337693790016567607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224409 (n + 1) - A185245 (A046682 n).toNat

end

end A224158.P17337693790016567607

/-!
# A224159: Number of 3 X n 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224159, the canonical program `A224159.P2238269274714872330` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224159 has offset 1).

The definition of A224159 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224159.P2238269274714872330

`ogf((8-20x+5x^2+40x^3-47x^4-5x^5+41x^6-27x^7+6x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224159

/-- `ogf((8-20x+5x^2+40x^3-47x^4-5x^5+41x^6-27x^7+6x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P2238269274714872330.Spec : Prop :=
  ∀ n, P2238269274714872330.a n = A224159 (n + 1)

theorem P2238269274714872330.correct : P2238269274714872330.Spec := by
  intro n
  simp only [A224159, Nat.add_sub_cancel]

end A224159

/-! ## A224159.P15677057588870038051

`A224158(∑[n+2]+4)`
-/

namespace A224159.P15677057588870038051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224159.P15677057588870038051

namespace A224159

/-- `A224158(∑[n+2]+4)` -/
def P15677057588870038051.Spec : Prop :=
  ∀ n, P15677057588870038051.a n = A224159 (n + 1)

end A224159

/-! ## A224159.P7934869647233273345

`record[A224158(A167614(C(comp[∑[n]]-n, 2)-n))]`
-/

namespace A224159.P7934869647233273345
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (A167614 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224159.P7934869647233273345

namespace A224159

/-- `record[A224158(A167614(C(comp[∑[n]]-n, 2)-n))]` -/
def P7934869647233273345.Spec : Prop :=
  ∀ n, P7934869647233273345.a n = A224159 (n + 1)

end A224159

/-!
# A224160: Number of 4 X n 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224160, the canonical program `A224160.P9269535767039705042` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224160 has offset 1).

The definition of A224160 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224160.P9269535767039705042

`ogf((16-36x-115x^2+589x^3-950x^4+519x^5+442x^6-977x^7+817x^8-436x^9+178x^10-55x^11+9x^12)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224160

/-- `ogf((16-36x-115x^2+589x^3-950x^4+519x^5+442x^6-977x^7+817x^8-436x^9+178x^10-55x^11+9x^12)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P9269535767039705042.Spec : Prop :=
  ∀ n, P9269535767039705042.a n = A224160 (n + 1)

theorem P9269535767039705042.correct : P9269535767039705042.Spec := by
  intro n
  simp only [A224160, Nat.add_sub_cancel]

end A224160

/-! ## A224160.P13952828159030981130

`A224158(A055999(n)+10)`
-/

namespace A224160.P13952828159030981130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (A055999 n + 10).toNat

end

end A224160.P13952828159030981130

namespace A224160

/-- `A224158(A055999(n)+10)` -/
def P13952828159030981130.Spec : Prop :=
  ∀ n, P13952828159030981130.a n = A224160 (n + 1)

end A224160

/-!
# A224161: Number of 5Xn 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224161, there is no canonical definition to state claims against.
-/

/-! ## A224161.P1503035839798352875

`A224158(A167499(n+3))`
-/

namespace A224161.P1503035839798352875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (A167499 (n + 3)).toNat

end

end A224161.P1503035839798352875

/-!
# A224162: Number of 6Xn 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224162, there is no canonical definition to state claims against.
-/

/-! ## A224162.P4913835554393835725

`A224158(A000124(n+5)+5)`
-/

namespace A224162.P4913835554393835725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (A000124 (n + 5) + 5).toNat

end

end A224162.P4913835554393835725

/-!
# A224163: Number of 7Xn 0..1 arrays with diagonals and rows unimodal and antidiagonals nondecreasing.

The programs for A224163, there is no canonical definition to state claims against.
-/

/-! ## A224163.P6737695414937696890

`A224158(A167499(n+5)+2)`
-/

namespace A224163.P6737695414937696890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224158 (A167499 (n + 5) + 2).toNat

end

end A224163.P6737695414937696890

/-!
# A224164: Prime numbers with m^2 digits that, if arranged in an m X m matrix, form m-digit reversible primes in each row and column and along the main diagonal.

The programs for A224164, there is no canonical definition to state claims against.
-/

/-! ## A224164.P1483176895044639098

`A224398(n+1)%A224400(A046320(n+1))`
-/

namespace A224164.P1483176895044639098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A224398 (n + 1)) (A224400 (A046320 (n + 1)).toNat)

end

end A224164.P1483176895044639098

/-!
# A224165: Number of cycles the reduced complex Collatz function using 3 + (2n-1)i takes to hit 1 + i, or 0 if this never happens.

The programs for A224165, there is no canonical definition to state claims against.
-/

/-! ## A224165.P16849418770372127192

`A224067(2+4*n)`
-/

namespace A224165.P16849418770372127192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224067 (2 + 4 * n)

end

end A224165.P16849418770372127192

/-! ## A224165.P17613639126372319118

`A224067(n+1)+floor(acot(n)²)²`
-/

namespace A224165.P17613639126372319118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224067 (n + 1) + ⌊SequenceMachineLib.acot (n : ℝ) ^ 2⌋ ^ 2

end

end A224165.P17613639126372319118

/-! ## A224165.P10647350908956344867

`or(A020761(n), A224067(n+1))`
-/

namespace A224165.P10647350908956344867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A020761 n) (A224067 (n + 1))

end

end A224165.P10647350908956344867

/-! ## A224165.P5345209592243933745

`A224067(n+1)+A000038(n)²`
-/

namespace A224165.P5345209592243933745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224067 (n + 1) + A000038 n ^ 2

end

end A224165.P5345209592243933745

/-! ## A224165.P16883876254188146585

`or(A073423(n)², A224067(n+1))`
-/

namespace A224165.P16883876254188146585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A073423 n ^ 2) (A224067 (n + 1))

end

end A224165.P16883876254188146585

/-! ## A224165.P16271182774755177179

`lcm(dr(A040020(n)), A224067(n+1))`
-/

namespace A224165.P16271182774755177179
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.digitalRoot (A040020 n) : ℤ) (A224067 (n + 1))

end

end A224165.P16271182774755177179

/-! ## A224165.P1610661759982176053

`A224067(n+1)+A045991(C(2, n+1))`
-/

namespace A224165.P1610661759982176053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224067 (n + 1) + A045991 (Nat.choose 2 (n + 1))

end

end A224165.P1610661759982176053

/-! ## A224165.P2492698396428327573

`A224067(n+1)+A002278(A151878(n))`
-/

namespace A224165.P2492698396428327573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224067 (n + 1) + A002278 (A151878 n).toNat

end

end A224165.P2492698396428327573

/-!
# A224166: Number of halving and tripling steps to reach the last number of the cycle in the Collatz (3x+1) problem for the negative integers (the initial term is counted).

The programs for A224166, there is no canonical definition to state claims against.
-/

/-! ## A224166.P3793432472251958630

`A224183(n+1)+1`
-/

namespace A224166.P3793432472251958630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224183 (n + 1) + 1

end

end A224166.P3793432472251958630

/-! ## A224166.P1760255496083161840

`A020725(A224183(n+1))`
-/

namespace A224166.P1760255496083161840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A224183 (n + 1)).toNat

end

end A224166.P1760255496083161840

/-! ## A224166.P13902529386817151953

`A346369(n+1)+A224254(n+1)`
-/

namespace A224166.P13902529386817151953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346369 (n + 1) + A224254 (n + 1)

end

end A224166.P13902529386817151953

/-! ## A224166.P11089213421032976717

`A008611(3*A224183(-xor(n, -1)))`
-/

namespace A224166.P11089213421032976717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A224183 (-Int.xor (n : ℤ) (-1)).toNat).toNat

end

end A224166.P11089213421032976717

/-! ## A224166.P17620224800470749311

`A082354(A056957(n+1))+A346369(n+1)+1`
-/

namespace A224166.P17620224800470749311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082354 (A056957 (n + 1)).toNat + (A346369 (n + 1) + 1)

end

end A224166.P17620224800470749311

/-!
# A224167: Number of n X n 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224167, there is no canonical definition to state claims against.
-/

/-! ## A224167.P2335345262477697860

`A224173(∑[4*n]+1)`
-/

namespace A224167.P2335345262477697860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224167.P2335345262477697860

/-! ## A224167.P14568883655614200872

`∑{digits}[n, A224173(A001844(#))]`
-/

namespace A224167.P14568883655614200872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A224173 (A001844 x).toNat).sum

end

end A224167.P14568883655614200872

/-! ## A224167.P10624131936754689475

`record[A224173(Δ[A235355(n)])]`
-/

namespace A224167.P10624131936754689475
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224167.P10624131936754689475

/-! ## A224167.P3795736900462267899

`record[A224173(A330613(n+1))]`
-/

namespace A224167.P3795736900462267899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224167.P3795736900462267899

/-!
# A224168: Number of n X 3 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224168, the canonical program `A224168.P1359167854052877993` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224168 has offset 1).

The definition of A224168 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224168.P1359167854052877993

`ogf((50+184x+149x^2+378x^3-327x^4+412x^5-228x^6+107x^7-22x^8+3x^9)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224168

/-- `ogf((50+184x+149x^2+378x^3-327x^4+412x^5-228x^6+107x^7-22x^8+3x^9)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P1359167854052877993.Spec : Prop :=
  ∀ n, P1359167854052877993.a n = A224168 (n + 1)

theorem P1359167854052877993.correct : P1359167854052877993.Spec := by
  intro n
  simp only [A224168, Nat.add_sub_cancel]

end A224168

/-! ## A224168.P13873584465579533800

`A224173(∑[n+3]+1)`
-/

namespace A224168.P13873584465579533800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224168.P13873584465579533800

namespace A224168

/-- `A224173(∑[n+3]+1)` -/
def P13873584465579533800.Spec : Prop :=
  ∀ n, P13873584465579533800.a n = A224168 (n + 1)

end A224168

/-!
# A224169: Number of n X 4 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224169, there is no canonical definition to state claims against.
-/

/-! ## A224169.P10349870141938930721

`A224173(∑[n+4]+3)`
-/

namespace A224169.P10349870141938930721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A224169.P10349870141938930721

/-! ## A224169.P7778561259316394450

`record[A224173(A141214(abs(1-n)))]`
-/

namespace A224169.P7778561259316394450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (A141214 |1 - (n : ℤ)|.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224169.P7778561259316394450

/-!
# A224170: Number of n X 5 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224170, there is no canonical definition to state claims against.
-/

/-! ## A224170.P15372091003850495914

`A224173(Δ[A264443(n)])`
-/

namespace A224170.P15372091003850495914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (f1 (n + 1) - f1 n).toNat

end

end A224170.P15372091003850495914

/-!
# A224171: Number of n X 6 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224171, there is no canonical definition to state claims against.
-/

/-! ## A224171.P3704968241237436747

`A224173(∑[n+6]+10)`
-/

namespace A224171.P3704968241237436747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A224171.P3704968241237436747

/-!
# A224172: Number of n X 7 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224172, there is no canonical definition to state claims against.
-/

/-! ## A224172.P13702517975014451766

`A224173(∑[n+7]+15)`
-/

namespace A224172.P13702517975014451766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (∑ j ∈ Finset.range (n + 1), f1 j + 15)

end

end A224172.P13702517975014451766

/-!
# A224173: T(n,k) = number of n X k 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224173, there is no canonical definition to state claims against.
-/

/-! ## A224173.P2206054290230441200

`A004277(A223864(n+1))-A223987(n+1)`
-/

namespace A224173.P2206054290230441200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A223864 (n + 1)).toNat - A223987 (n + 1)

end

end A224173.P2206054290230441200

/-!
# A224174: Number of 3 X n 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224174, there is no canonical definition to state claims against.
-/

/-! ## A224174.P11533922142264425590

`A224173(∑[n+2]+4)`
-/

namespace A224174.P11533922142264425590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A224174.P11533922142264425590

/-!
# A224175: Number of 4 X n 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224175, there is no canonical definition to state claims against.
-/

/-! ## A224175.P12565164477517741092

`A224173(∑[n+3]+7)`
-/

namespace A224175.P12565164477517741092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A224175.P12565164477517741092

/-!
# A224176: Number of 5 X n 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224176, there is no canonical definition to state claims against.
-/

/-! ## A224176.P14135602820103979924

`A224173(C(n+6, 2)-n)`
-/

namespace A224176.P14135602820103979924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (Nat.choose (n + 6) 2 - n)

end

end A224176.P14135602820103979924

/-!
# A224177: Number of 6 X n 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224177, there is no canonical definition to state claims against.
-/

/-! ## A224177.P14699039977131322932

`A224173(A056115(n)+21)`
-/

namespace A224177.P14699039977131322932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (A056115 n + 21).toNat

end

end A224177.P14699039977131322932

/-!
# A224178: Number of 7 X n 0..3 arrays with rows, diagonals and antidiagonals unimodal and columns nondecreasing.

The programs for A224178, there is no canonical definition to state claims against.
-/

/-! ## A224178.P7551718001340884566

`A224173(A302537(n)+27)`
-/

namespace A224178.P7551718001340884566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224173 (A302537 n + 27).toNat

end

end A224178.P7551718001340884566

/-!
# A224179: Number of permutations of length n containing exactly 1 occurrence of 1243.

The programs for A224179, there is no canonical definition to state claims against.
-/

/-! ## A224179.P13502579781751560900

`A004868(n+1)!-A219230(n)`
-/

namespace A224179.P13502579781751560900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A004868 (n + 1)).toNat : ℤ) - A219230 n

end

end A224179.P13502579781751560900

/-! ## A224179.P14780239744307985316

`A057356(A000260(n)-A000245(n))`
-/

namespace A224179.P14780239744307985316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057356 (A000260 n - A000245 n).toNat

end

end A224179.P14780239744307985316

/-!
# A224180: Number of permutations of length n containing exactly 1 occurrence of 12354.

The programs for A224180, there is no canonical definition to state claims against.
-/

/-! ## A224180.P12161444132695763964

`A144461(A275679(n))`
-/

namespace A224180.P12161444132695763964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144461 (A275679 n).toNat

end

end A224180.P12161444132695763964

/-! ## A224180.P9341951310408640955

`A333601(A089407(n))`
-/

namespace A224180.P9341951310408640955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333601 (A089407 n).toNat

end

end A224180.P9341951310408640955

/-! ## A224180.P8343303400776351358

`A362609(A156909(n))`
-/

namespace A224180.P8343303400776351358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362609 (A156909 n).toNat

end

end A224180.P8343303400776351358

/-!
# A224181: Number of permutations of length n containing exactly 2 occurrences of 1243.

The programs for A224181, there is no canonical definition to state claims against.
-/

/-! ## A224181.P9084561655119407870

`A103840(A150188(n+1))`
-/

namespace A224181.P9084561655119407870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103840 (A150188 (n + 1)).toNat

end

end A224181.P9084561655119407870

/-! ## A224181.P11754432553503895062

`A002266(A355746(n²+1))`
-/

namespace A224181.P11754432553503895062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A355746 (n ^ 2 + 1)).toNat

end

end A224181.P11754432553503895062

/-! ## A224181.P12744595646918009842

`A057354(A092652(n+1)+A064989(n+1))`
-/

namespace A224181.P12744595646918009842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (A092652 (n + 1) + A064989 (n + 1)).toNat

end

end A224181.P12744595646918009842

/-!
# A224182: Number of permutations of length n containing exactly 1 occurrence of 2341.

The programs for A224182, there is no canonical definition to state claims against.
-/

/-! ## A224182.P8282429737937462247

`∑[∑[A059995(A193037(n))]]`
-/

namespace A224182.P8282429737937462247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A193037 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224182.P8282429737937462247

/-! ## A224182.P10680232942733640658

`∑[A151733(∑[A191522(n)])]`
-/

namespace A224182.P10680232942733640658
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191522 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151733 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224182.P10680232942733640658

/-! ## A224182.P12431819296141749686

`n!-A003056(∑[A000262(n)])`
-/

namespace A224182.P12431819296141749686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A224182.P12431819296141749686

/-!
# A224183: Number of halving and tripling steps to reach the last number of the cycle in the Collatz (3x+1) problem for the negative integers (the initial term is not counted).

The programs for A224183, there is no canonical definition to state claims against.
-/

/-! ## A224183.P12667003848200568996

`A224254(n+1)+A346369(n+1)-1`
-/

namespace A224183.P12667003848200568996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224254 (n + 1) + (A346369 (n + 1) - 1)

end

end A224183.P12667003848200568996

/-! ## A224183.P2756708751094475200

`A346369(n+1)+A082354(A056957(n+1))`
-/

namespace A224183.P2756708751094475200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346369 (n + 1) + A082354 (A056957 (n + 1)).toNat

end

end A224183.P2756708751094475200

/-! ## A224183.P17969018316564081113

`A002837(A346369(n+1)+A224254(n+1))`
-/

namespace A224183.P17969018316564081113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (A346369 (n + 1) + A224254 (n + 1)).toNat

end

end A224183.P17969018316564081113

/-! ## A224183.P17473531091000633339

`A023443(A346369(n+1)+A224254(n+1))`
-/

namespace A224183.P17473531091000633339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A346369 (n + 1) + A224254 (n + 1)).toNat

end

end A224183.P17473531091000633339

/-! ## A224183.P13706614854242128226

`A033619(A346369(n+1)+A224254(n+1))`
-/

namespace A224183.P13706614854242128226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033619 (A346369 (n + 1) + A224254 (n + 1)).toNat

end

end A224183.P13706614854242128226

/-! ## A224183.P3998908048013816249

`A136602(A346369(n+1)+A224254(n+1))`
-/

namespace A224183.P3998908048013816249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136602 (A346369 (n + 1) + A224254 (n + 1)).toNat

end

end A224183.P3998908048013816249

/-! ## A224183.P11618702724186201735

`A224166(n+1)-1`
-/

namespace A224183.P11618702724186201735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224166 (n + 1) - 1

end

end A224183.P11618702724186201735

/-! ## A224183.P10964625086432913563

`A002837(A224166(n+1))`
-/

namespace A224183.P10964625086432913563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (A224166 (n + 1)).toNat

end

end A224183.P10964625086432913563

/-!
# A224184: Number of n X n 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224184, there is no canonical definition to state claims against.
-/

/-! ## A224184.P10604282563036796814

`A224190(∑[4*n]+1)`
-/

namespace A224184.P10604282563036796814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224184.P10604282563036796814

/-! ## A224184.P9556090670449457892

`record[root(A224190(n+1), A331886(n))]`
-/

namespace A224184.P9556090670449457892
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A224190 (n + 1) : ℝ) ^ (1 / (A331886 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224184.P9556090670449457892

/-!
# A224185: Number of n X 3 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224185, the canonical program `A224185.P17634528580357165317` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224185 has offset 1).

The definition of A224185 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224185.P17634528580357165317

`ogf((22+4x+40x^2-35x^3+21x^4-7x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224185

/-- `ogf((22+4x+40x^2-35x^3+21x^4-7x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P17634528580357165317.Spec : Prop :=
  ∀ n, P17634528580357165317.a n = A224185 (n + 1)

theorem P17634528580357165317.correct : P17634528580357165317.Spec := by
  intro n
  simp only [A224185, Nat.add_sub_cancel]

end A224185

/-! ## A224185.P8076683433003668844

`A224190(∑[n+3]+1)`
-/

namespace A224185.P8076683433003668844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224185.P8076683433003668844

namespace A224185

/-- `A224190(∑[n+3]+1)` -/
def P8076683433003668844.Spec : Prop :=
  ∀ n, P8076683433003668844.a n = A224185 (n + 1)

end A224185

/-!
# A224186: Number of n X 4 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224186, the canonical program `A224186.P12779669303082656865` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224186 has offset 1).

The definition of A224186 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A224186.P12779669303082656865

`ogf((46+134x+250x^2-91x^3+127x^4-84x^5+36x^6-9x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A224186

/-- `ogf((46+134x+250x^2-91x^3+127x^4-84x^5+36x^6-9x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P12779669303082656865.Spec : Prop :=
  ∀ n, P12779669303082656865.a n = A224186 (n + 1)

theorem P12779669303082656865.correct : P12779669303082656865.Spec := by
  intro n
  simp only [A224186, Nat.add_sub_cancel]

end A224186

/-! ## A224186.P165056421026082964

`A224190(A027379(n+2))`
-/

namespace A224186.P165056421026082964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (A027379 (n + 2)).toNat

end

end A224186.P165056421026082964

namespace A224186

/-- `A224190(A027379(n+2))` -/
def P165056421026082964.Spec : Prop :=
  ∀ n, P165056421026082964.a n = A224186 (n + 1)

end A224186

/-!
# A224187: Number of nX5 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224187, there is no canonical definition to state claims against.
-/

/-! ## A224187.P15309148628159995520

`A224190(A046691(n+3))`
-/

namespace A224187.P15309148628159995520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (A046691 (n + 3)).toNat

end

end A224187.P15309148628159995520

/-!
# A224188: Number of n X 6 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224188, there is no canonical definition to state claims against.
-/

/-! ## A224188.P14323572994535316038

`A224190(A052905(n+3))`
-/

namespace A224188.P14323572994535316038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (A052905 (n + 3)).toNat

end

end A224188.P14323572994535316038

/-!
# A224189: Number of nX7 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224189, there is no canonical definition to state claims against.
-/

/-! ## A224189.P16308616518063070926

`A224190(Δ[A026054(n+4)])`
-/

namespace A224189.P16308616518063070926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026054 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (f1 (n + 1) - f1 n).toNat

end

end A224189.P16308616518063070926

/-!
# A224190: T(n,k) = Number of n X k 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224190, there is no canonical definition to state claims against.
-/

/-! ## A224190.P4657827281538034350

`A004277(A223918(n+1))-A224262(n+1)`
-/

namespace A224190.P4657827281538034350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A223918 (n + 1)).toNat - A224262 (n + 1)

end

end A224190.P4657827281538034350

/-! ## A224190.P6267752349236333902

`A224262(n+1)+A160086(A152654(n)²)`
-/

namespace A224190.P6267752349236333902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224262 (n + 1) + A160086 (A152654 n ^ 2).toNat

end

end A224190.P6267752349236333902

/-! ## A224190.P1987787398114843977

`A326814(A234921(n+1))+A223918(n+1)`
-/

namespace A224190.P1987787398114843977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326814 (A234921 (n + 1)).toNat + A223918 (n + 1)

end

end A224190.P1987787398114843977

/-! ## A224190.P9195483050455821671

`A224262(A187829(n+1))+A160086(A160086(3*n))`
-/

namespace A224190.P9195483050455821671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224262 (A187829 (n + 1)).toNat + A160086 (A160086 (3 * n)).toNat

end

end A224190.P9195483050455821671

/-!
# A224191: Number of 4Xn 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224191, there is no canonical definition to state claims against.
-/

/-! ## A224191.P5251759611672938372

`A224190(A052905(n)+9)`
-/

namespace A224191.P5251759611672938372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (A052905 n + 9).toNat

end

end A224191.P5251759611672938372

/-!
# A224192: Number of 5Xn 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224192, there is no canonical definition to state claims against.
-/

/-! ## A224192.P5732112294232390567

`A224190(A167499(n+3))`
-/

namespace A224192.P5732112294232390567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (A167499 (n + 3)).toNat

end

end A224192.P5732112294232390567

/-!
# A224193: Number of 6Xn 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224193, there is no canonical definition to state claims against.
-/

/-! ## A224193.P18038146040901978270

`A224190(A167499(n+4)+1)`
-/

namespace A224193.P18038146040901978270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (A167499 (n + 4) + 1).toNat

end

end A224193.P18038146040901978270

/-!
# A224194: Number of 7Xn 0..2 arrays with rows unimodal and columns nondecreasing.

The programs for A224194, there is no canonical definition to state claims against.
-/

/-! ## A224194.P15032483779224220182

`A224190(A167499(n+5)+2)`
-/

namespace A224194.P15032483779224220182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224190 (A167499 (n + 5) + 2).toNat

end

end A224194.P15032483779224220182

/-!
# A224195: Ordered sequence of numbers of form (2^n - 1)*2^m + 1 where n >= 1, m >= 1.

The programs for A224195, the canonical program `A224195.P2968674169476824705` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A224195 has offset 1).

The definition of A224195 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A224195.P2968674169476824705

`A081118(n+1)+2`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A224195

/-- `A081118(n+1)+2` -/
def P2968674169476824705.Spec : Prop :=
  ∀ n, P2968674169476824705.a n = A224195 (n + 1)

theorem P2968674169476824705.correct : P2968674169476824705.Spec := by
  intro n
  simp only [A224195, Nat.add_sub_cancel]

end A224195

/-! ## A224195.P2101870406678702723

`(2^A057555(2*(n+1)-1)-1)*2^A057555(2*(n+1))+1`
-/

namespace A224195.P2101870406678702723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 : ℚ) ^ (A057555 (2 * (n + 1) - 1) : ℤ) - 1) * (2 : ℚ) ^ (A057555 (2 * (n + 1)) : ℤ) + 1

end

end A224195.P2101870406678702723

namespace A224195

/-- `(2^A057555(2*(n+1)-1)-1)*2^A057555(2*(n+1))+1` -/
def P2101870406678702723.Spec : Prop :=
  ∀ n, P2101870406678702723.a n = (A224195 (n + 1) : ℚ)

end A224195

/-! ## A224195.P2910225348074887503

`∑[Δ[abs(T(n-1,k))]+2*T(n-1,k)]` with `a(0)=3, a(1)=2`
-/

namespace A224195.P2910225348074887503
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 2] fun n f2 =>
  SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n f1 =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A224195.P2910225348074887503

namespace A224195

/-- `∑[Δ[abs(T(n-1,k))]+2*T(n-1,k)]` -/
def P2910225348074887503.Spec : Prop :=
  ∀ n, P2910225348074887503.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P3314353764438295250

`or(1, T(n-1,k-1)+2^(row(n)+1))` with `a(0)=3`
-/

namespace A224195.P3314353764438295250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lor 1 (SequenceMachineLib.triUpLeft a n + 2 ^ (SequenceMachineLib.triRow n + 1))

end

end A224195.P3314353764438295250

namespace A224195

/-- `or(1, T(n-1,k-1)+2^(row(n)+1))` -/
def P3314353764438295250.Spec : Prop :=
  ∀ n, (P3314353764438295250.a n : ℤ) = A224195 (n + 1)

end A224195

/-! ## A224195.P13454901691130220358

`xor(2^(row(n)-col(n)+1)-1, ∑[2*T(n-1,k)])` with `a(0)=2`
-/

namespace A224195.P13454901691130220358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℤ) - 1)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A224195.P13454901691130220358

namespace A224195

/-- `xor(2^(row(n)-col(n)+1)-1, ∑[2*T(n-1,k)])` -/
def P13454901691130220358.Spec : Prop :=
  ∀ n, P13454901691130220358.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P8512403542619421389

`2^(row(n)+2)-2^(row(n)+1-col(n))+1`
-/

namespace A224195.P8512403542619421389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.triRow n + 2) : ℚ) - (2 : ℚ) ^ ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) + 1

end

end A224195.P8512403542619421389

namespace A224195

/-- `2^(row(n)+2)-2^(row(n)+1-col(n))+1` -/
def P8512403542619421389.Spec : Prop :=
  ∀ n, P8512403542619421389.a n = (A224195 (n + 1) : ℚ)

end A224195

/-! ## A224195.P13546607493801632171

`A043569(1+n)+1`
-/

namespace A224195.P13546607493801632171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043569 (1 + n) + 1

end

end A224195.P13546607493801632171

namespace A224195

/-- `A043569(1+n)+1` -/
def P13546607493801632171.Spec : Prop :=
  ∀ n, P13546607493801632171.a n = A224195 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13546607493801632171.correct : P13546607493801632171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224195] [A224195.P13546607493801632171.a, A224195.P2968674169476824705.a] [A043569, A043569.P15388862397033280106.a, A081118, A081118.P6487108056144640916.a, A002260, A002260.P9170571874073898642.a, A004736, A004736.P10337537277358081527.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a]

end A224195

/-! ## A224195.P6445287520294258121

`2*A089633(n)+3`
-/

namespace A224195.P6445287520294258121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089633 n + 3

end

end A224195.P6445287520294258121

namespace A224195

/-- `2*A089633(n)+3` -/
def P6445287520294258121.Spec : Prop :=
  ∀ n, P6445287520294258121.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P342028584529774711

`ceil(A224380(n+1)/4)`
-/

namespace A224195.P342028584529774711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A224380 (n + 1) : ℚ) / 4⌉

end

end A224195.P342028584529774711

namespace A224195

/-- `ceil(A224380(n+1)/4)` -/
def P342028584529774711.Spec : Prop :=
  ∀ n, P342028584529774711.a n = A224195 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P342028584529774711.correct : P342028584529774711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A224195] [A224195.P342028584529774711.a, A224195.P2968674169476824705.a] [A081118, A081118.P6487108056144640916.a, A224380, A224380.P2678322717849813530.a, A002260, A002260.P9170571874073898642.a, A004736, A004736.P10337537277358081527.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a]

end A224195

/-! ## A224195.P16035654578594229775

`or(1, A030130(n+1)+2)`
-/

namespace A224195.P16035654578594229775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A030130 (n + 1) + 2)

end

end A224195.P16035654578594229775

namespace A224195

/-- `or(1, A030130(n+1)+2)` -/
def P16035654578594229775.Spec : Prop :=
  ∀ n, P16035654578594229775.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P455928506898282622

`or(1, A207063(n+1)+2)`
-/

namespace A224195.P455928506898282622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A207063 (n + 1) + 2)

end

end A224195.P455928506898282622

namespace A224195

/-- `or(1, A207063(n+1)+2)` -/
def P455928506898282622.Spec : Prop :=
  ∀ n, P455928506898282622.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P6747872181522776757

`∑[2*A057728(n+1)]+1`
-/

namespace A224195.P6747872181522776757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A057728 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A224195.P6747872181522776757

namespace A224195

/-- `∑[2*A057728(n+1)]+1` -/
def P6747872181522776757.Spec : Prop :=
  ∀ n, P6747872181522776757.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P5147941644648844187

`A098354(n+1)-A130330(n)`
-/

namespace A224195.P5147941644648844187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098354 (n + 1) - A130330 n

end

end A224195.P5147941644648844187

namespace A224195

/-- `A098354(n+1)-A130330(n)` -/
def P5147941644648844187.Spec : Prop :=
  ∀ n, P5147941644648844187.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P7973879425016535682

`2*A140513(n)-A130330(n)`
-/

namespace A224195.P7973879425016535682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A140513 n - A130330 n

end

end A224195.P7973879425016535682

namespace A224195

/-- `2*A140513(n)-A130330(n)` -/
def P7973879425016535682.Spec : Prop :=
  ∀ n, P7973879425016535682.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P15660061367948345338

`A030130(n+1)+A035214(n)+1`
-/

namespace A224195.P15660061367948345338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030130 (n + 1) + (A035214 n + 1)

end

end A224195.P15660061367948345338

namespace A224195

/-- `A030130(n+1)+A035214(n)+1` -/
def P15660061367948345338.Spec : Prop :=
  ∀ n, P15660061367948345338.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P2873660052747902830

`A030130(n+1)+A010054(n)+2`
-/

namespace A224195.P2873660052747902830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030130 (n + 1) + (A010054 n + 2)

end

end A224195.P2873660052747902830

namespace A224195

/-- `A030130(n+1)+A010054(n)+2` -/
def P2873660052747902830.Spec : Prop :=
  ∀ n, P2873660052747902830.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P1076318322073916725

`A175332(n+1)+1-A130321(n)`
-/

namespace A224195.P1076318322073916725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175332 (n + 1) + (1 - A130321 n)

end

end A224195.P1076318322073916725

namespace A224195

/-- `A175332(n+1)+1-A130321(n)` -/
def P1076318322073916725.Spec : Prop :=
  ∀ n, P1076318322073916725.a n = A224195 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1076318322073916725.correct : P1076318322073916725.Spec := by
  intro n
  simp only [A224195, Nat.add_sub_cancel, A224195.P1076318322073916725.a, A224195.P2968674169476824705.a, A081118, A081118.P6487108056144640916.a, A130321, A130321.P54397649261359622.a, A175332, A175332.P10633603557300615745.a, A002260, A002260.P9170571874073898642.a, A004736, A004736.P10337537277358081527.a, A043569, A043569.P15388862397033280106.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A224195

/-! ## A224195.P17810572692246100413

`2*A023758(n+2)+1`
-/

namespace A224195.P17810572692246100413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023758 (n + 2) + 1

end

end A224195.P17810572692246100413

namespace A224195

/-- `2*A023758(n+2)+1` -/
def P17810572692246100413.Spec : Prop :=
  ∀ n, P17810572692246100413.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P11113016136454612215

`A089633(A007401(n+1))+2`
-/

namespace A224195.P11113016136454612215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 (A007401 (n + 1)).toNat + 2

end

end A224195.P11113016136454612215

namespace A224195

/-- `A089633(A007401(n+1))+2` -/
def P11113016136454612215.Spec : Prop :=
  ∀ n, P11113016136454612215.a n = A224195 (n + 1)

end A224195

/-! ## A224195.P1744826596701161647

`A089633(A014132(n+1)-1)+2`
-/

namespace A224195.P1744826596701161647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 (A014132 (n + 1) - 1).toNat + 2

end

end A224195.P1744826596701161647

namespace A224195

/-- `A089633(A014132(n+1)-1)+2` -/
def P1744826596701161647.Spec : Prop :=
  ∀ n, P1744826596701161647.a n = A224195 (n + 1)

end A224195

/-!
# A224197: Least b > p_n^2 such that [p_1^2,p_2^2,...,p_n^2] in base b is prime, where p_j denotes the j-th prime.

The programs for A224197, there is no canonical definition to state claims against.
-/

/-! ## A224197.P13454364948238992030

`A174203(A000578(n))+A001248(n+2)`
-/

namespace A224197.P13454364948238992030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174203 (A000578 n).toNat + A001248 (n + 2)

end

end A224197.P13454364948238992030

/-!
# A224198: Number of n X n 0..3 arrays with rows unimodal and antidiagonals nondecreasing.

The programs for A224198, there is no canonical definition to state claims against.
-/

/-! ## A224198.P6917975686323898030

`A224204(∑[4*n]+1)`
-/

namespace A224198.P6917975686323898030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224204 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224198.P6917975686323898030

/-! ## A224198.P15251002217371304798

`record[gcd(A003987(n), A224204(n+1))]`
-/

namespace A224198.P15251002217371304798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A224204 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A224198.P15251002217371304798

/-!
# A224199: Number of nX3 0..3 arrays with rows unimodal and antidiagonals nondecreasing.

The programs for A224199, there is no canonical definition to state claims against.
-/

/-! ## A224199.P3050383427317017539

`A224204(∑[n+3]+1)`
-/

namespace A224199.P3050383427317017539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224204 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A224199.P3050383427317017539

