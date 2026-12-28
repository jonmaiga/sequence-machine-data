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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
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
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B008.C001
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A325200: Regular triangle read by rows where T(n,k) is the number of integer partitions of n such that the difference between the length of the minimal triangular partition containing and the maximal triangular partition contained in the Young diagram is k.

The programs for A325200, there is no canonical definition to state claims against.
-/

/-! ## A325200.P6850946607263055163

`A352523(n)-A001222(A347811(n))`
-/

namespace A325200.P6850946607263055163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352523 n - A001222 (A347811 n).toNat

end

end A325200.P6850946607263055163

/-! ## A325200.P11979918119777831175

`A333755(A275037(n+1)-A000177(n))`
-/

namespace A325200.P11979918119777831175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333755 (A275037 (n + 1) - A000177 n).toNat

end

end A325200.P11979918119777831175

/-! ## A325200.P9531567922746104818

`and(A059029(A102320(n)), A214269(n+1))`
-/

namespace A325200.P9531567922746104818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A059029 (A102320 n).toNat) (A214269 (n + 1))

end

end A325200.P9531567922746104818

/-! ## A325200.P5444337953500603085

`A334566(A350741(n+2))`
-/

namespace A325200.P5444337953500603085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334566 (A350741 (n + 2)).toNat

end

end A325200.P5444337953500603085

/-!
# A325201: Square array whose entry A(n,k) is the number of labeled rooted trees on a set of size n where each node has at most k neighbors that are further away from the root than the node itself, for n >= 0, k >= 0, read by descending antidiagonals.

The programs for A325201, there is no canonical definition to state claims against.
-/

/-! ## A325201.P5826680377566783227

`A186233(A128227(n)*A293669(n))`
-/

namespace A325201.P5826680377566783227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186233 (A128227 n * A293669 n).toNat

end

end A325201.P5826680377566783227

/-! ## A325201.P1570240537402851551

`A117707(A156540(n))%A108625(n)`
-/

namespace A325201.P1570240537402851551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117707 (A156540 n).toNat) (A108625 n)

end

end A325201.P1570240537402851551

/-! ## A325201.P17783639001171426344

`A117707(A156540(n)%A219206(n))`
-/

namespace A325201.P17783639001171426344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (Int.tmod (A156540 n) (A219206 n)).toNat

end

end A325201.P17783639001171426344

/-! ## A325201.P15110759942085461171

`A327698(A143632(n))%A108625(n)`
-/

namespace A325201.P15110759942085461171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327698 (A143632 n).toNat) (A108625 n)

end

end A325201.P15110759942085461171

/-! ## A325201.P3544906045244874398

`A193676(A247306(n+1))`
-/

namespace A325201.P3544906045244874398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193676 (A247306 (n + 1)).toNat

end

end A325201.P3544906045244874398

/-!
# A325202: Number of times that A325177(n) occurs in the sum of proper unitary divisors function (A034460).

The programs for A325202, there is no canonical definition to state claims against.
-/

/-! ## A325202.P3331060868277956756

`A324938(A325177(n+1))`
-/

namespace A325202.P3331060868277956756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324938 (A325177 (n + 1)).toNat

end

end A325202.P3331060868277956756

/-! ## A325202.P14309858553093817764

`record[A324938(n+2)]`
-/

namespace A325202.P14309858553093817764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324938 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325202.P14309858553093817764

/-! ## A325202.P7469191780907273096

`lt[A165012(A241168(n+1)), A241168(n+1)]`
-/

namespace A325202.P7469191780907273096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165012 (A241168 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241168 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A325202.P7469191780907273096

/-! ## A325202.P13120746229546024535

`lt[A318921(A391628(n+2)), A000010(n+1)]`
-/

namespace A325202.P13120746229546024535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318921 (A391628 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A325202.P13120746229546024535

/-! ## A325202.P15337006162483981074

`lt[A294099(A178878(n+2)), A091204(n+3)]`
-/

namespace A325202.P15337006162483981074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294099 (A178878 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091204 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A325202.P15337006162483981074

/-!
# A325204: Numbers k such that k*(k+1)*(k+2) has exactly 4 distinct prime factors.

The programs for A325204, there is no canonical definition to state claims against.
-/

/-! ## A325204.P17887901240530842235

`eq[4, A001221(n+1)+A001221(A082562(n+1))]`
-/

namespace A325204.P17887901240530842235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + A001221 (A082562 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325204.P17887901240530842235

/-! ## A325204.P2160995066247262454

`eq[4, A059957((n+1)*(n+3))]+1`
-/

namespace A325204.P2160995066247262454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059957 ((n + 1) * (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325204.P2160995066247262454

/-! ## A325204.P14014715242126083054

`eq[4, A001222(A078637(n+1))]+1`
-/

namespace A325204.P14014715242126083054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A078637 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325204.P14014715242126083054

/-! ## A325204.P13103047577983668725

`eq[6, ∑{p}[A083374(n+1), gcd(3, #)]]`
-/

namespace A325204.P13103047577983668725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083374 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.gcd 3 p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A325204.P13103047577983668725

/-! ## A325204.P16098493032640666239

`eq[4, A001222(∏{p}[C((n+1)², 2), #])]`
-/

namespace A325204.P16098493032640666239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 1) ^ 2) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f3 n), p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325204.P16098493032640666239

/-!
# A325205: a(n) is the number of labeled rooted trees on a set of size n where each node has at most 6 neighbors that are further away from the root than the node itself.

The programs for A325205, there is no canonical definition to state claims against.
-/

/-! ## A325205.P15511495741069174327

`A325206(n)-A101638(A287258(n))`
-/

namespace A325205.P15511495741069174327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325206 n - A101638 (A287258 n).toNat

end

end A325205.P15511495741069174327

/-!
# A325206: a(n) is the number of labeled rooted trees on a set of size n where each node has at most 7 neighbors that are further away from the root than the node itself.

The programs for A325206, there is no canonical definition to state claims against.
-/

/-! ## A325206.P17353084262973020237

`n*(n^(n-ceil(atan(n)))-A014289(A072863(n)))`
-/

namespace A325206.P17353084262973020237
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((n : ℚ) ^ ((n : ℤ) - ⌈Real.arctan (n : ℝ)⌉ : ℤ) - (A014289 (A072863 n).toNat : ℚ))

end

end A325206.P17353084262973020237

/-!
# A325207: a(n) is the number of labeled rooted trees on a set of size n where each node has at most 8 neighbors that are further away from the root than the node itself.

The programs for A325207, there is no canonical definition to state claims against.
-/

/-! ## A325207.P4799280935475599716

`A152917(n)-A185255(3*n)`
-/

namespace A325207.P4799280935475599716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152917 n - A185255 (3 * n)

end

end A325207.P4799280935475599716

/-! ## A325207.P10082569650932411438

`(A000272(n)-A336121(A006252(n)+1))*n`
-/

namespace A325207.P10082569650932411438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000272 n - A336121 (A006252 n + 1).toNat) * (n : ℤ)

end

end A325207.P10082569650932411438

/-!
# A325209: Numbers k such that Gamma(k - 1/2) has fractional part < 1/2.

The programs for A325209, there is no canonical definition to state claims against.
-/

/-! ## A325209.P9822583003823979023

`comp[A325210(1+n)-1]+1`
-/

namespace A325209.P9822583003823979023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325210 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A325209.P9822583003823979023

/-! ## A325209.P5583952114863684637

`comp[∪[A325210(1+n), A000543(n)]]`
-/

namespace A325209.P5583952114863684637
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325210 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000543 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A325209.P5583952114863684637

/-! ## A325209.P15551028577755787121

`comp[∪[A325210(n+1), A001015(n)]]`
-/

namespace A325209.P15551028577755787121
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325210 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001015 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A325209.P15551028577755787121

/-! ## A325209.P4285682230493183896

`eq[char[A325210(n+1)], A151933(n)]`
-/

namespace A325209.P4285682230493183896
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325210 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A325209.P4285682230493183896

/-! ## A325209.P9119131229989956923

`eq[A014510(n), A014521(n)]+1`
-/

namespace A325209.P9119131229989956923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014510 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014521 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325209.P9119131229989956923

/-!
# A325210: Numbers k such that Gamma(k - 1/2) has fractional part > 1/2.

The programs for A325210, there is no canonical definition to state claims against.
-/

/-! ## A325210.P8762456884312875944

`comp[A325209(n+1)-1]+1`
-/

namespace A325210.P8762456884312875944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325209 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A325210.P8762456884312875944

/-! ## A325210.P1566071992268400156

`eq[char[A325209(n+1)], A151933(n)]`
-/

namespace A325210.P1566071992268400156
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325209 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A325210.P1566071992268400156

/-!
# A325213: G.f.: A(x) = exp( Sum_{n>=1} (x^n/n) * (1 + x^n*A(x)^n) / (1 - x^n*A(x)^n)).

The programs for A325213, there is no canonical definition to state claims against.
-/

/-! ## A325213.P14797473605412149072

`A214701(or(A032741(n), A279557(n)))`
-/

namespace A325213.P14797473605412149072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214701 (Int.lor (A032741 n) (A279557 n)).toNat

end

end A325213.P14797473605412149072

/-! ## A325213.P14096325832751453744

`(or(1, ∑[3^n])+3)/4-A010461(floor((2^n+10)/6))`
-/

namespace A325213.P14096325832751453744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + 3 : ℚ) / 4 - (A010461 ⌊(2 ^ n + 10 : ℚ) / 6⌋.toNat : ℚ)

end

end A325213.P14096325832751453744

/-! ## A325213.P12864163643612331536

`A084469(A148641(n))`
-/

namespace A325213.P12864163643612331536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084469 (A148641 n).toNat

end

end A325213.P12864163643612331536

/-!
# A325219: G.f. A(x) satisfies: Sum_{n>=0} x^n*A(x)^(n^2) = Sum_{n>=0} x^n/(1-n*x)^n.

The programs for A325219, there is no canonical definition to state claims against.
-/

/-! ## A325219.P2815431407864728028

`∑[A002264(A056543(n+1))]+1`
-/

namespace A325219.P2815431407864728028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A056543 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A325219.P2815431407864728028

/-! ## A325219.P14796691570747640560

`floor(Δ[A216723(n+3)/A141214(n)])+1`
-/

namespace A325219.P14796691570747640560
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216723 (n + 3) : ℚ) / (A141214 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋ + 1

end

end A325219.P14796691570747640560

/-! ## A325219.P1370002388689314164

`A088004(A120956(n)+A000041(n))`
-/

namespace A325219.P1370002388689314164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088004 (A120956 n + A000041 n).toNat

end

end A325219.P1370002388689314164

/-!
# A325220: E.g.f.: S(x,k) = -i * sn( i * Integral C(x,k) dx, k) such that C(x,k) = cn( i * Integral C(x,k) dx, k), where S(x,k) = Sum_{n>=0} Sum_{j=0..n} T(n,j) * x^(2*n+1)*k^(2*j)/(2*n+1)!, as a triangle of coefficients T(n,j) read by rows.

The programs for A325220, there is no canonical definition to state claims against.
-/

/-! ## A325220.P6701161509077523416

`A322230(∑[2*n]%comp[∑[n]])`
-/

namespace A325220.P6701161509077523416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322230 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A325220.P6701161509077523416

/-!
# A325221: E.g.f.: C(x,k) = cn( i * Integral C(x,k) dx, k), where C(x,k) = Sum_{n>=0} Sum_{j=0..n} T(n,j) * x^(2*n)*k^(2*j)/(2*n)!, as a triangle of coefficients T(n,j) read by rows.

The programs for A325221, there is no canonical definition to state claims against.
-/

/-! ## A325221.P6120301020703097239

`A322232(∑[2*n]%comp[∑[n]])`
-/

namespace A325221.P6120301020703097239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322232 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A325221.P6120301020703097239

/-!
# A325222: E.g.f.: D(x,k) = dn( i * Integral C(x,k) dx, k) such that C(x,k) = cn( i * Integral C(x,k) dx, k), where D(x,k) = Sum_{n>=0} Sum_{j=0..n} T(n,j) * x^(2*n)*k^(2*j)/(2*n)!, as a triangle of coefficients T(n,j) read by rows.

The programs for A325222, there is no canonical definition to state claims against.
-/

/-! ## A325222.P1380643800386081468

`A322231(∑[2*n]%comp[∑[n]])`
-/

namespace A325222.P1380643800386081468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322231 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A325222.P1380643800386081468

/-!
# A325223: Sum of the prime indices of n minus the greater of the number of prime factors of n counted with multiplicity and the largest prime index of n.

The programs for A325223, the canonical program `A325223.P14926081058052058470` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325223 has offset 1).

The definition of A325223 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A325223.P14926081058052058470

`A056239(n+1)-A263297(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A325223

/-- `A056239(n+1)-A263297(n+1)` -/
def P14926081058052058470.Spec : Prop :=
  ∀ n, P14926081058052058470.a n = A325223 (n + 1)

theorem P14926081058052058470.correct : P14926081058052058470.Spec := by
  intro n
  simp only [A325223, Nat.add_sub_cancel]

end A325223

/-! ## A325223.P14215387565230553313

`A056239(n+1)-max(A001222(n+1), A061395(n+1))`
-/

namespace A325223.P14215387565230553313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - max (A001222 (n + 1)) (A061395 (n + 1))

end

end A325223.P14215387565230553313

namespace A325223

/-- `A056239(n+1)-max(A001222(n+1), A061395(n+1))` -/
def P14215387565230553313.Spec : Prop :=
  ∀ n, P14215387565230553313.a n = A325223 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14215387565230553313.correct : P14215387565230553313.Spec := by
  sequence_tactic Tactics.offset_window_closers [A325223] [A325223.P14215387565230553313.a, A325223.P14926081058052058470.a] []

end A325223

/-! ## A325223.P2154819475713873538

`∑{d}[n+1, A297109(#)]-A263297(n+1)`
-/

namespace A325223.P2154819475713873538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A297109 d - A263297 (n + 1)

end

end A325223.P2154819475713873538

namespace A325223

/-- `∑{d}[n+1, A297109(#)]-A263297(n+1)` -/
def P2154819475713873538.Spec : Prop :=
  ∀ n, P2154819475713873538.a n = A325223 (n + 1)

end A325223

/-! ## A325223.P17434333974156255773

`A316436(2*(n+1))-1-A263297(n+1)`
-/

namespace A325223.P17434333974156255773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316436 (2 * (n + 1)) - 1 - A263297 (n + 1)

end

end A325223.P17434333974156255773

namespace A325223

/-- `A316436(2*(n+1))-1-A263297(n+1)` -/
def P17434333974156255773.Spec : Prop :=
  ∀ n, P17434333974156255773.a n = A325223 (n + 1)

end A325223

/-! ## A325223.P5413434583122471161

`A304739(A064664(n+1))-A263297(n+1)`
-/

namespace A325223.P5413434583122471161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304739 (A064664 (n + 1)).toNat - A263297 (n + 1)

end

end A325223.P5413434583122471161

namespace A325223

/-- `A304739(A064664(n+1))-A263297(n+1)` -/
def P5413434583122471161.Spec : Prop :=
  ∀ n, P5413434583122471161.a n = A325223 (n + 1)

end A325223

/-! ## A325223.P15646723836695914845

`A056239(n+1)-(A325178(n+1)+A257990(n+1))`
-/

namespace A325223.P15646723836695914845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - (A325178 (n + 1) + A257990 (n + 1))

end

end A325223.P15646723836695914845

namespace A325223

/-- `A056239(n+1)-(A325178(n+1)+A257990(n+1))` -/
def P15646723836695914845.Spec : Prop :=
  ∀ n, P15646723836695914845.a n = A325223 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15646723836695914845.correct : P15646723836695914845.Spec := by
  sequence_tactic Tactics.unfold_references [A325223] [A325223.P15646723836695914845.a, A325223.P14926081058052058470.a] [A056239, A056239.P13287054745083951466.a, A257990, A257990.P207201933363288377.a, A263297, A263297.P5892193695346266279.a, A325178, A325178.P15779599173894516213.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A061395, A061395.P8431317036300486107.a, A108951, A108951.P1294613322156543690.a, A325133, A325133.P17746794442660718236.a, A029837, A029837.P1050578713049589.a, A052126, A052126.P1944428405920482243.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A087207, A087207.P11502774318173954539.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A008578, A008578.P3639467937083264764.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a] {features := ["zpow", "choose"]}

end A325223

/-! ## A325223.P787901520829771139

`A325224(n+1)+A325225(n+1)-A263297(n+1)`
-/

namespace A325223.P787901520829771139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325224 (n + 1) + (A325225 (n + 1) - A263297 (n + 1))

end

end A325223.P787901520829771139

namespace A325223

/-- `A325224(n+1)+A325225(n+1)-A263297(n+1)` -/
def P787901520829771139.Spec : Prop :=
  ∀ n, P787901520829771139.a n = A325223 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P787901520829771139.correct : P787901520829771139.Spec := by
  sequence_tactic Tactics.unfold_references [A325223] [A325223.P787901520829771139.a, A325223.P14926081058052058470.a] [A056239, A056239.P13287054745083951466.a, A263297, A263297.P5892193695346266279.a, A325224, A325224.P1117031498842339426.a, A325225, A325225.P11031710889816755494.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A061395, A061395.P8431317036300486107.a, A108951, A108951.P1294613322156543690.a, A029837, A029837.P1050578713049589.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A087207, A087207.P11502774318173954539.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a] {features := ["zpow", "choose"]}

end A325223

/-! ## A325223.P2533132467147782511

`log2(A248692(n+1))-A263297(n+1)`
-/

namespace A325223.P2533132467147782511
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A248692 (n + 1) : ℝ) - (A263297 (n + 1) : ℝ)

end

end A325223.P2533132467147782511

namespace A325223

/-- `log2(A248692(n+1))-A263297(n+1)` -/
def P2533132467147782511.Spec : Prop :=
  ∀ n, P2533132467147782511.a n = (A325223 (n + 1) : ℝ)

end A325223

/-! ## A325223.P7588527241309912422

`A325135((n+1)*A105560(n+1))`
-/

namespace A325223.P7588527241309912422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325135 ((n + 1 : ℤ) * A105560 (n + 1)).toNat

end

end A325223.P7588527241309912422

namespace A325223

/-- `A325135((n+1)*A105560(n+1))` -/
def P7588527241309912422.Spec : Prop :=
  ∀ n, P7588527241309912422.a n = A325223 (n + 1)

end A325223

/-! ## A325223.P5112068291589585930

`A318995(A045965(n+1))-A263297(n+1)`
-/

namespace A325223.P5112068291589585930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318995 (A045965 (n + 1)).toNat - A263297 (n + 1)

end

end A325223.P5112068291589585930

namespace A325223

/-- `A318995(A045965(n+1))-A263297(n+1)` -/
def P5112068291589585930.Spec : Prop :=
  ∀ n, P5112068291589585930.a n = A325223 (n + 1)

end A325223

/-!
# A325224: Sum of prime indices of n minus the lesser of the number of prime factors of n counted with multiplicity and the maximum prime index of n.

The programs for A325224, the canonical program `A325224.P1117031498842339426` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325224 has offset 1).

The definition of A325224 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A325224.P1117031498842339426

`A056239(n+1)-A325225(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A325224

/-- `A056239(n+1)-A325225(n+1)` -/
def P1117031498842339426.Spec : Prop :=
  ∀ n, P1117031498842339426.a n = A325224 (n + 1)

theorem P1117031498842339426.correct : P1117031498842339426.Spec := by
  intro n
  simp only [A325224, Nat.add_sub_cancel]

end A325224

/-! ## A325224.P8847752538033080119

`A056239(n+1)-min(A001222(n+1), A061395(n+1))`
-/

namespace A325224.P8847752538033080119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - min (A001222 (n + 1)) (A061395 (n + 1))

end

end A325224.P8847752538033080119

namespace A325224

/-- `A056239(n+1)-min(A001222(n+1), A061395(n+1))` -/
def P8847752538033080119.Spec : Prop :=
  ∀ n, P8847752538033080119.a n = A325224 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8847752538033080119.correct : P8847752538033080119.Spec := by
  sequence_tactic Tactics.offset_window_closers [A325224] [A325224.P8847752538033080119.a, A325224.P1117031498842339426.a] []

end A325224

/-! ## A325224.P11184963568341083528

`∑{d}[1+n, A297109(#)]-A325225(n+1)`
-/

namespace A325224.P11184963568341083528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A297109 d - A325225 (n + 1)

end

end A325224.P11184963568341083528

namespace A325224

/-- `∑{d}[1+n, A297109(#)]-A325225(n+1)` -/
def P11184963568341083528.Spec : Prop :=
  ∀ n, P11184963568341083528.a n = A325224 (n + 1)

end A325224

/-! ## A325224.P5102476507868777064

`A316436(2*(n+1))-(A325225(n+1)+1)`
-/

namespace A325224.P5102476507868777064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316436 (2 * (n + 1)) - (A325225 (n + 1) + 1)

end

end A325224.P5102476507868777064

namespace A325224

/-- `A316436(2*(n+1))-(A325225(n+1)+1)` -/
def P5102476507868777064.Spec : Prop :=
  ∀ n, P5102476507868777064.a n = A325224 (n + 1)

end A325224

/-! ## A325224.P17800730545007722415

`A304739(A064664(n+1))-A325225(n+1)`
-/

namespace A325224.P17800730545007722415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304739 (A064664 (n + 1)).toNat - A325225 (n + 1)

end

end A325224.P17800730545007722415

namespace A325224

/-- `A304739(A064664(n+1))-A325225(n+1)` -/
def P17800730545007722415.Spec : Prop :=
  ∀ n, P17800730545007722415.a n = A325224 (n + 1)

end A325224

/-! ## A325224.P4182554381794252996

`A000523(n+1)+A339823(n+1)-A325225(n+1)`
-/

namespace A325224.P4182554381794252996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1) + (A339823 (n + 1) - A325225 (n + 1))

end

end A325224.P4182554381794252996

namespace A325224

/-- `A000523(n+1)+A339823(n+1)-A325225(n+1)` -/
def P4182554381794252996.Spec : Prop :=
  ∀ n, P4182554381794252996.a n = A325224 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4182554381794252996.correct : P4182554381794252996.Spec := by
  sequence_tactic Tactics.unfold_references [A325224] [A325224.P4182554381794252996.a, A325224.P1117031498842339426.a] [A000523, A000523.P3314682526375882520.a, A056239, A056239.P13287054745083951466.a, A325225, A325225.P11031710889816755494.a, A339823, A339823.P7188446837761765173.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A061395, A061395.P8431317036300486107.a, A108951, A108951.P1294613322156543690.a, A029837, A029837.P1050578713049589.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A087207, A087207.P11502774318173954539.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a] {features := ["zpow", "choose"]}

end A325224

/-! ## A325224.P7923110407525752589

`log2(A248692(n+1))-A325225(n+1)`
-/

namespace A325224.P7923110407525752589
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A248692 (n + 1) : ℝ) - (A325225 (n + 1) : ℝ)

end

end A325224.P7923110407525752589

namespace A325224

/-- `log2(A248692(n+1))-A325225(n+1)` -/
def P7923110407525752589.Spec : Prop :=
  ∀ n, P7923110407525752589.a n = (A325224 (n + 1) : ℝ)

end A325224

/-! ## A325224.P10859766080577102097

`A325166(n+1)+A079067(A331170(n+1)²)`
-/

namespace A325224.P10859766080577102097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325166 (n + 1) + A079067 (A331170 (n + 1) ^ 2).toNat

end

end A325224.P10859766080577102097

namespace A325224

/-- `A325166(n+1)+A079067(A331170(n+1)²)` -/
def P10859766080577102097.Spec : Prop :=
  ∀ n, P10859766080577102097.a n = A325224 (n + 1)

end A325224

/-! ## A325224.P5543453594230486550

`A325166(A331170(n+1)²)-A325166(n+1)`
-/

namespace A325224.P5543453594230486550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325166 (A331170 (n + 1) ^ 2).toNat - A325166 (n + 1)

end

end A325224.P5543453594230486550

namespace A325224

/-- `A325166(A331170(n+1)²)-A325166(n+1)` -/
def P5543453594230486550.Spec : Prop :=
  ∀ n, P5543453594230486550.a n = A325224 (n + 1)

end A325224

/-! ## A325224.P5270028010294970033

`A056239(n+1)-A257990(A068795(n+1))`
-/

namespace A325224.P5270028010294970033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A257990 (A068795 (n + 1)).toNat

end

end A325224.P5270028010294970033

namespace A325224

/-- `A056239(n+1)-A257990(A068795(n+1))` -/
def P5270028010294970033.Spec : Prop :=
  ∀ n, P5270028010294970033.a n = A325224 (n + 1)

end A325224

/-! ## A325224.P10709459915192044698

`A318995(A331170(n+1)²)/2`
-/

namespace A325224.P10709459915192044698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318995 (A331170 (n + 1) ^ 2).toNat : ℚ) / 2

end

end A325224.P10709459915192044698

namespace A325224

/-- `A318995(A331170(n+1)²)/2` -/
def P10709459915192044698.Spec : Prop :=
  ∀ n, P10709459915192044698.a n = (A325224 (n + 1) : ℚ)

end A325224

/-!
# A325225: Lesser of the number of prime factors of n counted with multiplicity and the maximum prime index of n.

The programs for A325225, the canonical program `A325225.P11031710889816755494` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325225 has offset 1).

The definition of A325225 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A325225.P11031710889816755494

`min(A001222(n+1), A061395(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A325225

/-- `min(A001222(n+1), A061395(n+1))` -/
def P11031710889816755494.Spec : Prop :=
  ∀ n, P11031710889816755494.a n = A325225 (n + 1)

theorem P11031710889816755494.correct : P11031710889816755494.Spec := by
  intro n
  simp only [A325225, Nat.add_sub_cancel]

end A325225

/-! ## A325225.P14321832222742588953

`A056239(n+1)-A325224(n+1)`
-/

namespace A325225.P14321832222742588953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A325224 (n + 1)

end

end A325225.P14321832222742588953

namespace A325225

/-- `A056239(n+1)-A325224(n+1)` -/
def P14321832222742588953.Spec : Prop :=
  ∀ n, P14321832222742588953.a n = A325225 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14321832222742588953.correct : P14321832222742588953.Spec := by
  sequence_tactic Tactics.unfold_references [A325225] [A325225.P14321832222742588953.a, A325225.P11031710889816755494.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A325224, A325224.P1117031498842339426.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a] {features := ["zpow", "choose"]}

end A325225

/-! ## A325225.P1258995774319567561

`∑{d}[n+1, A297109(#)]-A325224(n+1)`
-/

namespace A325225.P1258995774319567561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A297109 d - A325224 (n + 1)

end

end A325225.P1258995774319567561

namespace A325225

/-- `∑{d}[n+1, A297109(#)]-A325224(n+1)` -/
def P1258995774319567561.Spec : Prop :=
  ∀ n, P1258995774319567561.a n = A325225 (n + 1)

end A325225

/-! ## A325225.P10979851927188504335

`A316436(2*(n+1))-1-A325224(n+1)`
-/

namespace A325225.P10979851927188504335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316436 (2 * (n + 1)) - 1 - A325224 (n + 1)

end

end A325225.P10979851927188504335

namespace A325225

/-- `A316436(2*(n+1))-1-A325224(n+1)` -/
def P10979851927188504335.Spec : Prop :=
  ∀ n, P10979851927188504335.a n = A325225 (n + 1)

end A325225

/-! ## A325225.P15846420578194898402

`n+1-A178503(n+1)-A325224(n+1)`
-/

namespace A325225.P15846420578194898402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A178503 (n + 1) - A325224 (n + 1)

end

end A325225.P15846420578194898402

namespace A325225

/-- `n+1-A178503(n+1)-A325224(n+1)` -/
def P15846420578194898402.Spec : Prop :=
  ∀ n, P15846420578194898402.a n = A325225 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15846420578194898402.correct : P15846420578194898402.Spec := by
  sequence_tactic Tactics.unfold_references [A325225] [A325225.P15846420578194898402.a, A325225.P11031710889816755494.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A061395, A061395.P8431317036300486107.a, A178503, A178503.P4821530667985743072.a, A325224, A325224.P1117031498842339426.a, A029837, A029837.P1050578713049589.a, A056239, A056239.P13287054745083951466.a, A087207, A087207.P11502774318173954539.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A108951, A108951.P1294613322156543690.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a] {features := ["zpow"]}

end A325225

/-! ## A325225.P14443977259877716091

`A001222(n+1)+A061395(n+1)-A263297(n+1)`
-/

namespace A325225.P14443977259877716091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + (A061395 (n + 1) - A263297 (n + 1))

end

end A325225.P14443977259877716091

namespace A325225

/-- `A001222(n+1)+A061395(n+1)-A263297(n+1)` -/
def P14443977259877716091.Spec : Prop :=
  ∀ n, P14443977259877716091.a n = A325225 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14443977259877716091.correct : P14443977259877716091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A325225] [A325225.P14443977259877716091.a, A325225.P11031710889816755494.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A061395, A061395.P8431317036300486107.a, A263297, A263297.P5892193695346266279.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a]

end A325225

/-! ## A325225.P12931789508562103044

`A263297(A046523(n+1))+A061395(n+1)-A263297(n+1)`
-/

namespace A325225.P12931789508562103044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263297 (A046523 (n + 1)).toNat + (A061395 (n + 1) - A263297 (n + 1))

end

end A325225.P12931789508562103044

namespace A325225

/-- `A263297(A046523(n+1))+A061395(n+1)-A263297(n+1)` -/
def P12931789508562103044.Spec : Prop :=
  ∀ n, P12931789508562103044.a n = A325225 (n + 1)

end A325225

/-! ## A325225.P24534468229014278

`A055396(A006530(n+1)*A105560(n+1))`
-/

namespace A325225.P24534468229014278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A006530 (n + 1) * A105560 (n + 1)).toNat

end

end A325225.P24534468229014278

namespace A325225

/-- `A055396(A006530(n+1)*A105560(n+1))` -/
def P24534468229014278.Spec : Prop :=
  ∀ n, P24534468229014278.a n = A325225 (n + 1)

end A325225

/-! ## A325225.P9983321478239458527

`A001222(gcd(A061142(n+1), A181821(n+1)))`
-/

namespace A325225.P9983321478239458527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.gcd (A061142 (n + 1)) (A181821 (n + 1)))

end

end A325225.P9983321478239458527

namespace A325225

/-- `A001222(gcd(A061142(n+1), A181821(n+1)))` -/
def P9983321478239458527.Spec : Prop :=
  ∀ n, P9983321478239458527.a n = A325225 (n + 1)

end A325225

/-! ## A325225.P2145497816876485387

`A001222(A331170(n+1)%A094743(n+1))`
-/

namespace A325225.P2145497816876485387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.tmod (A331170 (n + 1)) (A094743 (n + 1))).toNat

end

end A325225.P2145497816876485387

namespace A325225

/-- `A001222(A331170(n+1)%A094743(n+1))` -/
def P2145497816876485387.Spec : Prop :=
  ∀ n, P2145497816876485387.a n = A325225 (n + 1)

end A325225

/-! ## A325225.P711421985833712258

`A001222(A331170(n+1)²)/2`
-/

namespace A325225.P711421985833712258
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (A331170 (n + 1) ^ 2).toNat : ℚ) / 2

end

end A325225.P711421985833712258

namespace A325225

/-- `A001222(A331170(n+1)²)/2` -/
def P711421985833712258.Spec : Prop :=
  ∀ n, P711421985833712258.a n = (A325225 (n + 1) : ℚ)

end A325225

/-! ## A325225.P9371000070869738141

`A257990(A068795(n+1))`
-/

namespace A325225.P9371000070869738141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257990 (A068795 (n + 1)).toNat

end

end A325225.P9371000070869738141

namespace A325225

/-- `A257990(A068795(n+1))` -/
def P9371000070869738141.Spec : Prop :=
  ∀ n, P9371000070869738141.a n = A325225 (n + 1)

end A325225

/-!
# A325226: Number of prime factors of n that are less than the largest, counted with multiplicity.

The programs for A325226, the canonical program `A325226.P4472600260495826987` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325226 has offset 1).

The definition of A325226 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071178, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A325226.P4472600260495826987

`A001222(n+1)-A071178(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A325226

/-- `A001222(n+1)-A071178(n+1)` -/
def P4472600260495826987.Spec : Prop :=
  ∀ n, P4472600260495826987.a n = A325226 (n + 1)

theorem P4472600260495826987.correct : P4472600260495826987.Spec := by
  intro n
  simp only [A325226, Nat.add_sub_cancel]

end A325226

/-! ## A325226.P17012701685855929148

`A001222((n+1)/A053585(n+1))`
-/

namespace A325226.P17012701685855929148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A053585 (n + 1) : ℚ))).toNat

end

end A325226.P17012701685855929148

namespace A325226

/-- `A001222((n+1)/A053585(n+1))` -/
def P17012701685855929148.Spec : Prop :=
  ∀ n, P17012701685855929148.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P7391524752156791255

`∑{e}[A051119(1+n), #]`
-/

namespace A325226.P7391524752156791255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051119 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A325226.P7391524752156791255

namespace A325226

/-- `∑{e}[A051119(1+n), #]` -/
def P7391524752156791255.Spec : Prop :=
  ∀ n, (P7391524752156791255.a n : ℤ) = A325226 (n + 1)

end A325226

/-! ## A325226.P1880884202936794617

`∑{e}[n+1, #]-A071178(n+1)`
-/

namespace A325226.P1880884202936794617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - A071178 (n + 1)

end

end A325226.P1880884202936794617

namespace A325226

/-- `∑{e}[n+1, #]-A071178(n+1)` -/
def P1880884202936794617.Spec : Prop :=
  ∀ n, P1880884202936794617.a n = A325226 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1880884202936794617.correct : P1880884202936794617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A325226] [A325226.P1880884202936794617.f1, A325226.P1880884202936794617.a, A325226.P4472600260495826987.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A071178, A071178.P17375525505785378954.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A325226

/-! ## A325226.P3062787060141484872

`A001222(A051119(n+1))`
-/

namespace A325226.P3062787060141484872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A051119 (n + 1)).toNat

end

end A325226.P3062787060141484872

namespace A325226

/-- `A001222(A051119(n+1))` -/
def P3062787060141484872.Spec : Prop :=
  ∀ n, P3062787060141484872.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P13492154098623460956

`A252736(A243074(n+1))`
-/

namespace A325226.P13492154098623460956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (A243074 (n + 1)).toNat

end

end A325226.P13492154098623460956

namespace A325226

/-- `A252736(A243074(n+1))` -/
def P13492154098623460956.Spec : Prop :=
  ∀ n, P13492154098623460956.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P15865620991091774765

`A243055(A329607(n+1))`
-/

namespace A325226.P15865620991091774765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243055 (A329607 (n + 1)).toNat

end

end A325226.P15865620991091774765

namespace A325226

/-- `A243055(A329607(n+1))` -/
def P15865620991091774765.Spec : Prop :=
  ∀ n, P15865620991091774765.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P12814959535663161538

`A001222(n+1)-val(n+1, A006530(2*(n+1)))`
-/

namespace A325226.P12814959535663161538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - (SequenceMachineLib.valuation (n + 1) (A006530 (2 * (n + 1))).toNat : ℤ)

end

end A325226.P12814959535663161538

namespace A325226

/-- `A001222(n+1)-val(n+1, A006530(2*(n+1)))` -/
def P12814959535663161538.Spec : Prop :=
  ∀ n, P12814959535663161538.a n = A325226 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12814959535663161538.correct : P12814959535663161538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A325226] [A325226.P12814959535663161538.a, A325226.P4472600260495826987.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A006530, A006530.P7497384957521200611.a, A071178, A071178.P17375525505785378954.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A325226

/-! ## A325226.P12698370540737280892

`A001222(n+1)-A001222(A053585(n+1))`
-/

namespace A325226.P12698370540737280892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A053585 (n + 1)).toNat

end

end A325226.P12698370540737280892

namespace A325226

/-- `A001222(n+1)-A001222(A053585(n+1))` -/
def P12698370540737280892.Spec : Prop :=
  ∀ n, P12698370540737280892.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P14804694928365379007

`A001222(n+1)-A124010(∑[A001221(n+1)]+1)`
-/

namespace A325226.P14804694928365379007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A124010 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A325226.P14804694928365379007

namespace A325226

/-- `A001222(n+1)-A124010(∑[A001221(n+1)]+1)` -/
def P14804694928365379007.Spec : Prop :=
  ∀ n, P14804694928365379007.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P13267227724783372845

`A064742(A064664(n+1))-A071178(n+1)`
-/

namespace A325226.P13267227724783372845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064742 (A064664 (n + 1)).toNat - A071178 (n + 1)

end

end A325226.P13267227724783372845

namespace A325226

/-- `A064742(A064664(n+1))-A071178(n+1)` -/
def P13267227724783372845.Spec : Prop :=
  ∀ n, P13267227724783372845.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P12400008708085608630

`A285726(2*A051119(2*(n+1)))`
-/

namespace A325226.P12400008708085608630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285726 (2 * A051119 (2 * (n + 1))).toNat

end

end A325226.P12400008708085608630

namespace A325226

/-- `A285726(2*A051119(2*(n+1)))` -/
def P12400008708085608630.Spec : Prop :=
  ∀ n, P12400008708085608630.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P295634081345910602

`A061395(A122111(A051119(n+1))²)`
-/

namespace A325226.P295634081345910602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A122111 (A051119 (n + 1)).toNat ^ 2).toNat

end

end A325226.P295634081345910602

namespace A325226

/-- `A061395(A122111(A051119(n+1))²)` -/
def P295634081345910602.Spec : Prop :=
  ∀ n, P295634081345910602.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P2366229574074626303

`A062977(A329600(n+1))`
-/

namespace A325226.P2366229574074626303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062977 (A329600 (n + 1)).toNat

end

end A325226.P2366229574074626303

namespace A325226

/-- `A062977(A329600(n+1))` -/
def P2366229574074626303.Spec : Prop :=
  ∀ n, P2366229574074626303.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P11750114813856911385

`A087436(A137502(n+1))`
-/

namespace A325226.P11750114813856911385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 (A137502 (n + 1)).toNat

end

end A325226.P11750114813856911385

namespace A325226

/-- `A087436(A137502(n+1))` -/
def P11750114813856911385.Spec : Prop :=
  ∀ n, P11750114813856911385.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P15337578732108890495

`A362983(A069799(n+1))`
-/

namespace A325226.P15337578732108890495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362983 (A069799 (n + 1)).toNat

end

end A325226.P15337578732108890495

namespace A325226

/-- `A362983(A069799(n+1))` -/
def P15337578732108890495.Spec : Prop :=
  ∀ n, P15337578732108890495.a n = A325226 (n + 1)

end A325226

/-! ## A325226.P15442032054723636573

`A252736(A243057(n+1))`
-/

namespace A325226.P15442032054723636573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (A243057 (n + 1)).toNat

end

end A325226.P15442032054723636573

namespace A325226

/-- `A252736(A243057(n+1))` -/
def P15442032054723636573.Spec : Prop :=
  ∀ n, P15442032054723636573.a n = A325226 (n + 1)

end A325226

/-!
# A325227: Regular triangle read by rows where T(n,k) is the number of integer partitions of n such that the lesser of the maximum part and the number of parts is k.

The programs for A325227, there is no canonical definition to state claims against.
-/

/-! ## A325227.P17485736988379655895

`and(A130233(A018910(n)), A325188(n))`
-/

namespace A325227.P17485736988379655895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A130233 (A018910 n).toNat) (A325188 n)

end

end A325227.P17485736988379655895

/-! ## A325227.P16291666185339845443

`and(A130233(A048577(n)), A325188(n))`
-/

namespace A325227.P16291666185339845443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A130233 (A048577 n).toNat) (A325188 n)

end

end A325227.P16291666185339845443

/-! ## A325227.P9678012444939635239

`A274095(A325188(n)%A110918(n+1))`
-/

namespace A325227.P9678012444939635239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274095 (Int.tmod (A325188 n) (A110918 (n + 1))).toNat

end

end A325227.P9678012444939635239

/-! ## A325227.P7541963759377079820

`and(A052905(A092325(n+1)), A325188(n))`
-/

namespace A325227.P7541963759377079820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A052905 (A092325 (n + 1)).toNat) (A325188 n)

end

end A325227.P7541963759377079820

/-! ## A325227.P2481201035422458896

`and(A130233(A071679(n+1)), A325188(n))`
-/

namespace A325227.P2481201035422458896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A130233 (A071679 (n + 1)).toNat) (A325188 n)

end

end A325227.P2481201035422458896

/-!
# A325228: Number of integer partitions of n such that the lesser of the maximum part and the number of parts is 3.

The programs for A325228, there is no canonical definition to state claims against.
-/

/-! ## A325228.P9808113709157558401

`ceil(log2(A309684(A000678(n))+1))`
-/

namespace A325228.P9808113709157558401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A309684 (A000678 n).toNat + 1 : ℝ)⌉

end

end A325228.P9808113709157558401

/-! ## A325228.P12313705388832669505

`∑[A079066(A146164(n)+A000079(n))]`
-/

namespace A325228.P12313705388832669505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (A146164 n + A000079 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325228.P12313705388832669505

/-!
# A325229: Heinz numbers of integer partitions such that lesser of the maximum part and the number of parts is 2.

The programs for A325229, the canonical program `A325229.P2028197269220119342` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325229 has offset 1).

The definition of A325229 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325229.P2028197269220119342

`eq[2, A325225(1+n)]+1`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A325229

/-- `eq[2, A325225(1+n)]+1` -/
def P2028197269220119342.Spec : Prop :=
  ∀ n, (P2028197269220119342.a n : ℤ) = A325229 (n + 1)

theorem P2028197269220119342.correct : P2028197269220119342.Spec := by
  intro n
  simp only [A325229, Nat.add_sub_cancel]

end A325229

/-! ## A325229.P587462456694120267

`eq[n, xor(n, a(A325225(n)))]` with `a(0)=3`
-/

namespace A325229.P587462456694120267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f2 =>
  Nat.xor n (f2 (A325225 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A325229.P587462456694120267

namespace A325229

/-- `eq[n, xor(n, a(A325225(n)))]` -/
def P587462456694120267.Spec : Prop :=
  ∀ n, (P587462456694120267.a n : ℤ) = A325229 (n + 1)

end A325229

/-! ## A325229.P826582663946685505

`eq[2, A325225(n^floor(atan(n)))]`
-/

namespace A325229.P826582663946685505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325225 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325229.P826582663946685505

namespace A325229

/-- `eq[2, A325225(n^floor(atan(n)))]` -/
def P826582663946685505.Spec : Prop :=
  ∀ n, (P826582663946685505.a n : ℤ) = A325229 (n + 1)

end A325229

/-! ## A325229.P11933686623624153261

`eq[2, A325225(n*a(2%n))]` with `a(0)=1`
-/

namespace A325229.P11933686623624153261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A325225 ((n : ℤ) * f2 (2 % n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325229.P11933686623624153261

namespace A325229

/-- `eq[2, A325225(n*a(2%n))]` -/
def P11933686623624153261.Spec : Prop :=
  ∀ n, (P11933686623624153261.a n : ℤ) = A325229 (n + 1)

end A325229

/-! ## A325229.P14680497275672785770

`lt[abs(2-A325225(n+2)), 1]+2`
-/

namespace A325229.P14680497275672785770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A325225 (n + 2)|

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A325229.P14680497275672785770

namespace A325229

/-- `lt[abs(2-A325225(n+2)), 1]+2` -/
def P14680497275672785770.Spec : Prop :=
  ∀ n, (P14680497275672785770.a n : ℤ) = A325229 (n + 1)

end A325229

/-! ## A325229.P4474278311395146070

`eq[2, A001222(A331170(n+1))]+1`
-/

namespace A325229.P4474278311395146070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A331170 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325229.P4474278311395146070

namespace A325229

/-- `eq[2, A001222(A331170(n+1))]+1` -/
def P4474278311395146070.Spec : Prop :=
  ∀ n, (P4474278311395146070.a n : ℤ) = A325229 (n + 1)

end A325229

/-! ## A325229.P9135855441797510830

`A020725(eq[2, A325225(n+1)])`
-/

namespace A325229.P9135855441797510830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325225 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325229.P9135855441797510830

namespace A325229

/-- `A020725(eq[2, A325225(n+1)])` -/
def P9135855441797510830.Spec : Prop :=
  ∀ n, P9135855441797510830.a n = A325229 (n + 1)

end A325229

/-! ## A325229.P2061452318711786798

`A061767(eq[2, A325225(n+1)])`
-/

namespace A325229.P2061452318711786798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325225 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325229.P2061452318711786798

namespace A325229

/-- `A061767(eq[2, A325225(n+1)])` -/
def P2061452318711786798.Spec : Prop :=
  ∀ n, P2061452318711786798.a n = A325229 (n + 1)

end A325229

/-! ## A325229.P3218831874788238676

`eq[2, A325225(A028310(n))]`
-/

namespace A325229.P3218831874788238676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325225 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325229.P3218831874788238676

namespace A325229

/-- `eq[2, A325225(A028310(n))]` -/
def P3218831874788238676.Spec : Prop :=
  ∀ n, (P3218831874788238676.a n : ℤ) = A325229 (n + 1)

end A325229

/-! ## A325229.P14480219450967087689

`A113484(eq[2, A325225(n+1)])`
-/

namespace A325229.P14480219450967087689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325225 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113484 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325229.P14480219450967087689

namespace A325229

/-- `A113484(eq[2, A325225(n+1)])` -/
def P14480219450967087689.Spec : Prop :=
  ∀ n, P14480219450967087689.a n = A325229 (n + 1)

end A325229

/-!
# A325230: Numbers of the form p^k * q, p and q prime, p > q, k > 0.

The programs for A325230, the canonical program `A325230.P9877778358834932204` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325230 has offset 1).

The definition of A325230 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325230.P9877778358834932204

`eq[1, A325226(1+n)]+1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A325230

/-- `eq[1, A325226(1+n)]+1` -/
def P9877778358834932204.Spec : Prop :=
  ∀ n, (P9877778358834932204.a n : ℤ) = A325230 (n + 1)

theorem P9877778358834932204.correct : P9877778358834932204.Spec := by
  intro n
  simp only [A325230, Nat.add_sub_cancel]

end A325230

/-! ## A325230.P12732077194392461737

`filter[A280862(n+1), A402594(#)]`
-/

namespace A325230.P12732077194392461737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280862 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402594 (f1 j).toNat = 1) n)

end

end A325230.P12732077194392461737

namespace A325230

/-- `filter[A280862(n+1), A402594(#)]` -/
def P12732077194392461737.Spec : Prop :=
  ∀ n, P12732077194392461737.a n = A325230 (n + 1)

end A325230

/-! ## A325230.P4358126521017336035

`filter[A084227(n+1), A402594(#)]`
-/

namespace A325230.P4358126521017336035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402594 (f1 j).toNat = 1) n)

end

end A325230.P4358126521017336035

namespace A325230

/-- `filter[A084227(n+1), A402594(#)]` -/
def P4358126521017336035.Spec : Prop :=
  ∀ n, P4358126521017336035.a n = A325230 (n + 1)

end A325230

/-! ## A325230.P13191878625678166285

`filter[A007774(n+1), A402594(#)]`
-/

namespace A325230.P13191878625678166285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402594 (f1 j).toNat = 1) n)

end

end A325230.P13191878625678166285

namespace A325230

/-- `filter[A007774(n+1), A402594(#)]` -/
def P13191878625678166285.Spec : Prop :=
  ∀ n, P13191878625678166285.a n = A325230 (n + 1)

end A325230

/-! ## A325230.P4338118489478091828

`∩[A007774(n+1), A325397(n+1)]`
-/

namespace A325230.P4338118489478091828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325397 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P4338118489478091828

namespace A325230

/-- `∩[A007774(n+1), A325397(n+1)]` -/
def P4338118489478091828.Spec : Prop :=
  ∀ n, (P4338118489478091828.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P2033769751223885734

`eq[2, A322373(1+n)]+1`
-/

namespace A325230.P2033769751223885734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322373 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325230.P2033769751223885734

namespace A325230

/-- `eq[2, A322373(1+n)]+1` -/
def P2033769751223885734.Spec : Prop :=
  ∀ n, (P2033769751223885734.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P2961111707118305532

`∩[A007774(n+1), A325361(n+1)]`
-/

namespace A325230.P2961111707118305532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325361 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P2961111707118305532

namespace A325230

/-- `∩[A007774(n+1), A325361(n+1)]` -/
def P2961111707118305532.Spec : Prop :=
  ∀ n, (P2961111707118305532.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P3430895665799217776

`∩[A007774(n+1), A342526(n+1)]`
-/

namespace A325230.P3430895665799217776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342526 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P3430895665799217776

namespace A325230

/-- `∩[A007774(n+1), A342526(n+1)]` -/
def P3430895665799217776.Spec : Prop :=
  ∀ n, (P3430895665799217776.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P17543176684544936338

`filter[A070915(n+1), A402594(#)]`
-/

namespace A325230.P17543176684544936338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070915 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402594 (f1 j).toNat = 1) n)

end

end A325230.P17543176684544936338

namespace A325230

/-- `filter[A070915(n+1), A402594(#)]` -/
def P17543176684544936338.Spec : Prop :=
  ∀ n, P17543176684544936338.a n = A325230 (n + 1)

end A325230

/-! ## A325230.P8944380099076518437

`∩[A084227(n+1), A230766(n+1)]`
-/

namespace A325230.P8944380099076518437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P8944380099076518437

namespace A325230

/-- `∩[A084227(n+1), A230766(n+1)]` -/
def P8944380099076518437.Spec : Prop :=
  ∀ n, (P8944380099076518437.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P9700978907605963953

`∩[A007774(n+1), A080364(n+1)]`
-/

namespace A325230.P9700978907605963953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080364 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P9700978907605963953

namespace A325230

/-- `∩[A007774(n+1), A080364(n+1)]` -/
def P9700978907605963953.Spec : Prop :=
  ∀ n, (P9700978907605963953.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P17461067393582413953

`∩[A070915(n+1), A080364(n+1)]`
-/

namespace A325230.P17461067393582413953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070915 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080364 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P17461067393582413953

namespace A325230

/-- `∩[A070915(n+1), A080364(n+1)]` -/
def P17461067393582413953.Spec : Prop :=
  ∀ n, (P17461067393582413953.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P3342655092473764291

`∩[A080364(n+1), A084227(n+1)]`
-/

namespace A325230.P3342655092473764291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080364 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084227 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P3342655092473764291

namespace A325230

/-- `∩[A080364(n+1), A084227(n+1)]` -/
def P3342655092473764291.Spec : Prop :=
  ∀ n, (P3342655092473764291.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P340552503997559872

`∩[A080364(n+1), A280862(n+1)]`
-/

namespace A325230.P340552503997559872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080364 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280862 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P340552503997559872

namespace A325230

/-- `∩[A080364(n+1), A280862(n+1)]` -/
def P340552503997559872.Spec : Prop :=
  ∀ n, (P340552503997559872.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P2964321501136257428

`∩[A080364(n+1), A396597(n+1)]`
-/

namespace A325230.P2964321501136257428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080364 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396597 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P2964321501136257428

namespace A325230

/-- `∩[A080364(n+1), A396597(n+1)]` -/
def P2964321501136257428.Spec : Prop :=
  ∀ n, (P2964321501136257428.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P5365179658774977358

`∩[A007774(n+1), A065200(n+1)]`
-/

namespace A325230.P5365179658774977358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065200 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P5365179658774977358

namespace A325230

/-- `∩[A007774(n+1), A065200(n+1)]` -/
def P5365179658774977358.Spec : Prop :=
  ∀ n, (P5365179658774977358.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P348802391611252721

`∩[A065200(n+1), A084227(n+1)]`
-/

namespace A325230.P348802391611252721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084227 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P348802391611252721

namespace A325230

/-- `∩[A065200(n+1), A084227(n+1)]` -/
def P348802391611252721.Spec : Prop :=
  ∀ n, (P348802391611252721.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P4554960958881716601

`∩[A065200(n+1), A396597(n+1)]`
-/

namespace A325230.P4554960958881716601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396597 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P4554960958881716601

namespace A325230

/-- `∩[A065200(n+1), A396597(n+1)]` -/
def P4554960958881716601.Spec : Prop :=
  ∀ n, (P4554960958881716601.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P8498685418784597871

`∩[A084227(n+1), A304678(n+1)]`
-/

namespace A325230.P8498685418784597871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304678 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P8498685418784597871

namespace A325230

/-- `∩[A084227(n+1), A304678(n+1)]` -/
def P8498685418784597871.Spec : Prop :=
  ∀ n, (P8498685418784597871.a n : ℤ) = A325230 (n + 1)

end A325230

/-! ## A325230.P11063943227955330237

`∩[A084227(n+1), A329138(n+1)]`
-/

namespace A325230.P11063943227955330237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329138 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325230.P11063943227955330237

namespace A325230

/-- `∩[A084227(n+1), A329138(n+1)]` -/
def P11063943227955330237.Spec : Prop :=
  ∀ n, (P11063943227955330237.a n : ℤ) = A325230 (n + 1)

end A325230

/-!
# A325231: Numbers of the form 2 * p or 3 * 2^k, p prime, k > 1.

The programs for A325231, the canonical program `A325231.P9137569459129641443` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325231 has offset 1).

The definition of A325231 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2304 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325231.P8025615949602131690

`filter[A385755(1+n), A353671(#)]`
-/

namespace A325231.P8025615949602131690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385755 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353671 (f1 j).toNat = 1) n)

end

end A325231.P8025615949602131690

namespace A325231

/-- `filter[A385755(1+n), A353671(#)]` -/
def P8025615949602131690.Spec : Prop :=
  ∀ n, P8025615949602131690.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P11813766836317346846

`∩[A100368(n+1), A385755(n+1)]`
-/

namespace A325231.P11813766836317346846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385755 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325231.P11813766836317346846

namespace A325231

/-- `∩[A100368(n+1), A385755(n+1)]` -/
def P11813766836317346846.Spec : Prop :=
  ∀ n, (P11813766836317346846.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P9137569459129641443

`filter[A325229(n+1), A340371(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A325231

/-- `filter[A325229(n+1), A340371(#)]` -/
def P9137569459129641443.Spec : Prop :=
  ∀ n, P9137569459129641443.a n = A325231 (n + 1)

theorem P9137569459129641443.correct : P9137569459129641443.Spec := by
  intro n
  simp only [A325231, Nat.add_sub_cancel]

end A325231

/-! ## A325231.P7951195229774767530

`filter[A325229(n+1), A340374(#)]`
-/

namespace A325231.P7951195229774767530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340374 (f1 j).toNat = 1) n)

end

end A325231.P7951195229774767530

namespace A325231

/-- `filter[A325229(n+1), A340374(#)]` -/
def P7951195229774767530.Spec : Prop :=
  ∀ n, P7951195229774767530.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P191146338503958648

`filter[A325229(n+1), A353670(#)]`
-/

namespace A325231.P191146338503958648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A325231.P191146338503958648

namespace A325231

/-- `filter[A325229(n+1), A353670(#)]` -/
def P191146338503958648.Spec : Prop :=
  ∀ n, P191146338503958648.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P17119500967480761063

`filter[A325229(n+1), A353671(#)]`
-/

namespace A325231.P17119500967480761063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353671 (f1 j).toNat = 1) n)

end

end A325231.P17119500967480761063

namespace A325231

/-- `filter[A325229(n+1), A353671(#)]` -/
def P17119500967480761063.Spec : Prop :=
  ∀ n, P17119500967480761063.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P9789248139239719104

`∩[A038550(n+1), A325229(n+1)]`
-/

namespace A325231.P9789248139239719104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038550 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325229 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325231.P9789248139239719104

namespace A325231

/-- `∩[A038550(n+1), A325229(n+1)]` -/
def P9789248139239719104.Spec : Prop :=
  ∀ n, (P9789248139239719104.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P7935264379659303273

`∩[A093641(n+1), A325229(n+1)]`
-/

namespace A325231.P7935264379659303273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325229 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325231.P7935264379659303273

namespace A325231

/-- `∩[A093641(n+1), A325229(n+1)]` -/
def P7935264379659303273.Spec : Prop :=
  ∀ n, (P7935264379659303273.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P1637922382014437169

`∩[A100368(n+1), A325229(n+1)]`
-/

namespace A325231.P1637922382014437169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325229 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325231.P1637922382014437169

namespace A325231

/-- `∩[A100368(n+1), A325229(n+1)]` -/
def P1637922382014437169.Spec : Prop :=
  ∀ n, (P1637922382014437169.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P8449482496214245762

`∩[A036348(n+1), A385755(n+1)]`
-/

namespace A325231.P8449482496214245762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385755 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325231.P8449482496214245762

namespace A325231

/-- `∩[A036348(n+1), A385755(n+1)]` -/
def P8449482496214245762.Spec : Prop :=
  ∀ n, (P8449482496214245762.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P10649546984651524844

`filter[A328028(n+1), A353670(#)]`
-/

namespace A325231.P10649546984651524844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328028 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A325231.P10649546984651524844

namespace A325231

/-- `filter[A328028(n+1), A353670(#)]` -/
def P10649546984651524844.Spec : Prop :=
  ∀ n, P10649546984651524844.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P1582100956645184637

`filter[A328028(n+1), A353671(#)]`
-/

namespace A325231.P1582100956645184637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328028 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353671 (f1 j).toNat = 1) n)

end

end A325231.P1582100956645184637

namespace A325231

/-- `filter[A328028(n+1), A353671(#)]` -/
def P1582100956645184637.Spec : Prop :=
  ∀ n, P1582100956645184637.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P7181830428316625362

`filter[A328028(n+3), A340371(#)]`
-/

namespace A325231.P7181830428316625362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328028 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A325231.P7181830428316625362

namespace A325231

/-- `filter[A328028(n+3), A340371(#)]` -/
def P7181830428316625362.Spec : Prop :=
  ∀ n, P7181830428316625362.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P3570669244898979312

`∩[A038550(n+1), A328028(n+1)]`
-/

namespace A325231.P3570669244898979312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038550 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325231.P3570669244898979312

namespace A325231

/-- `∩[A038550(n+1), A328028(n+1)]` -/
def P3570669244898979312.Spec : Prop :=
  ∀ n, (P3570669244898979312.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P11007525447392036615

`∩[A100368(n+1), A328028(n+1)]`
-/

namespace A325231.P11007525447392036615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325231.P11007525447392036615

namespace A325231

/-- `∩[A100368(n+1), A328028(n+1)]` -/
def P11007525447392036615.Spec : Prop :=
  ∀ n, (P11007525447392036615.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P5772179177464335903

`∩[A036350(n+1), A385755(n+1)]`
-/

namespace A325231.P5772179177464335903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385755 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325231.P5772179177464335903

namespace A325231

/-- `∩[A036350(n+1), A385755(n+1)]` -/
def P5772179177464335903.Spec : Prop :=
  ∀ n, (P5772179177464335903.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P8916999321941179482

`filter[A289509(n+1), A340831(#)]`
-/

namespace A325231.P8916999321941179482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289509 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340831 (f1 j).toNat = 1) n)

end

end A325231.P8916999321941179482

namespace A325231

/-- `filter[A289509(n+1), A340831(#)]` -/
def P8916999321941179482.Spec : Prop :=
  ∀ n, P8916999321941179482.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P3813033036516290024

`2*(eq[2, A274616(A204217(n+1))]+1)`
-/

namespace A325231.P3813033036516290024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274616 (A204217 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A325231.P3813033036516290024

namespace A325231

/-- `2*(eq[2, A274616(A204217(n+1))]+1)` -/
def P3813033036516290024.Spec : Prop :=
  ∀ n, (P3813033036516290024.a n : ℤ) = A325231 (n + 1)

end A325231

/-! ## A325231.P9173133996318080040

`A103517(eq[2, A000720(A204217(n+1))])`
-/

namespace A325231.P9173133996318080040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A204217 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325231.P9173133996318080040

namespace A325231

/-- `A103517(eq[2, A000720(A204217(n+1))])` -/
def P9173133996318080040.Spec : Prop :=
  ∀ n, P9173133996318080040.a n = A325231 (n + 1)

end A325231

/-! ## A325231.P15364630147488576654

`A005408(eq[A000034(n), A317840(n+1)])+1`
-/

namespace A325231.P15364630147488576654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317840 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n) + 1

end

end A325231.P15364630147488576654

namespace A325231

/-- `A005408(eq[A000034(n), A317840(n+1)])+1` -/
def P15364630147488576654.Spec : Prop :=
  ∀ n, P15364630147488576654.a n = A325231 (n + 1)

end A325231

/-!
# A325232: Number of integer partitions (of any nonnegative integer) whose sum minus the lesser of their maximum part and their number of parts is n.

The programs for A325232, there is no canonical definition to state claims against.
-/

/-! ## A325232.P12926857115206606264

`A003056(A000041(n)*A332578(n+3))`
-/

namespace A325232.P12926857115206606264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A000041 n * A332578 (n + 3)).toNat

end

end A325232.P12926857115206606264

/-! ## A325232.P1606626442242278259

`A257639(A007894(3*n+2))+A248420(n+1)`
-/

namespace A325232.P1606626442242278259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A007894 (3 * n + 2 + 10)).toNat + A248420 (n + 1)

end

end A325232.P1606626442242278259

/-! ## A325232.P1049497421031458852

`A088725(A000070(n))+A025065(n)`
-/

namespace A325232.P1049497421031458852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088725 (A000070 n).toNat + A025065 n

end

end A325232.P1049497421031458852

/-! ## A325232.P12694693822789091904

`A000194(A062748(n)*A260710(n))`
-/

namespace A325232.P12694693822789091904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A062748 n * A260710 n).toNat

end

end A325232.P12694693822789091904

/-! ## A325232.P5088855656461436600

`A029836(A025591(2*n+3))+A006128(n)`
-/

namespace A325232.P5088855656461436600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029836 (A025591 (2 * n + 3)).toNat + A006128 n

end

end A325232.P5088855656461436600

/-!
# A325233: Heinz numbers of integer partitions with Dyson rank 1.

The programs for A325233, the canonical program `A325233.P5393862305569806177` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325233 has offset 1).

The definition of A325233 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 158 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325233.P6052501676599080744

`∩[A325235(n+1), A340604(n+1)]`
-/

namespace A325233.P6052501676599080744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340604 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325233.P6052501676599080744

namespace A325233

/-- `∩[A325235(n+1), A340604(n+1)]` -/
def P6052501676599080744.Spec : Prop :=
  ∀ n, (P6052501676599080744.a n : ℤ) = A325233 (n + 1)

end A325233

/-! ## A325233.P3024678086389033084

`∩[A325235(n+1), A340787(n+1)]`
-/

namespace A325233.P3024678086389033084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340787 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325233.P3024678086389033084

namespace A325233

/-- `∩[A325235(n+1), A340787(n+1)]` -/
def P3024678086389033084.Spec : Prop :=
  ∀ n, (P3024678086389033084.a n : ℤ) = A325233 (n + 1)

end A325233

/-! ## A325233.P17151195366325957502

`∩[A324562(n+1), A325235(n+1)]`
-/

namespace A325233.P17151195366325957502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324562 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325233.P17151195366325957502

namespace A325233

/-- `∩[A324562(n+1), A325235(n+1)]` -/
def P17151195366325957502.Spec : Prop :=
  ∀ n, (P17151195366325957502.a n : ℤ) = A325233 (n + 1)

end A325233

/-! ## A325233.P5393862305569806177

`eq[1, A257541(n+2)]+2`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A325233

/-- `eq[1, A257541(n+2)]+2` -/
def P5393862305569806177.Spec : Prop :=
  ∀ n, (P5393862305569806177.a n : ℤ) = A325233 (n + 1)

theorem P5393862305569806177.correct : P5393862305569806177.Spec := by
  intro n
  simp only [A325233, Nat.add_sub_cancel]

end A325233

/-! ## A325233.P9032220892768718282

`eq[A001222(n+1)+1, A049084(A006530(n+1))]+1`
-/

namespace A325233.P9032220892768718282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A006530 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325233.P9032220892768718282

namespace A325233

/-- `eq[A001222(n+1)+1, A049084(A006530(n+1))]+1` -/
def P9032220892768718282.Spec : Prop :=
  ∀ n, (P9032220892768718282.a n : ℤ) = A325233 (n + 1)

end A325233

/-! ## A325233.P5822302657267567219

`record[A063041(A106529(n+1))]`
-/

namespace A325233.P5822302657267567219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063041 (A106529 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325233.P5822302657267567219

namespace A325233

/-- `record[A063041(A106529(n+1))]` -/
def P5822302657267567219.Spec : Prop :=
  ∀ n, P5822302657267567219.a n = A325233 (n + 1)

end A325233

/-! ## A325233.P7137624773968925425

`record[A025480(A106529(2+n))]`
-/

namespace A325233.P7137624773968925425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A106529 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325233.P7137624773968925425

namespace A325233

/-- `record[A025480(A106529(2+n))]` -/
def P7137624773968925425.Spec : Prop :=
  ∀ n, P7137624773968925425.a n = A325233 (n + 1)

end A325233

/-! ## A325233.P12990906119122436162

`record[A289439(A106529(n+2))]`
-/

namespace A325233.P12990906119122436162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289439 (A106529 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325233.P12990906119122436162

namespace A325233

/-- `record[A289439(A106529(n+2))]` -/
def P12990906119122436162.Spec : Prop :=
  ∀ n, P12990906119122436162.a n = A325233 (n + 1)

end A325233

/-! ## A325233.P8033436270468881405

`record[A032742(A106529(n+3))]`
-/

namespace A325233.P8033436270468881405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A106529 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325233.P8033436270468881405

namespace A325233

/-- `record[A032742(A106529(n+3))]` -/
def P8033436270468881405.Spec : Prop :=
  ∀ n, P8033436270468881405.a n = A325233 (n + 1)

end A325233

/-! ## A325233.P8068202899248660544

`record[A260439(A106529(A233583(n+1)))]`
-/

namespace A325233.P8068202899248660544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260439 (A106529 (A233583 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325233.P8068202899248660544

namespace A325233

/-- `record[A260439(A106529(A233583(n+1)))]` -/
def P8068202899248660544.Spec : Prop :=
  ∀ n, P8068202899248660544.a n = A325233 (n + 1)

end A325233

/-! ## A325233.P8777748089553567078

`record[A260439(A106529(A195153(n+3)))]`
-/

namespace A325233.P8777748089553567078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260439 (A106529 (A195153 (n + 3)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325233.P8777748089553567078

namespace A325233

/-- `record[A260439(A106529(A195153(n+3)))]` -/
def P8777748089553567078.Spec : Prop :=
  ∀ n, P8777748089553567078.a n = A325233 (n + 1)

end A325233

/-!
# A325234: Heinz numbers of integer partitions with Dyson rank -1.

The programs for A325234, there is no canonical definition to state claims against.
-/

/-! ## A325234.P7796367719456822158

`∩[A325235(n+1), A340929(n+1)]`
-/

namespace A325234.P7796367719456822158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325234.P7796367719456822158

/-! ## A325234.P17011990549710514862

`∩[A325235(n+1), A340788(n+1)]`
-/

namespace A325234.P17011990549710514862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325234.P17011990549710514862

/-! ## A325234.P4634544783372598754

`∩[A324521(n+1), A325235(n+1)]`
-/

namespace A325234.P4634544783372598754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324521 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325234.P4634544783372598754

/-! ## A325234.P3138026848128359295

`filter[A325235(n+1), A331281(#)]`
-/

namespace A325234.P3138026848128359295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325235 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331281 (f1 j).toNat = 1) n)

end

end A325234.P3138026848128359295

/-! ## A325234.P2227174865394757997

`filter[A325235(n+1), A331282(#)]`
-/

namespace A325234.P2227174865394757997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325235 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331282 (f1 j).toNat = 1) n)

end

end A325234.P2227174865394757997

/-! ## A325234.P13996766942050428047

`eq[A061395(n+1)+1, A001222(n+1)]+1`
-/

namespace A325234.P13996766942050428047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325234.P13996766942050428047

/-! ## A325234.P17059890155727648815

`eq[A325225(n+1)+1, A001222(n+1)]+1`
-/

namespace A325234.P17059890155727648815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325225 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325234.P17059890155727648815

/-! ## A325234.P16538591064415498132

`eq[1, -A257541(n+2)]+2`
-/

namespace A325234.P16538591064415498132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A257541 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A325234.P16538591064415498132

/-! ## A325234.P5020456260292330192

`A171463(eq[1, A257541(n+2)+2])`
-/

namespace A325234.P5020456260292330192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257541 (n + 2) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171463 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325234.P5020456260292330192

/-! ## A325234.P9566564504641353287

`eq[A257541(n+2), A260196(n)]+2`
-/

namespace A325234.P9566564504641353287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257541 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A325234.P9566564504641353287

/-!
# A325235: Heinz numbers of integer partitions with Dyson rank 1 or -1.

The programs for A325235, there is no canonical definition to state claims against.
-/

/-! ## A325235.P14628526853117847875

`∪[A325233(n+1), A325234(n+1)]`
-/

namespace A325235.P14628526853117847875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325234 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325235.P14628526853117847875

/-! ## A325235.P10843958053909989087

`eq[A263297(n+2), A325225(n+2)+1]+2`
-/

namespace A325235.P10843958053909989087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263297 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325225 (n + 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A325235.P10843958053909989087

/-! ## A325235.P16076878023253730471

`eq[1, abs(A257541(n+2))]+2`
-/

namespace A325235.P16076878023253730471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A257541 (n + 2)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A325235.P16076878023253730471

/-! ## A325235.P10437335065953216327

`eq[1, A257541(round(acot(n)+n))²]`
-/

namespace A325235.P10437335065953216327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257541 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325235.P10437335065953216327

/-!
# A325236: Squarefree k such that phi(k)/k - 1/2 is positive and minimal for k with gpf(k) = prime(n).

The programs for A325236, there is no canonical definition to state claims against.
-/

/-! ## A325236.P18372440153279086882

`A344085(A354540(n+1))`
-/

namespace A325236.P18372440153279086882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344085 (A354540 (n + 1)).toNat

end

end A325236.P18372440153279086882

/-! ## A325236.P5039335614272685646

`A227608(∑[n²]+n)`
-/

namespace A325236.P5039335614272685646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227608 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A325236.P5039335614272685646

/-!
# A325237: Squarefree k such that 1/2 - phi(k)/k is positive and minimal for k with gpf(k) = prime(n).

The programs for A325237, there is no canonical definition to state claims against.
-/

/-! ## A325237.P15573928095126102976

`filter[A345316(n+1), A228710(#)]`
-/

namespace A325237.P15573928095126102976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345316 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A228710 (f1 j).toNat = 1) n)

end

end A325237.P15573928095126102976

/-!
# A325238: First positive integer with each omega-sequence.

The programs for A325238, there is no canonical definition to state claims against.
-/

/-! ## A325238.P11073845448025010052

`A025487(record[A008612(A282864(n))])`
-/

namespace A325238.P11073845448025010052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (A282864 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A325238.P11073845448025010052

/-! ## A325238.P1525227682631244936

`∪[A363814(3+A001147(3*n)), A070175(n)]`
-/

namespace A325238.P1525227682631244936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (3 + A001147 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070175 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325238.P1525227682631244936

/-! ## A325238.P14854174799181651788

`∪[A363814(2+2^A399996(n+1)), A070175(n)]`
-/

namespace A325238.P14854174799181651788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (SequenceMachineLib.roundAway (2 + (2 : ℚ) ^ (A399996 (n + 1) : ℤ))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070175 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325238.P14854174799181651788

/-!
# A325239: Irregular triangle read by rows where row 1 is {1} and row n > 1 is the sequence starting with n and repeatedly applying A181819 until 2 is reached.

The programs for A325239, there is no canonical definition to state claims against.
-/

/-! ## A325239.P17480185697154319074

`A057427(A355089(n))*A375513(n+1)`
-/

namespace A325239.P17480185697154319074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A355089 n).toNat * A375513 (n + 1)

end

end A325239.P17480185697154319074

/-! ## A325239.P17861356766024927115

`A375513(n+1)/A375491(A286863(n))`
-/

namespace A325239.P17861356766024927115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A375513 (n + 1) : ℚ) / (A375491 (A286863 n).toNat : ℚ)

end

end A325239.P17861356766024927115

/-! ## A325239.P16454173836660609668

`A375513(n+1)%A205281(A331418(n))`
-/

namespace A325239.P16454173836660609668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A375513 (n + 1)) (A205281 (A331418 n).toNat)

end

end A325239.P16454173836660609668

/-! ## A325239.P9271919944738610996

`A375513(n+1)+A375487(A205255(n+1))`
-/

namespace A325239.P9271919944738610996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375513 (n + 1) + A375487 (A205255 (n + 1)).toNat

end

end A325239.P9271919944738610996

/-! ## A325239.P4843216377991694058

`A008835(A069051(n+1))*A375513(n+1)`
-/

namespace A325239.P4843216377991694058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008835 (A069051 (n + 1)).toNat * A375513 (n + 1)

end

end A325239.P4843216377991694058

/-!
# A325240: Numbers whose minimum prime exponent is 2.

The programs for A325240, there is no canonical definition to state claims against.
-/

/-! ## A325240.P11983027865623635793

`∪[A001248(n+1), A387256(n+1)]`
-/

namespace A325240.P11983027865623635793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325240.P11983027865623635793

/-! ## A325240.P14577518630518989689

`∪[A077438(n+1), A387256(n+1)]`
-/

namespace A325240.P14577518630518989689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077438 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325240.P14577518630518989689

/-! ## A325240.P10012296126755996711

`∪[A381314(n+1), A387256(n+1)]`
-/

namespace A325240.P10012296126755996711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381314 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325240.P10012296126755996711

/-! ## A325240.P16380786613211229328

`eq[2, A051904(n+1)]+1`
-/

namespace A325240.P16380786613211229328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325240.P16380786613211229328

/-! ## A325240.P7834849715870463491

`∩[A001694(n+1), A038109(n+1)]`
-/

namespace A325240.P7834849715870463491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325240.P7834849715870463491

/-! ## A325240.P112062586133194150

`∩[A038109(n+1), A376172(n+1)]`
-/

namespace A325240.P112062586133194150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376172 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325240.P112062586133194150

/-! ## A325240.P16936292515536820589

`record[A057521(A038109(n+1))]`
-/

namespace A325240.P16936292515536820589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A038109 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325240.P16936292515536820589

/-! ## A325240.P17591925883107380003

`∩[A038109(n+1), A393924(n+1)]`
-/

namespace A325240.P17591925883107380003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325240.P17591925883107380003

/-! ## A325240.P3591851976764944162

`eq[2, A051904(A028310(n))]`
-/

namespace A325240.P3591851976764944162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325240.P3591851976764944162

/-! ## A325240.P3067067466387543568

`A020725(eq[2, A051904(n+1)])`
-/

namespace A325240.P3067067466387543568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325240.P3067067466387543568

/-! ## A325240.P17840135365935235447

`A065475(eq[2, A051904(n+1)])`
-/

namespace A325240.P17840135365935235447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325240.P17840135365935235447

/-! ## A325240.P11588001405533349612

`eq[2, A051904(A138153(n+1))]`
-/

namespace A325240.P11588001405533349612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (A138153 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325240.P11588001405533349612

/-! ## A325240.P6679557555225162608

`filter[A038109(n+1), A112526(#)]`
-/

namespace A325240.P6679557555225162608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A325240.P6679557555225162608

/-! ## A325240.P15244064095155857412

`filter[A362147(n+1), A112526(#)]`
-/

namespace A325240.P15244064095155857412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A325240.P15244064095155857412

/-! ## A325240.P13488374377250190246

`eq[2, A071178(A089247(n+1))]+1`
-/

namespace A325240.P13488374377250190246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071178 (A089247 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325240.P13488374377250190246

/-! ## A325240.P12958386193127101235

`eq[2, A032741(A304181(n+1))]+1`
-/

namespace A325240.P12958386193127101235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A304181 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325240.P12958386193127101235

/-! ## A325240.P750347304225590371

`∩[A001694(n+1), A362147(n+1)]`
-/

namespace A325240.P750347304225590371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325240.P750347304225590371

/-! ## A325240.P7060343309394933438

`∩[A362147(n+1), A376172(n+1)]`
-/

namespace A325240.P7060343309394933438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376172 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325240.P7060343309394933438

/-!
# A325241: Numbers > 1 whose maximum prime exponent is one greater than their minimum.

The programs for A325241, the canonical program `A325241.P7570542115971715499` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325241 has offset 1).

The definition of A325241 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325241.P7570542115971715499

`eq[1, A062977(n+1)]+1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A325241

/-- `eq[1, A062977(n+1)]+1` -/
def P7570542115971715499.Spec : Prop :=
  ∀ n, (P7570542115971715499.a n : ℤ) = A325241 (n + 1)

theorem P7570542115971715499.correct : P7570542115971715499.Spec := by
  intro n
  simp only [A325241, Nat.add_sub_cancel]

end A325241

/-! ## A325241.P5062765960555913480

`eq[A051903(n+1), A051904(n+1)+1]+1`
-/

namespace A325241.P5062765960555913480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325241.P5062765960555913480

namespace A325241

/-- `eq[A051903(n+1), A051904(n+1)+1]+1` -/
def P5062765960555913480.Spec : Prop :=
  ∀ n, (P5062765960555913480.a n : ℤ) = A325241 (n + 1)

end A325241

/-! ## A325241.P13949565650130654005

`record[A059404(n+1)/A062977(A059404(n+1))]`
-/

namespace A325241.P13949565650130654005
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059404 (n + 1) : ℚ) / (A062977 (A059404 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325241.P13949565650130654005

namespace A325241

/-- `record[A059404(n+1)/A062977(A059404(n+1))]` -/
def P13949565650130654005.Spec : Prop :=
  ∀ n, P13949565650130654005.a n = (A325241 (n + 1) : ℚ)

end A325241

/-! ## A325241.P3734445941436308580

`eq[1, A062977(A028310(n))]`
-/

namespace A325241.P3734445941436308580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062977 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325241.P3734445941436308580

namespace A325241

/-- `eq[1, A062977(A028310(n))]` -/
def P3734445941436308580.Spec : Prop :=
  ∀ n, (P3734445941436308580.a n : ℤ) = A325241 (n + 1)

end A325241

/-! ## A325241.P6097873178374744727

`A061767(eq[1, A062977(n+1)])`
-/

namespace A325241.P6097873178374744727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062977 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325241.P6097873178374744727

namespace A325241

/-- `A061767(eq[1, A062977(n+1)])` -/
def P6097873178374744727.Spec : Prop :=
  ∀ n, P6097873178374744727.a n = A325241 (n + 1)

end A325241

/-! ## A325241.P2479154141120977840

`A153152(eq[1, A062977(n+1)])`
-/

namespace A325241.P2479154141120977840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062977 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325241.P2479154141120977840

namespace A325241

/-- `A153152(eq[1, A062977(n+1)])` -/
def P2479154141120977840.Spec : Prop :=
  ∀ n, P2479154141120977840.a n = A325241 (n + 1)

end A325241

/-! ## A325241.P3320324995766010970

`A326178(eq[1, A062977(n+1)])`
-/

namespace A325241.P3320324995766010970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062977 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325241.P3320324995766010970

namespace A325241

/-- `A326178(eq[1, A062977(n+1)])` -/
def P3320324995766010970.Spec : Prop :=
  ∀ n, P3320324995766010970.a n = A325241 (n + 1)

end A325241

/-! ## A325241.P12949219385856413396

`filter[A019303(n), A062977(#)]`
-/

namespace A325241.P12949219385856413396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A062977 (f1 j).toNat = 1) n)

end

end A325241.P12949219385856413396

namespace A325241

/-- `filter[A019303(n), A062977(#)]` -/
def P12949219385856413396.Spec : Prop :=
  ∀ n, P12949219385856413396.a n = A325241 (n + 1)

end A325241

/-! ## A325241.P9228126703306035644

`eq[1, A062977(A233583(n+1))]`
-/

namespace A325241.P9228126703306035644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062977 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325241.P9228126703306035644

namespace A325241

/-- `eq[1, A062977(A233583(n+1))]` -/
def P9228126703306035644.Spec : Prop :=
  ∀ n, (P9228126703306035644.a n : ℤ) = A325241 (n + 1)

end A325241

/-!
# A325242: Irregular triangle read by rows with zeros removed where T(n,k) is the number of integer partitions of n with k distinct multiplicities, n > 0.

The programs for A325242, there is no canonical definition to state claims against.
-/

/-! ## A325242.P746468579817302151

`A363130(A077168(n))`
-/

namespace A325242.P746468579817302151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363130 (A077168 n).toNat

end

end A325242.P746468579817302151

/-! ## A325242.P9529736347798482093

`A198194(A000041(A363130(n+1)))`
-/

namespace A325242.P9529736347798482093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198194 (A000041 (A363130 (n + 1)).toNat).toNat

end

end A325242.P9529736347798482093

/-!
# A325243: Number of integer partitions of n with exactly two distinct multiplicities.

The programs for A325243, there is no canonical definition to state claims against.
-/

/-! ## A325243.P685781907003955700

`A342383(A363129(n))`
-/

namespace A325243.P685781907003955700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342383 (A363129 n).toNat

end

end A325243.P685781907003955700

/-! ## A325243.P12534012495731507124

`A326025(n)-A050603(A097683(n+1))`
-/

namespace A325243.P12534012495731507124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326025 n - A050603 (A097683 (n + 1)).toNat

end

end A325243.P12534012495731507124

/-!
# A325245: Number of integer partitions of n with adjusted frequency depth 3.

The programs for A325245, there is no canonical definition to state claims against.
-/

/-! ## A325245.P11766728045180704819

`∑{d}[n, A111133(#)]`
-/

namespace A325245.P11766728045180704819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A111133 d

end

end A325245.P11766728045180704819

/-! ## A325245.P17495474016383799671

`∑{d}[n, A000009(#)-1]`
-/

namespace A325245.P17495474016383799671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000009 d - 1)

end

end A325245.P17495474016383799671

/-! ## A325245.P18273321483681955308

`∑{d}[n, A052839(#)-2]`
-/

namespace A325245.P18273321483681955308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A052839 d - 2)

end

end A325245.P18273321483681955308

/-! ## A325245.P12538685166282302942

`∑{d}[n, abs(A081360(#))-1]`
-/

namespace A325245.P12538685166282302942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (|A081360 d| - 1)

end

end A325245.P12538685166282302942

/-! ## A325245.P4401898419058266698

`∑{d}[n, A035457(2*#)-1]`
-/

namespace A325245.P4401898419058266698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A035457 (2 * d) - 1)

end

end A325245.P4401898419058266698

/-! ## A325245.P3607205047223810954

`∑{d}[n, A318286(A000040(#))-1]`
-/

namespace A325245.P3607205047223810954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A318286 (A000040 d).toNat - 1)

end

end A325245.P3607205047223810954

/-! ## A325245.P10150173807947311762

`∑{d}[n, A054242(A000217(#))-1]`
-/

namespace A325245.P10150173807947311762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A054242 (A000217 d).toNat - 1)

end

end A325245.P10150173807947311762

/-! ## A325245.P17162613639154808338

`∑{d}[n, A015716(2*#²)]`
-/

namespace A325245.P17162613639154808338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A015716 (2 * d ^ 2)

end

end A325245.P17162613639154808338

/-!
# A325246: Number of integer partitions of n with adjusted frequency depth equal to their length.

The programs for A325246, the canonical program `A325246.P9924413167267390146` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325246 has offset 0).

The definition of A325246 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A325246.P9924413167267390146

`ogf((1+x^2-2x^3-2x^5+2x^6+3x^8+x^9+4x^10-2x^11+x^12-2x^13)/(1-x-x^3+x^6+x^7-x^10-x^12+x^13))`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A325246

/-- `ogf((1+x^2-2x^3-2x^5+2x^6+3x^8+x^9+4x^10-2x^11+x^12-2x^13)/(1-x-x^3+x^6+x^7-x^10-x^12+x^13))` -/
def P9924413167267390146.Spec : Prop :=
  ∀ n, P9924413167267390146.a n = A325246 n

theorem P9924413167267390146.correct : P9924413167267390146.Spec := by
  intro n
  simp only [A325246]

end A325246

/-!
# A325248: Heinz number of the omega-sequence of n.

The programs for A325248, there is no canonical definition to state claims against.
-/

/-! ## A325248.P1959859493486780119

`A327937(A292586(n+1)²*A329607(n+1))`
-/

namespace A325248.P1959859493486780119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327937 (A292586 (n + 1) ^ 2 * A329607 (n + 1)).toNat

end

end A325248.P1959859493486780119

/-! ## A325248.P17579840856108175386

`A276076(A187829(A046523(n+1))-1)`
-/

namespace A325248.P17579840856108175386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276076 (A187829 (A046523 (n + 1)).toNat - 1).toNat

end

end A325248.P17579840856108175386

/-! ## A325248.P15477706923480345575

`A276086(A070824(2^A046523(n+1)))`
-/

namespace A325248.P15477706923480345575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A070824 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A046523 (n + 1) : ℤ))).toNat).toNat

end

end A325248.P15477706923480345575

/-!
# A325249: Sum of the omega-sequence of n.

The programs for A325249, the canonical program `A325249.P11761806847979069252` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325249 has offset 1).

The definition of A325249 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1679 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325249.P4037877257234786462

`A056239(A325248(n+1))`
-/

namespace A325249.P4037877257234786462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A325248 (n + 1)).toNat

end

end A325249.P4037877257234786462

namespace A325249

/-- `A056239(A325248(n+1))` -/
def P4037877257234786462.Spec : Prop :=
  ∀ n, P4037877257234786462.a n = A325249 (n + 1)

end A325249

/-! ## A325249.P11761806847979069252

`A056239(A320118(n+1))-A159075(n)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A325249

/-- `A056239(A320118(n+1))-A159075(n)` -/
def P11761806847979069252.Spec : Prop :=
  ∀ n, P11761806847979069252.a n = A325249 (n + 1)

theorem P11761806847979069252.correct : P11761806847979069252.Spec := by
  intro n
  simp only [A325249, Nat.add_sub_cancel]

end A325249

/-! ## A325249.P10102628231468794506

`A056239(A320118(n+1))^A105812(n)²`
-/

namespace A325249.P10102628231468794506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056239 (A320118 (n + 1)).toNat : ℚ) ^ (A105812 n ^ 2 : ℤ)

end

end A325249.P10102628231468794506

namespace A325249

/-- `A056239(A320118(n+1))^A105812(n)²` -/
def P10102628231468794506.Spec : Prop :=
  ∀ n, P10102628231468794506.a n = (A325249 (n + 1) : ℚ)

end A325249

/-! ## A325249.P15922935692520017266

`A252736(A320118(n+1))+A001222(n+1)`
-/

namespace A325249.P15922935692520017266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (A320118 (n + 1)).toNat + A001222 (n + 1)

end

end A325249.P15922935692520017266

namespace A325249

/-- `A252736(A320118(n+1))+A001222(n+1)` -/
def P15922935692520017266.Spec : Prop :=
  ∀ n, P15922935692520017266.a n = A325249 (n + 1)

end A325249

/-! ## A325249.P12837083519614499490

`∑{e}[A325760(n+1), #]`
-/

namespace A325249.P12837083519614499490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325760 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A325249.P12837083519614499490

namespace A325249

/-- `∑{e}[A325760(n+1), #]` -/
def P12837083519614499490.Spec : Prop :=
  ∀ n, (P12837083519614499490.a n : ℤ) = A325249 (n + 1)

end A325249

/-! ## A325249.P11845993882968439067

`∑{e}[(n+1)*a(A181819(n+1)-1-A010051(n+1)), #]` with `a(0)=1`
-/

namespace A325249.P11845993882968439067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  (n + 1) * f1 (A181819 (n + 1) - 1 - A010051 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A325249.P11845993882968439067

namespace A325249

/-- `∑{e}[(n+1)*a(A181819(n+1)-1-A010051(n+1)), #]` -/
def P11845993882968439067.Spec : Prop :=
  ∀ n, (P11845993882968439067.a n : ℤ) = A325249 (n + 1)

end A325249

/-! ## A325249.P15709665451022635345

`A001222(A325760(n+1))`
-/

namespace A325249.P15709665451022635345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A325760 (n + 1)).toNat

end

end A325249.P15709665451022635345

namespace A325249

/-- `A001222(A325760(n+1))` -/
def P15709665451022635345.Spec : Prop :=
  ∀ n, P15709665451022635345.a n = A325249 (n + 1)

end A325249

/-! ## A325249.P9791014943838488524

`A238845(A001222(n+1)*A320118(n+1))`
-/

namespace A325249.P9791014943838488524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238845 (A001222 (n + 1) * A320118 (n + 1)).toNat

end

end A325249.P9791014943838488524

namespace A325249

/-- `A238845(A001222(n+1)*A320118(n+1))` -/
def P9791014943838488524.Spec : Prop :=
  ∀ n, P9791014943838488524.a n = A325249 (n + 1)

end A325249

/-!
# A325250: Number of integer partitions of n whose omega-sequence is strict (no repeated parts).

The programs for A325250, there is no canonical definition to state claims against.
-/

/-! ## A325250.P5853752226102229413

`A000041(n)-A325285(n)`
-/

namespace A325250.P5853752226102229413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A325285 n

end

end A325250.P5853752226102229413

/-! ## A325250.P13370537522507123974

`sqrt(A001255(n))-A325285(n)`
-/

namespace A325250.P13370537522507123974
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A325285 n : ℝ)

end

end A325250.P13370537522507123974

/-! ## A325250.P17546111884610049614

`∑[A002865(n)]-A325285(n)`
-/

namespace A325250.P17546111884610049614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A325285 n

end

end A325250.P17546111884610049614

/-! ## A325250.P6287677908893207195

`A035444(4*n)-A325285(n)`
-/

namespace A325250.P6287677908893207195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 (4 * n) - A325285 n

end

end A325250.P6287677908893207195

/-!
# A325251: Numbers whose omega-sequence covers an initial interval of positive integers.

The programs for A325251, the canonical program `A325251.P2299470443282320552` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325251 has offset 1).

The definition of A325251 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325251.P2299470443282320552

`comp[A325261(n+1)-1]+1`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A325251

/-- `comp[A325261(n+1)-1]+1` -/
def P2299470443282320552.Spec : Prop :=
  ∀ n, (P2299470443282320552.a n : ℤ) = A325251 (n + 1)

theorem P2299470443282320552.correct : P2299470443282320552.Spec := by
  intro n
  simp only [A325251, Nat.add_sub_cancel]

end A325251

/-! ## A325251.P9722738420105239203

`eq[0, 12%A181819(n+1)]+1`
-/

namespace A325251.P9722738420105239203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 12 (A181819 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325251.P9722738420105239203

namespace A325251

/-- `eq[0, 12%A181819(n+1)]+1` -/
def P9722738420105239203.Spec : Prop :=
  ∀ n, (P9722738420105239203.a n : ℤ) = A325251 (n + 1)

end A325251

/-! ## A325251.P7572790124325300670

`eq[A050320(n+1), A335451(n+1)]+1`
-/

namespace A325251.P7572790124325300670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050320 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335451 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325251.P7572790124325300670

namespace A325251

/-- `eq[A050320(n+1), A335451(n+1)]+1` -/
def P7572790124325300670.Spec : Prop :=
  ∀ n, (P7572790124325300670.a n : ℤ) = A325251 (n + 1)

end A325251

/-! ## A325251.P9346767678805945909

`eq[A003418(A349326(n+1)), A050320(n+1)]+1`
-/

namespace A325251.P9346767678805945909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (A349326 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050320 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325251.P9346767678805945909

namespace A325251

/-- `eq[A003418(A349326(n+1)), A050320(n+1)]+1` -/
def P9346767678805945909.Spec : Prop :=
  ∀ n, (P9346767678805945909.a n : ℤ) = A325251 (n + 1)

end A325251

/-! ## A325251.P9145917196977039043

`eq[1, A151785(A326975(n+1))]+1`
-/

namespace A325251.P9145917196977039043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151785 (A326975 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325251.P9145917196977039043

namespace A325251

/-- `eq[1, A151785(A326975(n+1))]+1` -/
def P9145917196977039043.Spec : Prop :=
  ∀ n, (P9145917196977039043.a n : ℤ) = A325251 (n + 1)

end A325251

/-! ## A325251.P6153914422162143417

`eq[1, A076649(A326975(1+n)+1)]+1`
-/

namespace A325251.P6153914422162143417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076649 (A326975 (1 + n) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325251.P6153914422162143417

namespace A325251

/-- `eq[1, A076649(A326975(1+n)+1)]+1` -/
def P6153914422162143417.Spec : Prop :=
  ∀ n, (P6153914422162143417.a n : ℤ) = A325251 (n + 1)

end A325251

/-!
# A325252: Number of integer partitions of n with frequency depth floor(sqrt(n)).

The programs for A325252, there is no canonical definition to state claims against.
-/

/-! ## A325252.P8977715068050736696

`A325280(∑[n]+floor(sqrt(n)))`
-/

namespace A325252.P8977715068050736696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325280 (∑ j ∈ Finset.range (n + 1), f1 j + Nat.sqrt n)

end

end A325252.P8977715068050736696

/-!
# A325255: 3-smooth numbers k such that k+1 and (k+2)/2 are prime.

The programs for A325255, there is no canonical definition to state claims against.
-/

/-! ## A325255.P11320064728796540864

`∩[A003586(n+1), A089965(n+1)]`
-/

namespace A325255.P11320064728796540864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325255.P11320064728796540864

/-! ## A325255.P9684872951961416875

`∩[A007694(n+1), A089965(n+1)]`
-/

namespace A325255.P9684872951961416875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325255.P9684872951961416875

/-! ## A325255.P3070179194859164887

`∩[A057919(n+1), A089965(n+1)]`
-/

namespace A325255.P3070179194859164887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325255.P3070179194859164887

/-! ## A325255.P6730793866235495431

`∩[A089965(n+1), A257997(n+1)]`
-/

namespace A325255.P6730793866235495431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089965 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257997 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325255.P6730793866235495431

/-! ## A325255.P12024532339207308244

`∩[A089965(n+1), A258023(n+1)]`
-/

namespace A325255.P12024532339207308244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089965 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325255.P12024532339207308244

/-!
# A325256: Number of normal multisets of size n whose adjusted frequency depth is the maximum for multisets of that size.

The programs for A325256, there is no canonical definition to state claims against.
-/

/-! ## A325256.P16685440242508899210

`A282014(A127624(2*n+5)%A283388(n))`
-/

namespace A325256.P16685440242508899210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282014 (Int.tmod (A127624 (2 * n + 5)) (A283388 n)).toNat

end

end A325256.P16685440242508899210

/-!
# A325258: a(1) = 1; otherwise, first differences of Levine's sequence A011784.

The programs for A325258, there is no canonical definition to state claims against.
-/

/-! ## A325258.P6323065754073280661

`char[1]+Δ[A011784(n+1)]`
-/

namespace A325258.P6323065754073280661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011784 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A325258.P6323065754073280661

/-! ## A325258.P6472231215310062388

`Δ[A157928(n)+A011784(n+1)]`
-/

namespace A325258.P6472231215310062388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n + A011784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A325258.P6472231215310062388

/-! ## A325258.P13035148885274834010

`gcd(Δ[A011784(n+1)], A016411(n))`
-/

namespace A325258.P13035148885274834010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011784 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A016411 n)

end

end A325258.P13035148885274834010

/-! ## A325258.P8404780445492232625

`or(Δ[A011784(n+1)], A195198(n))`
-/

namespace A325258.P8404780445492232625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A195198 n)

end

end A325258.P8404780445492232625

/-! ## A325258.P13199979776490798084

`or(Δ[A011784(n+1)], A204843(n))`
-/

namespace A325258.P13199979776490798084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A204843 n)

end

end A325258.P13199979776490798084

/-!
# A325259: Numbers with one fewer distinct prime exponents than distinct prime factors.

The programs for A325259, the canonical program `A325259.P15221445643570552002` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325259 has offset 1).

The definition of A325259 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4369 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325259.P15221445643570552002

`eq[2, A353507(1+n)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A325259

/-- `eq[2, A353507(1+n)]+1` -/
def P15221445643570552002.Spec : Prop :=
  ∀ n, (P15221445643570552002.a n : ℤ) = A325259 (n + 1)

theorem P15221445643570552002.correct : P15221445643570552002.Spec := by
  intro n
  simp only [A325259, Nat.add_sub_cancel]

end A325259

/-! ## A325259.P4789500934113564481

`lt[-a(A353507(n)), 0]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A325259.P4789500934113564481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  -f1 (A353507 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A325259.P4789500934113564481

namespace A325259

/-- `lt[-a(A353507(n)), 0]` -/
def P4789500934113564481.Spec : Prop :=
  ∀ n, (P4789500934113564481.a n : ℤ) = A325259 (n + 1)

end A325259

/-! ## A325259.P8700988441713952989

`∩[A320911(n+1), A345945(n+1)]`
-/

namespace A325259.P8700988441713952989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325259.P8700988441713952989

namespace A325259

/-- `∩[A320911(n+1), A345945(n+1)]` -/
def P8700988441713952989.Spec : Prop :=
  ∀ n, (P8700988441713952989.a n : ℤ) = A325259 (n + 1)

end A325259

/-! ## A325259.P4392301729789176376

`∩[A345945(n+1), A371781(n+1)]`
-/

namespace A325259.P4392301729789176376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371781 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325259.P4392301729789176376

namespace A325259

/-- `∩[A345945(n+1), A371781(n+1)]` -/
def P4392301729789176376.Spec : Prop :=
  ∀ n, (P4392301729789176376.a n : ℤ) = A325259 (n + 1)

end A325259

/-! ## A325259.P8026056084119343857

`∩[A320911(n+1), A362980(n+1)]`
-/

namespace A325259.P8026056084119343857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325259.P8026056084119343857

namespace A325259

/-- `∩[A320911(n+1), A362980(n+1)]` -/
def P8026056084119343857.Spec : Prop :=
  ∀ n, (P8026056084119343857.a n : ℤ) = A325259 (n + 1)

end A325259

/-!
# A325260: Number of integer partitions of n whose omega-sequence covers an initial interval of positive integers.

The programs for A325260, the canonical program `A325260.P13011178329351078032` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325260 has offset 0).

The definition of A325260 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9997 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325260.P13257004683372064595

`ogf((1+x+x^2+x^5-x^6+x^7+x^8+x^9)/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))`
-/

namespace A325260.P13257004683372064595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 0, 0, 1, -1, 1, 1, 1] [1, 0, -1, -1, -1, 1, 1, 1, 0, -1] n

end

end A325260.P13257004683372064595

namespace A325260

/-- `ogf((1+x+x^2+x^5-x^6+x^7+x^8+x^9)/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))` -/
def P13257004683372064595.Spec : Prop :=
  ∀ n, P13257004683372064595.a n = A325260 n

end A325260

/-! ## A325260.P16842603599767551171

`A127002(n+4)+A040001(n)`
-/

namespace A325260.P16842603599767551171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127002 (n + 4) + A040001 n

end

end A325260.P16842603599767551171

namespace A325260

/-- `A127002(n+4)+A040001(n)` -/
def P16842603599767551171.Spec : Prop :=
  ∀ n, P16842603599767551171.a n = A325260 n

end A325260

/-! ## A325260.P13011178329351078032

`A127002(n+4)+Δ[A267528(n+1)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A325260

/-- `A127002(n+4)+Δ[A267528(n+1)]` -/
def P13011178329351078032.Spec : Prop :=
  ∀ n, P13011178329351078032.a n = A325260 n

theorem P13011178329351078032.correct : P13011178329351078032.Spec := by
  intro n
  simp only [A325260]

end A325260

/-! ## A325260.P4049325766650196427

`A237271(A020639(n+1))+A127002(n+4)`
-/

namespace A325260.P4049325766650196427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (A020639 (n + 1)).toNat + A127002 (n + 4)

end

end A325260.P4049325766650196427

namespace A325260

/-- `A237271(A020639(n+1))+A127002(n+4)` -/
def P4049325766650196427.Spec : Prop :=
  ∀ n, P4049325766650196427.a n = A325260 n

end A325260

/-! ## A325260.P11182129192147916534

`A000041(n)-A325262(n)`
-/

namespace A325260.P11182129192147916534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A325262 n

end

end A325260.P11182129192147916534

namespace A325260

/-- `A000041(n)-A325262(n)` -/
def P11182129192147916534.Spec : Prop :=
  ∀ n, P11182129192147916534.a n = A325260 n

end A325260

/-!
# A325261: Numbers whose omega-sequence does not cover an initial interval of positive integers.

The programs for A325261, the canonical program `A325261.P6889402315593118297` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325261 has offset 1).

The definition of A325261 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4447 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325261.P6889402315593118297

`lt[15, lcm(6, A181819(n+1))]+1`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A325261

/-- `lt[15, lcm(6, A181819(n+1))]+1` -/
def P6889402315593118297.Spec : Prop :=
  ∀ n, (P6889402315593118297.a n : ℤ) = A325261 (n + 1)

theorem P6889402315593118297.correct : P6889402315593118297.Spec := by
  intro n
  simp only [A325261, Nat.add_sub_cancel]

end A325261

/-! ## A325261.P4529776503444545441

`lt[2, A153452(A301830(1+n))]+1`
-/

namespace A325261.P4529776503444545441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153452 (A301830 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A325261.P4529776503444545441

namespace A325261

/-- `lt[2, A153452(A301830(1+n))]+1` -/
def P4529776503444545441.Spec : Prop :=
  ∀ n, (P4529776503444545441.a n : ℤ) = A325261 (n + 1)

end A325261

/-! ## A325261.P17690465912230593724

`∪[A048108(n+1), A336568(n+1)]`
-/

namespace A325261.P17690465912230593724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048108 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336568 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325261.P17690465912230593724

namespace A325261

/-- `∪[A048108(n+1), A336568(n+1)]` -/
def P17690465912230593724.Spec : Prop :=
  ∀ n, (P17690465912230593724.a n : ℤ) = A325261 (n + 1)

end A325261

/-! ## A325261.P627387666662733406

`eq[0, A015044(A160086(n))]`
-/

namespace A325261.P627387666662733406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015044 (A160086 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325261.P627387666662733406

namespace A325261

/-- `eq[0, A015044(A160086(n))]` -/
def P627387666662733406.Spec : Prop :=
  ∀ n, (P627387666662733406.a n : ℤ) = A325261 (n + 1)

end A325261

/-! ## A325261.P14955484649327594131

`filter[A111689(2*(n+1)), A190938(#)]`
-/

namespace A325261.P14955484649327594131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111689 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A190938 (f1 j).toNat = 1) n)

end

end A325261.P14955484649327594131

namespace A325261

/-- `filter[A111689(2*(n+1)), A190938(#)]` -/
def P14955484649327594131.Spec : Prop :=
  ∀ n, P14955484649327594131.a n = A325261 (n + 1)

end A325261

/-!
# A325262: Number of integer partitions of n whose omega-sequence does not cover an initial interval of positive integers.

The programs for A325262, there is no canonical definition to state claims against.
-/

/-! ## A325262.P5903935992720787959

`A000041(n)-A325260(n)`
-/

namespace A325262.P5903935992720787959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A325260 n

end

end A325262.P5903935992720787959

/-! ## A325262.P12625724011095151688

`sqrt(A001255(n))-A325260(n)`
-/

namespace A325262.P12625724011095151688
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A325260 n : ℝ)

end

end A325262.P12625724011095151688

/-! ## A325262.P16238678289350189324

`∑[A002865(n)]-A325260(n)`
-/

namespace A325262.P16238678289350189324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A325260 n

end

end A325262.P16238678289350189324

/-! ## A325262.P1257969472018048605

`A100824(2*n)-A325260(n)`
-/

namespace A325262.P1257969472018048605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100824 (2 * n) - A325260 n

end

end A325262.P1257969472018048605

/-!
# A325263: Number of subsets of {1..n} containing n such that no two elements have the same sorted prime signature.

The programs for A325263, there is no canonical definition to state claims against.
-/

/-! ## A325263.P2767277175015746112

`A326438(n+1)/(1+A064839(n+1))`
-/

namespace A325263.P2767277175015746112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326438 (n + 1) : ℚ) / (1 + A064839 (n + 1) : ℚ)

end

end A325263.P2767277175015746112

/-! ## A325263.P13351512788089134816

`A326438(n)/A064839(n+1)`
-/

namespace A325263.P13351512788089134816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326438 n : ℚ) / (A064839 (n + 1) : ℚ)

end

end A325263.P13351512788089134816

/-! ## A325263.P15055515113374914961

`Δ[A326438(n)]`
-/

namespace A325263.P15055515113374914961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326438 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A325263.P15055515113374914961

/-! ## A325263.P7380636762655277367

`A326438(1+n)-A326438(n)`
-/

namespace A325263.P7380636762655277367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326438 (1 + n) - A326438 n

end

end A325263.P7380636762655277367

/-! ## A325263.P1584497340255292367

`A325365(n+1)/A326439(n+1)*A326438(n)`
-/

namespace A325263.P1584497340255292367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325365 (n + 1) : ℚ) / (A326439 (n + 1) : ℚ) * (A326438 n : ℚ)

end

end A325263.P1584497340255292367

/-!
# A325264: Numbers whose omega-sequence sums to 7.

The programs for A325264, the canonical program `A325264.P2819890744546680860` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325264 has offset 1).

The definition of A325264 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325264.P2819890744546680860

`∪[A007304(n+1), A272190(n+1)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A325264

/-- `∪[A007304(n+1), A272190(n+1)]` -/
def P2819890744546680860.Spec : Prop :=
  ∀ n, (P2819890744546680860.a n : ℤ) = A325264 (n + 1)

theorem P2819890744546680860.correct : P2819890744546680860.Spec := by
  intro n
  simp only [A325264, Nat.add_sub_cancel]

end A325264

/-! ## A325264.P9333477467918574660

`eq[3, A283530(A328706(n+1))]+1`
-/

namespace A325264.P9333477467918574660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283530 (A328706 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325264.P9333477467918574660

namespace A325264

/-- `eq[3, A283530(A328706(n+1))]+1` -/
def P9333477467918574660.Spec : Prop :=
  ∀ n, (P9333477467918574660.a n : ℤ) = A325264 (n + 1)

end A325264

/-! ## A325264.P14446968196894519433

`eq[A032741(n), A136004(A074206(n))]`
-/

namespace A325264.P14446968196894519433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136004 (A074206 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A325264.P14446968196894519433

namespace A325264

/-- `eq[A032741(n), A136004(A074206(n))]` -/
def P14446968196894519433.Spec : Prop :=
  ∀ n, (P14446968196894519433.a n : ℤ) = A325264 (n + 1)

end A325264

/-! ## A325264.P15937662986413474054

`eq[1, A306488(A074206(n))]`
-/

namespace A325264.P15937662986413474054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306488 (A074206 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325264.P15937662986413474054

namespace A325264

/-- `eq[1, A306488(A074206(n))]` -/
def P15937662986413474054.Spec : Prop :=
  ∀ n, (P15937662986413474054.a n : ℤ) = A325264 (n + 1)

end A325264

/-! ## A325264.P10105781152516263413

`filter[A158340(n+1), A383576(#)]`
-/

namespace A325264.P10105781152516263413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158340 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A383576 (f1 j).toNat = 1) n)

end

end A325264.P10105781152516263413

namespace A325264

/-- `filter[A158340(n+1), A383576(#)]` -/
def P10105781152516263413.Spec : Prop :=
  ∀ n, P10105781152516263413.a n = A325264 (n + 1)

end A325264

/-!
# A325265: Numbers with sum of omega-sequence > 4.

The programs for A325265, the canonical program `A325265.P6579655617757277083` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325265 has offset 1).

The definition of A325265 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325265.P6579655617757277083

`∪[A024619(n+1), A033987(n+1)]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A325265

/-- `∪[A024619(n+1), A033987(n+1)]` -/
def P6579655617757277083.Spec : Prop :=
  ∀ n, (P6579655617757277083.a n : ℤ) = A325265 (n + 1)

theorem P6579655617757277083.correct : P6579655617757277083.Spec := by
  intro n
  simp only [A325265, Nat.add_sub_cancel]

end A325265

/-! ## A325265.P8280987947696005604

`∪[A006881(n+1), A058080(n+1)]`
-/

namespace A325265.P8280987947696005604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325265.P8280987947696005604

namespace A325265

/-- `∪[A006881(n+1), A058080(n+1)]` -/
def P8280987947696005604.Spec : Prop :=
  ∀ n, (P8280987947696005604.a n : ℤ) = A325265 (n + 1)

end A325265

/-! ## A325265.P9041367053135781873

`∪[A007774(n+1), A058080(n+1)]`
-/

namespace A325265.P9041367053135781873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A325265.P9041367053135781873

namespace A325265

/-- `∪[A007774(n+1), A058080(n+1)]` -/
def P9041367053135781873.Spec : Prop :=
  ∀ n, (P9041367053135781873.a n : ℤ) = A325265 (n + 1)

end A325265

/-! ## A325265.P6482918651017584326

`lt[10, A048785(n)]`
-/

namespace A325265.P6482918651017584326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A325265.P6482918651017584326

namespace A325265

/-- `lt[10, A048785(n)]` -/
def P6482918651017584326.Spec : Prop :=
  ∀ n, (P6482918651017584326.a n : ℤ) = A325265 (n + 1)

end A325265

/-! ## A325265.P10549157693212963323

`lt[5, ∑{e}[n, #+2]]`
-/

namespace A325265.P10549157693212963323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A325265.P10549157693212963323

namespace A325265

/-- `lt[5, ∑{e}[n, #+2]]` -/
def P10549157693212963323.Spec : Prop :=
  ∀ n, (P10549157693212963323.a n : ℤ) = A325265 (n + 1)

end A325265

/-! ## A325265.P3209525685994080115

`lt[5, ∏{e}[n, #+2]]`
-/

namespace A325265.P3209525685994080115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A325265.P3209525685994080115

namespace A325265

/-- `lt[5, ∏{e}[n, #+2]]` -/
def P3209525685994080115.Spec : Prop :=
  ∀ n, (P3209525685994080115.a n : ℤ) = A325265 (n + 1)

end A325265

/-! ## A325265.P8897638123293940893

`lt[3, ∑{d}[n, A001221(#)]]`
-/

namespace A325265.P8897638123293940893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), A001221 d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A325265.P8897638123293940893

namespace A325265

/-- `lt[3, ∑{d}[n, A001221(#)]]` -/
def P8897638123293940893.Spec : Prop :=
  ∀ n, (P8897638123293940893.a n : ℤ) = A325265 (n + 1)

end A325265

/-! ## A325265.P12207781018017332027

`lt[1, A087188(A074206(n))]`
-/

namespace A325265.P12207781018017332027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087188 (A074206 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A325265.P12207781018017332027

namespace A325265

/-- `lt[1, A087188(A074206(n))]` -/
def P12207781018017332027.Spec : Prop :=
  ∀ n, (P12207781018017332027.a n : ℤ) = A325265 (n + 1)

end A325265

/-! ## A325265.P16460893519210713231

`lt[7, A000005(n^ceil(atan(n)))]`
-/

namespace A325265.P16460893519210713231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌈Real.arctan (n : ℝ)⌉ : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A325265.P16460893519210713231

namespace A325265

/-- `lt[7, A000005(n^ceil(atan(n)))]` -/
def P16460893519210713231.Spec : Prop :=
  ∀ n, (P16460893519210713231.a n : ℤ) = A325265 (n + 1)

end A325265

/-! ## A325265.P9697705624961839746

`lt[7, A000005((n+1)²)]+1`
-/

namespace A325265.P9697705624961839746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((n + 1) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A325265.P9697705624961839746

namespace A325265

/-- `lt[7, A000005((n+1)²)]+1` -/
def P9697705624961839746.Spec : Prop :=
  ∀ n, (P9697705624961839746.a n : ℤ) = A325265 (n + 1)

end A325265

/-!
# A325266: Numbers whose adjusted frequency depth equals their number of prime factors counted with multiplicity.

The programs for A325266, the canonical program `A325266.P1438214084218675383` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325266 has offset 1).

The definition of A325266 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325266.P1438214084218675383

`eq[A001222(1+n), A323014(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A325266

/-- `eq[A001222(1+n), A323014(n+1)]+1` -/
def P1438214084218675383.Spec : Prop :=
  ∀ n, (P1438214084218675383.a n : ℤ) = A325266 (n + 1)

theorem P1438214084218675383.correct : P1438214084218675383.Spec := by
  intro n
  simp only [A325266, Nat.add_sub_cancel]

end A325266

/-! ## A325266.P11172708789518316774

`eq[A318473(n+1), A323014(n+1)]+1`
-/

namespace A325266.P11172708789518316774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325266.P11172708789518316774

namespace A325266

/-- `eq[A318473(n+1), A323014(n+1)]+1` -/
def P11172708789518316774.Spec : Prop :=
  ∀ n, (P11172708789518316774.a n : ℤ) = A325266 (n + 1)

end A325266

/-! ## A325266.P13729736864920368195

`eq[A252736(1+n), A304455(n+1)]+1`
-/

namespace A325266.P13729736864920368195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304455 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A325266.P13729736864920368195

namespace A325266

/-- `eq[A252736(1+n), A304455(n+1)]+1` -/
def P13729736864920368195.Spec : Prop :=
  ∀ n, (P13729736864920368195.a n : ℤ) = A325266 (n + 1)

end A325266

/-! ## A325266.P17467399490207998160

`eq[1, A027750(A100577(n+1))]+1`
-/

namespace A325266.P17467399490207998160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (A100577 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325266.P17467399490207998160

namespace A325266

/-- `eq[1, A027750(A100577(n+1))]+1` -/
def P17467399490207998160.Spec : Prop :=
  ∀ n, (P17467399490207998160.a n : ℤ) = A325266 (n + 1)

end A325266

/-! ## A325266.P17692646804837034106

`eq[1, A043533(A100577(n+1)+1)]+1`
-/

namespace A325266.P17692646804837034106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043533 (A100577 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325266.P17692646804837034106

namespace A325266

/-- `eq[1, A043533(A100577(n+1)+1)]+1` -/
def P17692646804837034106.Spec : Prop :=
  ∀ n, (P17692646804837034106.a n : ℤ) = A325266 (n + 1)

end A325266

/-! ## A325266.P10014449794441649214

`eq[A112186(A032741(n)), A178334(n)]`
-/

namespace A325266.P10014449794441649214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112186 (A032741 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A325266.P10014449794441649214

namespace A325266

/-- `eq[A112186(A032741(n)), A178334(n)]` -/
def P10014449794441649214.Spec : Prop :=
  ∀ n, (P10014449794441649214.a n : ℤ) = A325266 (n + 1)

end A325266

/-!
# A325267: Number of integer partitions of n with omicron 2.

The programs for A325267, there is no canonical definition to state claims against.
-/

/-! ## A325267.P4217475754017049191

`A325268(∑[char[1]+n]+1)`
-/

namespace A325267.P4217475754017049191
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325268 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A325267.P4217475754017049191

/-! ## A325267.P15141174009232637747

`A325268(∑[n]+2)%A006318(n)`
-/

namespace A325267.P15141174009232637747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325268 (∑ j ∈ Finset.range (n + 1), f1 j + 2)) (A006318 n)

end

end A325267.P15141174009232637747

/-! ## A325267.P8489155989190757560

`A319153(or(n, char[A047814(n)]))`
-/

namespace A325267.P8489155989190757560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047814 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319153 (Nat.lor n (if ∃ j, f1 j = (n : ℤ) then 1 else 0))

end

end A325267.P8489155989190757560

/-!
# A325268: Triangle read by rows where T(n,k) is the number of integer partitions of n with omicron k.

The programs for A325268, there is no canonical definition to state claims against.
-/

/-! ## A325268.P399818804574344968

`A072660(C(A058716(n), A276921(n)))`
-/

namespace A325268.P399818804574344968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072660 (Nat.choose (A058716 n).toNat (A276921 n).toNat)

end

end A325268.P399818804574344968

/-! ## A325268.P11331593628396199685

`A003056(A187080(n)^A073200(n))`
-/

namespace A325268.P11331593628396199685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (SequenceMachineLib.roundAway ((A187080 n : ℚ) ^ (A073200 n : ℤ))).toNat

end

end A325268.P11331593628396199685

/-! ## A325268.P17763294415498983388

`A163352(A187080(n)^A073200(n))`
-/

namespace A325268.P17763294415498983388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163352 (SequenceMachineLib.roundAway ((A187080 n : ℚ) ^ (A073200 n : ℤ))).toNat

end

end A325268.P17763294415498983388

/-! ## A325268.P10459274093011138451

`and(A034254(A208153(n)), A211399(n))`
-/

namespace A325268.P10459274093011138451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A034254 (A208153 n).toNat) (A211399 n)

end

end A325268.P10459274093011138451

/-! ## A325268.P8221976912406047659

`A381490(A211399(n))`
-/

namespace A325268.P8221976912406047659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381490 (A211399 n).toNat

end

end A325268.P8221976912406047659

/-!
# A325269: Number of integer partitions of n with 2 distinct parts or at least 3 parts.

The programs for A325269, there is no canonical definition to state claims against.
-/

/-! ## A325269.P2852418466475086146

`A000041(n)-A040001(n)`
-/

namespace A325269.P2852418466475086146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A040001 n

end

end A325269.P2852418466475086146

/-!
# A325270: Numbers with 1 fewer distinct prime exponents than (not necessarily distinct) prime factors.

The programs for A325270, the canonical program `A325270.P4322425728026655294` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325270 has offset 1).

The definition of A325270 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5187 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325270.P17853374569459852704

`eq[0, A029826(A077462(n))]`
-/

namespace A325270.P17853374569459852704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029826 (A077462 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325270.P17853374569459852704

namespace A325270

/-- `eq[0, A029826(A077462(n))]` -/
def P17853374569459852704.Spec : Prop :=
  ∀ n, (P17853374569459852704.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P4741468955793404495

`filter[A319240(n+1), A340369(#)]`
-/

namespace A325270.P4741468955793404495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319240 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340369 (f1 j).toNat = 1) n)

end

end A325270.P4741468955793404495

namespace A325270

/-- `filter[A319240(n+1), A340369(#)]` -/
def P4741468955793404495.Spec : Prop :=
  ∀ n, P4741468955793404495.a n = A325270 (n + 1)

end A325270

/-! ## A325270.P11142648863426563664

`filter[A331051(n+1), A340369(#)]`
-/

namespace A325270.P11142648863426563664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340369 (f1 j).toNat = 1) n)

end

end A325270.P11142648863426563664

namespace A325270

/-- `filter[A331051(n+1), A340369(#)]` -/
def P11142648863426563664.Spec : Prop :=
  ∀ n, P11142648863426563664.a n = A325270 (n + 1)

end A325270

/-! ## A325270.P8646852768110179080

`∩[A168645(n+1), A319240(n+1)]`
-/

namespace A325270.P8646852768110179080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P8646852768110179080

namespace A325270

/-- `∩[A168645(n+1), A319240(n+1)]` -/
def P8646852768110179080.Spec : Prop :=
  ∀ n, (P8646852768110179080.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P5207905504550053538

`∩[A168645(n+1), A331051(n+1)]`
-/

namespace A325270.P5207905504550053538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P5207905504550053538

namespace A325270

/-- `∩[A168645(n+1), A331051(n+1)]` -/
def P5207905504550053538.Spec : Prop :=
  ∀ n, (P5207905504550053538.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P593601782062777971

`∩[A168645(n+1), A325251(n+1)]`
-/

namespace A325270.P593601782062777971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P593601782062777971

namespace A325270

/-- `∩[A168645(n+1), A325251(n+1)]` -/
def P593601782062777971.Spec : Prop :=
  ∀ n, (P593601782062777971.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P14699478228779787719

`∩[A037144(n+1), A319240(n+1)]`
-/

namespace A325270.P14699478228779787719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P14699478228779787719

namespace A325270

/-- `∩[A037144(n+1), A319240(n+1)]` -/
def P14699478228779787719.Spec : Prop :=
  ∀ n, (P14699478228779787719.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P6151107584873587320

`∩[A037144(n+1), A331051(n+1)]`
-/

namespace A325270.P6151107584873587320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P6151107584873587320

namespace A325270

/-- `∩[A037144(n+1), A331051(n+1)]` -/
def P6151107584873587320.Spec : Prop :=
  ∀ n, (P6151107584873587320.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P4322425728026655294

`filter[A375962(n+1), A340369(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A325270

/-- `filter[A375962(n+1), A340369(#)]` -/
def P4322425728026655294.Spec : Prop :=
  ∀ n, P4322425728026655294.a n = A325270 (n + 1)

theorem P4322425728026655294.correct : P4322425728026655294.Spec := by
  intro n
  simp only [A325270, Nat.add_sub_cancel]

end A325270

/-! ## A325270.P11354924517003057961

`∩[A037144(n+1), A375962(n+1)]`
-/

namespace A325270.P11354924517003057961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P11354924517003057961

namespace A325270

/-- `∩[A037144(n+1), A375962(n+1)]` -/
def P11354924517003057961.Spec : Prop :=
  ∀ n, (P11354924517003057961.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P1162780990263950903

`∩[A063989(n+1), A325251(n+1)]`
-/

namespace A325270.P1162780990263950903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P1162780990263950903

namespace A325270

/-- `∩[A063989(n+1), A325251(n+1)]` -/
def P1162780990263950903.Spec : Prop :=
  ∀ n, (P1162780990263950903.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P10604128193960380560

`∩[A180925(n+1), A319240(n+1)]`
-/

namespace A325270.P10604128193960380560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180925 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P10604128193960380560

namespace A325270

/-- `∩[A180925(n+1), A319240(n+1)]` -/
def P10604128193960380560.Spec : Prop :=
  ∀ n, (P10604128193960380560.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P10611209590545435175

`∩[A166718(n+1), A319240(n+1)]`
-/

namespace A325270.P10611209590545435175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166718 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P10611209590545435175

namespace A325270

/-- `∩[A166718(n+1), A319240(n+1)]` -/
def P10611209590545435175.Spec : Prop :=
  ∀ n, (P10611209590545435175.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P11069180452357733459

`∩[A166718(n+1), A331051(n+1)]`
-/

namespace A325270.P11069180452357733459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166718 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A325270.P11069180452357733459

namespace A325270

/-- `∩[A166718(n+1), A331051(n+1)]` -/
def P11069180452357733459.Spec : Prop :=
  ∀ n, (P11069180452357733459.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P13234588241499533066

`eq[1, 5%A001055(1+n)]+1`
-/

namespace A325270.P13234588241499533066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 5 (A001055 (1 + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325270.P13234588241499533066

namespace A325270

/-- `eq[1, 5%A001055(1+n)]+1` -/
def P13234588241499533066.Spec : Prop :=
  ∀ n, (P13234588241499533066.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P2184468315386205743

`eq[2, A056944(A104725(n))]`
-/

namespace A325270.P2184468315386205743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056944 (A104725 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325270.P2184468315386205743

namespace A325270

/-- `eq[2, A056944(A104725(n))]` -/
def P2184468315386205743.Spec : Prop :=
  ∀ n, (P2184468315386205743.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P16353122686316859022

`eq[1, 7%A166974(n)]`
-/

namespace A325270.P16353122686316859022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 7 (A166974 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325270.P16353122686316859022

namespace A325270

/-- `eq[1, 7%A166974(n)]` -/
def P16353122686316859022.Spec : Prop :=
  ∀ n, (P16353122686316859022.a n : ℤ) = A325270 (n + 1)

end A325270

/-! ## A325270.P6755536646550084942

`eq[1, A066888(A166974(n))]`
-/

namespace A325270.P6755536646550084942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066888 (A166974 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325270.P6755536646550084942

namespace A325270

/-- `eq[1, A066888(A166974(n))]` -/
def P6755536646550084942.Spec : Prop :=
  ∀ n, (P6755536646550084942.a n : ℤ) = A325270 (n + 1)

end A325270

/-!
# A325271: Number of integer partitions of n with frequency depth round(sqrt(n)).

The programs for A325271, there is no canonical definition to state claims against.
-/

/-! ## A325271.P5007620589148901920

`A325280(∑[n]+round(sqrt(n)))`
-/

namespace A325271.P5007620589148901920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325280 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + SequenceMachineLib.roundAway (Real.sqrt (n : ℝ))).toNat

end

end A325271.P5007620589148901920

/-!
# A325272: Adjusted frequency depth of n!.

The programs for A325272, there is no canonical definition to state claims against.
-/

/-! ## A325272.P270682464323019092

`∑{e}[A325275(n+1), #]`
-/

namespace A325272.P270682464323019092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325275 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A325272.P270682464323019092

/-!
# A325273: Prime omicron of n!.

The programs for A325273, there is no canonical definition to state claims against.
-/

/-! ## A325273.P6232755187022986761

`A003016(A004918(n+1)%A061556(n))`
-/

namespace A325273.P6232755187022986761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003016 (Int.tmod (A004918 (n + 1)) (A061556 n)).toNat

end

end A325273.P6232755187022986761

/-! ## A325273.P317275262380111335

`A086454(A082522(n+1))%A082743(n)`
-/

namespace A325273.P317275262380111335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086454 (A082522 (n + 1)).toNat) (A082743 n)

end

end A325273.P317275262380111335

/-! ## A325273.P5267776424926015472

`A003016(A002998(n-char[1]))`
-/

namespace A325273.P5267776424926015472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003016 (A002998 (n - (if ∃ j, f1 j = n then 1 else 0))).toNat

end

end A325273.P5267776424926015472

/-!
# A325275: Heinz number of the omega-sequence of n!.

The programs for A325275, there is no canonical definition to state claims against.
-/

/-! ## A325275.P8194489897996427424

`A325248(n!)`
-/

namespace A325275.P8194489897996427424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325248 (Nat.factorial n)

end

end A325275.P8194489897996427424

/-! ## A325275.P4073880586846441338

`A285328((C(n, 2)+1)*A000142(n))`
-/

namespace A325275.P4073880586846441338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285328 ((Nat.choose n 2 + 1 : ℤ) * A000142 n).toNat

end

end A325275.P4073880586846441338

/-!
# A325276: Irregular triangle read by rows where row n is the omega-sequence of n!.

The programs for A325276, there is no canonical definition to state claims against.
-/

/-! ## A325276.P13495084110772302965

`A177903(A162387(n+1))`
-/

namespace A325276.P13495084110772302965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177903 (A162387 (n + 1)).toNat

end

end A325276.P13495084110772302965

/-! ## A325276.P3814503987022438527

`A065120(A166962(n+5)+1)`
-/

namespace A325276.P3814503987022438527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065120 (A166962 (n + 5) + 1).toNat

end

end A325276.P3814503987022438527

/-! ## A325276.P2393459161344633226

`A379311(A014234(n+1))+A065120(n)`
-/

namespace A325276.P2393459161344633226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379311 (A014234 (n + 1)).toNat + A065120 n

end

end A325276.P2393459161344633226

/-! ## A325276.P12092295101255765770

`A361123(A129519(n))+A239454(n+1)`
-/

namespace A325276.P12092295101255765770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361123 (A129519 n).toNat + A239454 (n + 1)

end

end A325276.P12092295101255765770

/-! ## A325276.P11786173087309376986

`A129143(A129143(A336725(A283833(A127330(n+1)))))`
-/

namespace A325276.P11786173087309376986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129143 (A129143 (A336725 (A283833 (A127330 (n + 1)).toNat).toNat).toNat).toNat

end

end A325276.P11786173087309376986

/-!
# A325278: Smallest number with adjusted frequency depth n.

The programs for A325278, there is no canonical definition to state claims against.
-/

/-! ## A325278.P18179301867516992818

`A182857(n)-char[1]`
-/

namespace A325278.P18179301867516992818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182857 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A325278.P18179301867516992818

/-! ## A325278.P1850364081739634482

`A182857(n*a(ceil(acot(n))-1))` with `a(0)=1, a(1)=2`
-/

namespace A325278.P1850364081739634482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A182857 ((n : ℤ) * a (⌈SequenceMachineLib.acot (n : ℝ)⌉ - 1).toNat).toNat

end

end A325278.P1850364081739634482

/-! ## A325278.P8369456796547402089

`and(-A040000(n), A182857(n))`
-/

namespace A325278.P8369456796547402089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A040000 n) (A182857 n)

end

end A325278.P8369456796547402089

/-! ## A325278.P14793362281318607143

`and(-A177002(n), A182857(n))`
-/

namespace A325278.P14793362281318607143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A177002 n) (A182857 n)

end

end A325278.P14793362281318607143

/-! ## A325278.P6025161045222887101

`A182857(n)+A182850(n+1)-A323014(n+1)`
-/

namespace A325278.P6025161045222887101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182857 n + A182850 (n + 1) - A323014 (n + 1)

end

end A325278.P6025161045222887101

/-!
# A325280: Triangle read by rows where T(n,k) is the number of integer partitions of n with adjusted frequency depth k.

The programs for A325280, there is no canonical definition to state claims against.
-/

/-! ## A325280.P15613989477070716984

`A344612(lt[A147617(n), A278338(n+1)])`
-/

namespace A325280.P15613989477070716984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147617 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278338 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344612 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A325280.P15613989477070716984

/-! ## A325280.P5605707809603002236

`A272604(A257783(n)²)`
-/

namespace A325280.P5605707809603002236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272604 (A257783 n ^ 2).toNat

end

end A325280.P5605707809603002236

/-! ## A325280.P16323799211708495763

`A139351(A172288(n))`
-/

namespace A325280.P16323799211708495763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (A172288 n).toNat

end

end A325280.P16323799211708495763

/-! ## A325280.P647864829970340029

`A054868(A304334(n))`
-/

namespace A325280.P647864829970340029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054868 (A304334 n).toNat

end

end A325280.P647864829970340029

/-! ## A325280.P16694754457065003861

`A257461(A152036(n+1))`
-/

namespace A325280.P16694754457065003861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257461 (A152036 (n + 1)).toNat

end

end A325280.P16694754457065003861

/-!
# A325281: Numbers of the form a*b, a*a*b, or a*a*b*c where a, b, and c are distinct primes. Numbers with sorted prime signature (1,1), (1,2), or (1,1,2).

The programs for A325281, there is no canonical definition to state claims against.
-/

/-! ## A325281.P1142904063689150951

`eq[3, 15%A181819(n+1)]+1`
-/

namespace A325281.P1142904063689150951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 15 (A181819 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A325281.P1142904063689150951

/-! ## A325281.P16626674824237312612

`eq[1, A025465(A211437(n))]`
-/

namespace A325281.P16626674824237312612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025465 (A211437 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325281.P16626674824237312612

/-! ## A325281.P11106775577227333141

`eq[2, A219649(A104725(n))]`
-/

namespace A325281.P11106775577227333141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219649 (A104725 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325281.P11106775577227333141

/-! ## A325281.P12177359150219062601

`eq[1, A002260(or(8, A104725(n)))]`
-/

namespace A325281.P12177359150219062601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (Int.lor 8 (A104725 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325281.P12177359150219062601

/-! ## A325281.P2191025767842309191

`eq[2, A056944(or(8, A104725(n)))]`
-/

namespace A325281.P2191025767842309191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056944 (Int.lor 8 (A104725 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325281.P2191025767842309191

/-! ## A325281.P10856095510081007551

`filter[A325251(n+1), A143731(#)]`
-/

namespace A325281.P10856095510081007551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A325281.P10856095510081007551

/-! ## A325281.P16046079637163670188

`filter[A123240(n+1), A359471(#)]`
-/

namespace A325281.P16046079637163670188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123240 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A325281.P16046079637163670188

/-! ## A325281.P17746351654003816740

`filter[A131181(n+1), A359471(#)]`
-/

namespace A325281.P17746351654003816740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131181 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A325281.P17746351654003816740

/-! ## A325281.P218249610625468199

`filter[A328956(n+1), A212793(#)]`
-/

namespace A325281.P218249610625468199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328956 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A325281.P218249610625468199

/-! ## A325281.P4603655823983415687

`filter[A328956(n+1), A359471(#)]`
-/

namespace A325281.P4603655823983415687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328956 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A325281.P4603655823983415687

/-!
# A325282: Maximum adjusted frequency depth among integer partitions of n.

The programs for A325282, the canonical program `A325282.P18039804181787281270` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325282 has offset 0).

The definition of A325282 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 233 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325282.P2139588266788311288

`fp[∑[A325258(n)]]`
-/

namespace A325282.P2139588266788311288
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325258 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A325282.P2139588266788311288

namespace A325282

/-- `fp[∑[A325258(n)]]` -/
def P2139588266788311288.Spec : Prop :=
  ∀ n, (P2139588266788311288.a n : ℤ) = A325282 n

end A325282

/-! ## A325282.P8278214896047764752

`∑[char[A011784(n+1)]]`
-/

namespace A325282.P8278214896047764752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011784 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325282.P8278214896047764752

namespace A325282

/-- `∑[char[A011784(n+1)]]` -/
def P8278214896047764752.Spec : Prop :=
  ∀ n, (P8278214896047764752.a n : ℤ) = A325282 n

end A325282

/-! ## A325282.P18039804181787281270

`A225486(round(sqrt(n²+1)))+char[1]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A325282

/-- `A225486(round(sqrt(n²+1)))+char[1]` -/
def P18039804181787281270.Spec : Prop :=
  ∀ n, P18039804181787281270.a n = A325282 n

theorem P18039804181787281270.correct : P18039804181787281270.Spec := by
  intro n
  simp only [A325282]

end A325282

/-! ## A325282.P5632442443923772907

`fp[record[A182858(n+1)]]`
-/

namespace A325282.P5632442443923772907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182858 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A325282.P5632442443923772907

namespace A325282

/-- `fp[record[A182858(n+1)]]` -/
def P5632442443923772907.Spec : Prop :=
  ∀ n, (P5632442443923772907.a n : ℤ) = A325282 n

end A325282

/-!
# A325283: Heinz numbers of integer partitions with maximum adjusted frequency depth for partitions of that sum.

The programs for A325283, there is no canonical definition to state claims against.
-/

/-! ## A325283.P9517248497422908542

`record[A152674(A033623(n+1))]`
-/

namespace A325283.P9517248497422908542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152674 (A033623 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325283.P9517248497422908542

/-! ## A325283.P11024455996036433429

`A004526(record[A000005(59*n+10)])`
-/

namespace A325283.P11024455996036433429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (59 * n + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A325283.P11024455996036433429

/-! ## A325283.P2741078530518101745

`∑[A099774(A387267(n+3)+A107854(2*(n+2)))]`
-/

namespace A325283.P2741078530518101745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099774 (A387267 (n + 3) + A107854 (2 * (n + 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325283.P2741078530518101745

/-! ## A325283.P17582419845510272275

`record[A000005(A325393(3*(n+1))*A389924(n+1))]`
-/

namespace A325283.P17582419845510272275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A325393 (3 * (n + 1)) * A389924 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325283.P17582419845510272275

/-! ## A325283.P9121740008073701538

`∑[A000005(∑[A121076(n)]+1)]`
-/

namespace A325283.P9121740008073701538
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121076 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∑ j ∈ Finset.range (n + 1), f2 j + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325283.P9121740008073701538

/-!
# A325284: Numbers whose prime indices form an initial interval with a single hole: (1, 2, ..., x, x + 2, ..., m - 1, m), where x can be 0 but must be less than m - 1.

The programs for A325284, the canonical program `A325284.P4536333498474785334` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325284 has offset 1).

The definition of A325284 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 267 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A325284.P4536333498474785334

`eq[1, A079067(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A325284

/-- `eq[1, A079067(n+1)]+1` -/
def P4536333498474785334.Spec : Prop :=
  ∀ n, (P4536333498474785334.a n : ℤ) = A325284 (n + 1)

theorem P4536333498474785334.correct : P4536333498474785334.Spec := by
  intro n
  simp only [A325284, Nat.add_sub_cancel]

end A325284

/-! ## A325284.P6838249619025250928

`eq[n, n-a(A079067(n))]` with `a(0)=1`
-/

namespace A325284.P6838249619025250928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (n : ℤ) - f2 (A079067 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325284.P6838249619025250928

namespace A325284

/-- `eq[n, n-a(A079067(n))]` -/
def P6838249619025250928.Spec : Prop :=
  ∀ n, (P6838249619025250928.a n : ℤ) = A325284 (n + 1)

end A325284

/-! ## A325284.P7645902799918856094

`eq[1, A079067(A028310(n))]`
-/

namespace A325284.P7645902799918856094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325284.P7645902799918856094

namespace A325284

/-- `eq[1, A079067(A028310(n))]` -/
def P7645902799918856094.Spec : Prop :=
  ∀ n, (P7645902799918856094.a n : ℤ) = A325284 (n + 1)

end A325284

/-! ## A325284.P5568217813352785604

`A020725(eq[1, A079067(n+1)])`
-/

namespace A325284.P5568217813352785604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325284.P5568217813352785604

namespace A325284

/-- `A020725(eq[1, A079067(n+1)])` -/
def P5568217813352785604.Spec : Prop :=
  ∀ n, P5568217813352785604.a n = A325284 (n + 1)

end A325284

/-! ## A325284.P935391260960884438

`A114637(eq[1, A079067(n+1)])`
-/

namespace A325284.P935391260960884438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A325284.P935391260960884438

namespace A325284

/-- `A114637(eq[1, A079067(n+1)])` -/
def P935391260960884438.Spec : Prop :=
  ∀ n, P935391260960884438.a n = A325284 (n + 1)

end A325284

/-! ## A325284.P16066379322637550247

`eq[A001222(n+2), A297167(n+2)]+2`
-/

namespace A325284.P16066379322637550247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297167 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A325284.P16066379322637550247

namespace A325284

/-- `eq[A001222(n+2), A297167(n+2)]+2` -/
def P16066379322637550247.Spec : Prop :=
  ∀ n, (P16066379322637550247.a n : ℤ) = A325284 (n + 1)

end A325284

/-! ## A325284.P2661425269578086355

`eq[1, A079067(A000007(n)+n)]`
-/

namespace A325284.P2661425269578086355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325284.P2661425269578086355

namespace A325284

/-- `eq[1, A079067(A000007(n)+n)]` -/
def P2661425269578086355.Spec : Prop :=
  ∀ n, (P2661425269578086355.a n : ℤ) = A325284 (n + 1)

end A325284

/-! ## A325284.P4024046213548706999

`eq[1, A079067(A233583(n+1))]`
-/

namespace A325284.P4024046213548706999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079067 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A325284.P4024046213548706999

namespace A325284

/-- `eq[1, A079067(A233583(n+1))]` -/
def P4024046213548706999.Spec : Prop :=
  ∀ n, (P4024046213548706999.a n : ℤ) = A325284 (n + 1)

end A325284

/-! ## A325284.P10383281035858470027

`A000720(p?[A000040(n+1)*A079067(n+1)])`
-/

namespace A325284.P10383281035858470027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A079067 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A325284.P10383281035858470027

namespace A325284

/-- `A000720(p?[A000040(n+1)*A079067(n+1)])` -/
def P10383281035858470027.Spec : Prop :=
  ∀ n, P10383281035858470027.a n = A325284 (n + 1)

end A325284

/-!
# A325285: Number of integer partitions of n whose omega-sequence has repeated parts.

The programs for A325285, there is no canonical definition to state claims against.
-/

/-! ## A325285.P16141697871066770447

`A000041(n)-A325250(n)`
-/

namespace A325285.P16141697871066770447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A325250 n

end

end A325285.P16141697871066770447

/-! ## A325285.P8152881503196647081

`sqrt(A001255(n))-A325250(n)`
-/

namespace A325285.P8152881503196647081
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A325250 n : ℝ)

end

end A325285.P8152881503196647081

/-! ## A325285.P3804216498648457625

`∑[A002865(n)]-A325250(n)`
-/

namespace A325285.P3804216498648457625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A325250 n

end

end A325285.P3804216498648457625

/-! ## A325285.P13155660550396572109

`A238343(∑[n])-A325250(n)`
-/

namespace A325285.P13155660550396572109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 (∑ j ∈ Finset.range (n + 1), f1 j) - A325250 n

end

end A325285.P13155660550396572109

/-!
# A325286: G.f. satisfies: 1 = Sum_{n>=0} (1+x)^(n*(n-1)/2) / A(x)^n * 1/2^(n+1).

The programs for A325286, there is no canonical definition to state claims against.
-/

/-! ## A325286.P17252105782093732076

`or(n+1, a(n-2)!)^(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A325286.P17252105782093732076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Nat.lor (n + 1) (Nat.factorial (SequenceMachineLib.roundAway (a (n - 2))).toNat) : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A325286.P17252105782093732076

/-!
# A325287: G.f. satisfies 1 = Sum_{n>=0} ((1+x)^(n*(n-1)/2) / A(x)^n) * (2^n/3^(n+1)).

The programs for A325287, there is no canonical definition to state claims against.
-/

/-! ## A325287.P16778277526263355074

`A276079(A167801(a(n-1)))` with `a(0)=1, a(1)=2`
-/

namespace A325287.P16778277526263355074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A276079 (A167801 (a (n - 1)).toNat).toNat

end

end A325287.P16778277526263355074

/-!
# A325289: G.f. A(x) satisfies: Sum_{n>=0} x^n*A(x)^(n*(n+1)/2) = Sum_{n>=0} x^n*(1+x)^(n^2).

The programs for A325289, there is no canonical definition to state claims against.
-/

/-! ## A325289.P8628003740340574101

`A162229(A295739(n)+1)`
-/

namespace A325289.P8628003740340574101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162229 (A295739 n + 1).toNat

end

end A325289.P8628003740340574101

/-! ## A325289.P11161427737938946744

`A342696(A124542(n))+1`
-/

namespace A325289.P11161427737938946744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342696 (A124542 n).toNat + 1

end

end A325289.P11161427737938946744

/-!
# A325290: E.g.f. C(x) + S(x), where C(x*y) + S(x*y) = exp( Integral Integral C(x*y) dx dy ) such that C(x)^2 - S(x)^2 = 1.

The programs for A325290, there is no canonical definition to state claims against.
-/

/-! ## A325290.P11245801690215546000

`A070556(∏[eq[n, ∏{d}[n, #]]]+2)`
-/

namespace A325290.P11245801690215546000
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070556 (∏ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A325290.P11245801690215546000

/-! ## A325290.P12856373720255058908

`A154440(∏[(n-1)*a(n-1)/floor(n/2)])` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A325290.P12856373720255058908
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) * (f1 (n - 1) / (⌊(n : ℚ) / 2⌋ : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154440 (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A325290.P12856373720255058908

/-!
# A325291: E.g.f. C(x), where C(x*y) + S(x*y) = exp( Integral Integral C(x*y) dx dy ) such that C(x)^2 - S(x)^2 = 1.

The programs for A325291, there is no canonical definition to state claims against.
-/

/-! ## A325291.P11556006737368610019

`A325290(2*n)`
-/

namespace A325291.P11556006737368610019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325290 (2 * n)

end

end A325291.P11556006737368610019

/-! ## A325291.P18336878776994319541

`record[A325290(ceil(sqrt(n))²-n)]`
-/

namespace A325291.P18336878776994319541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325290 (⌈Real.sqrt (n : ℝ)⌉ ^ 2 - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325291.P18336878776994319541

/-! ## A325291.P8296433732625726875

`record[A325290(n)/A033999(n)]`
-/

namespace A325291.P8296433732625726875
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325290 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325291.P8296433732625726875

/-! ## A325291.P6390568956195456683

`abs(A326551(n))`
-/

namespace A325291.P6390568956195456683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A326551 n|

end

end A325291.P6390568956195456683

/-! ## A325291.P13485586225948642448

`A033999(n)*A326551(n)`
-/

namespace A325291.P13485586225948642448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A326551 n

end

end A325291.P13485586225948642448

/-!
# A325292: E.g.f. S(x), where C(x*y) + S(x*y) = exp( Integral Integral C(x*y) dx dy ) such that C(x)^2 - S(x)^2 = 1.

The programs for A325292, there is no canonical definition to state claims against.
-/

/-! ## A325292.P13121370214114329689

`A325290(Δ[n²])`
-/

namespace A325292.P13121370214114329689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325290 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A325292.P13121370214114329689

/-! ## A325292.P3601995480843553025

`record[A325290(xor(1, n))]`
-/

namespace A325292.P3601995480843553025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325290 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325292.P3601995480843553025

/-! ## A325292.P1805023648437667787

`record[A325290(ceil(sqrt(n))²-n+1)]`
-/

namespace A325292.P1805023648437667787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325290 (⌈Real.sqrt (n : ℝ)⌉ ^ 2 - (n : ℤ) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A325292.P1805023648437667787

/-! ## A325292.P3451479393361026358

`abs(A326802(∑[A017089(n)]))`
-/

namespace A325292.P3451479393361026358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A326802 (∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A325292.P3451479393361026358

/-! ## A325292.P5059151904790588396

`abs(A326552(1+n))`
-/

namespace A325292.P5059151904790588396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A326552 (1 + n)|

end

end A325292.P5059151904790588396

/-!
# A325293: E.g.f. C(x) + S(x), where C(x*y*z) + S(x*y*z) = exp( Integral Integral Integral C(x*y*z) dx dy dz ) such that C(x)^2 - S(x)^2 = 1.

The programs for A325293, there is no canonical definition to state claims against.
-/

/-! ## A325293.P17918222794402455371

`A242424(3^C(n, 2))`
-/

namespace A325293.P17918222794402455371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242424 (3 ^ Nat.choose n 2)

end

end A325293.P17918222794402455371

/-!
# A325294: G.f. A(x) satisfies: Sum_{n>=0} x^n*A(x)^(n*(n+1)/2) = Sum_{n>=0} x^n/(1-x)^(n^2).

The programs for A325294, there is no canonical definition to state claims against.
-/

/-! ## A325294.P5729841277274236970

`∑[A008618(2*C(3*n, n)/(n+1))]`
-/

namespace A325294.P5729841277274236970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (SequenceMachineLib.roundAway (2 * ((Nat.choose (3 * n) n : ℚ) / (n + 1 : ℚ)))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325294.P5729841277274236970

/-! ## A325294.P6521709082671264080

`∑[A008618(A007226(n))]`
-/

namespace A325294.P6521709082671264080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A007226 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325294.P6521709082671264080

/-! ## A325294.P8807501847830061594

`A055768(A251178(n))+1`
-/

namespace A325294.P8807501847830061594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055768 (A251178 n).toNat + 1

end

end A325294.P8807501847830061594

/-!
# A325296: G.f. A(x) satisfies: 1 + 2*Sum_{n>=1} x^n*A(x)^(n^2) = Sum_{n>=0} x^n*(1 + A(x)^n)^n.

The programs for A325296, there is no canonical definition to state claims against.
-/

/-! ## A325296.P17267723689582301796

`A067581(∑[ceil(∑[3^(n-2)])²])`
-/

namespace A325296.P17267723689582301796
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f2 j⌉ ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067581 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A325296.P17267723689582301796

/-! ## A325296.P12549954996419831311

`A049039(A216492(n))+n`
-/

namespace A325296.P12549954996419831311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049039 (A216492 n).toNat + (n : ℤ)

end

end A325296.P12549954996419831311

/-!
# A325297: G.f. A(x) satisfies: Sum_{n>=0} x^n * A(x)^(n*(n+1)/2) = Sum_{n>=0} x^n * (1 + x*A(x))^(n^2).

The programs for A325297, there is no canonical definition to state claims against.
-/

/-! ## A325297.P15992312077080677061

`A381718(n)+A004198(A007105(n))`
-/

namespace A325297.P15992312077080677061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381718 n + A004198 (A007105 n).toNat

end

end A325297.P15992312077080677061

/-!
# A325298: G.f. A(x) satisfies: Sum_{n>=0} x^(n*(n+1)/2) * A(x)^n = Sum_{n>=0} x^n * (1+x)^(n*(n+1)/2).

The programs for A325298, there is no canonical definition to state claims against.
-/

/-! ## A325298.P13746863188161664165

`∑[A005842(A099099(n))]`
-/

namespace A325298.P13746863188161664165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005842 (A099099 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A325298.P13746863188161664165

/-! ## A325298.P1158428299407705161

`A011542(A189734(n+2))`
-/

namespace A325298.P1158428299407705161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011542 (A189734 (n + 2)).toNat

end

end A325298.P1158428299407705161

/-!
# A325299: a(n) = 9 * sigma(n).

The programs for A325299, the canonical program `A325299.P10354057562905532224` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A325299 has offset 1).

The definition of A325299 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*A000203(n+1)` (program `A325299.P10354057562905532224`, by `A325299.P10354057562905532224.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A325299.P9561970934673763483

`3*A272027(n+1)`
-/

namespace A325299.P9561970934673763483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A272027 (n + 1)

end

end A325299.P9561970934673763483

namespace A325299

/-- `3*A272027(n+1)` -/
def P9561970934673763483.Spec : Prop :=
  ∀ n, P9561970934673763483.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9561970934673763483.correct : P9561970934673763483.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P9561970934673763483.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A272027, A272027.P17950759033993077215.a] {features := []}

end A325299

/-! ## A325299.P10354057562905532224

`9*A000203(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A325299

/-- `9*A000203(n+1)` -/
def P10354057562905532224.Spec : Prop :=
  ∀ n, P10354057562905532224.a n = A325299 (n + 1)

theorem P10354057562905532224.correct : P10354057562905532224.Spec := by
  intro n
  simp only [A325299, Nat.add_sub_cancel]

end A325299

/-! ## A325299.P14963957412415536941

`A000203(n+1)+A319528(n+1)`
-/

namespace A325299.P14963957412415536941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + A319528 (n + 1)

end

end A325299.P14963957412415536941

namespace A325299

/-- `A000203(n+1)+A319528(n+1)` -/
def P14963957412415536941.Spec : Prop :=
  ∀ n, P14963957412415536941.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14963957412415536941.correct : P14963957412415536941.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P14963957412415536941.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A319528, A319528.P5610714732727847470.a] {features := []}

end A325299

/-! ## A325299.P4592363506733134941

`A074400(n+1)+A319527(n+1)`
-/

namespace A325299.P4592363506733134941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074400 (n + 1) + A319527 (n + 1)

end

end A325299.P4592363506733134941

namespace A325299

/-- `A074400(n+1)+A319527(n+1)` -/
def P4592363506733134941.Spec : Prop :=
  ∀ n, P4592363506733134941.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4592363506733134941.correct : P4592363506733134941.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P4592363506733134941.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A074400, A074400.P16312391460013478761.a, A319527, A319527.P18010082604810730284.a] {features := []}

end A325299

/-! ## A325299.P84527872682582677

`∑{d}[1+n, 9*#]`
-/

namespace A325299.P84527872682582677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), 9 * d

end

end A325299.P84527872682582677

namespace A325299

/-- `∑{d}[1+n, 9*#]` -/
def P84527872682582677.Spec : Prop :=
  ∀ n, (P84527872682582677.a n : ℤ) = A325299 (n + 1)

end A325299

/-! ## A325299.P8930616865613002654

`Δ[9*A160664(n)]`
-/

namespace A325299.P8930616865613002654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A325299.P8930616865613002654

namespace A325299

/-- `Δ[9*A160664(n)]` -/
def P8930616865613002654.Spec : Prop :=
  ∀ n, P8930616865613002654.a n = A325299 (n + 1)

end A325299

/-! ## A325299.P15268101721734382641

`abs(Δ[9*A330725(n)])`
-/

namespace A325299.P15268101721734382641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A330725 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A325299.P15268101721734382641

namespace A325299

/-- `abs(Δ[9*A330725(n)])` -/
def P15268101721734382641.Spec : Prop :=
  ∀ n, P15268101721734382641.a n = A325299 (n + 1)

end A325299

/-! ## A325299.P17865015847768728741

`9*A245092(Δ[n²])`
-/

namespace A325299.P17865015847768728741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A245092 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A325299.P17865015847768728741

namespace A325299

/-- `9*A245092(Δ[n²])` -/
def P17865015847768728741.Spec : Prop :=
  ∀ n, P17865015847768728741.a n = A325299 (n + 1)

end A325299

/-! ## A325299.P15878424417616771028

`3/2*A274536(n+1)`
-/

namespace A325299.P15878424417616771028
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A274536 (n + 1) : ℚ)

end

end A325299.P15878424417616771028

namespace A325299

/-- `3/2*A274536(n+1)` -/
def P15878424417616771028.Spec : Prop :=
  ∀ n, P15878424417616771028.a n = (A325299 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15878424417616771028.correct : P15878424417616771028.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P15878424417616771028.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A274536, A274536.P12250643141026633019.a] {features := []}

end A325299

/-! ## A325299.P17647912853039643053

`9*(A001065(n+1)+n+1)`
-/

namespace A325299.P17647912853039643053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * (A001065 (n + 1) + (n + 1 : ℤ))

end

end A325299.P17647912853039643053

namespace A325299

/-- `9*(A001065(n+1)+n+1)` -/
def P17647912853039643053.Spec : Prop :=
  ∀ n, P17647912853039643053.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17647912853039643053.correct : P17647912853039643053.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P17647912853039643053.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a] {features := []}

end A325299

/-! ## A325299.P15539014548924734845

`9*(A155085(n+1)-(n+1))`
-/

namespace A325299.P15539014548924734845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * (A155085 (n + 1) - (n + 1 : ℤ))

end

end A325299.P15539014548924734845

namespace A325299

/-- `9*(A155085(n+1)-(n+1))` -/
def P15539014548924734845.Spec : Prop :=
  ∀ n, P15539014548924734845.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15539014548924734845.correct : P15539014548924734845.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P15539014548924734845.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A155085, A155085.P2440965829929837208.a] {features := []}

end A325299

/-! ## A325299.P2527164168074494101

`9*(A237588(n+1)+Δ[n²])`
-/

namespace A325299.P2527164168074494101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * (A237588 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A325299.P2527164168074494101

namespace A325299

/-- `9*(A237588(n+1)+Δ[n²])` -/
def P2527164168074494101.Spec : Prop :=
  ∀ n, P2527164168074494101.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2527164168074494101.correct : P2527164168074494101.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P2527164168074494101.f1, A325299.P2527164168074494101.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A237588, A237588.P10590847318200798620.a] {features := []}

end A325299

/-! ## A325299.P6721105569273757456

`3*3*A000203(2*n-(n-1))`
-/

namespace A325299.P6721105569273757456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (3 * A000203 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat)

end

end A325299.P6721105569273757456

namespace A325299

/-- `3*3*A000203(2*n-(n-1))` -/
def P6721105569273757456.Spec : Prop :=
  ∀ n, P6721105569273757456.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6721105569273757456.correct : P6721105569273757456.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A325299] [A325299.P6721105569273757456.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A325299

/-! ## A325299.P9630289621190194170

`A274535(n+1)+A239050(n+1)`
-/

namespace A325299.P9630289621190194170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274535 (n + 1) + A239050 (n + 1)

end

end A325299.P9630289621190194170

namespace A325299

/-- `A274535(n+1)+A239050(n+1)` -/
def P9630289621190194170.Spec : Prop :=
  ∀ n, P9630289621190194170.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9630289621190194170.correct : P9630289621190194170.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P9630289621190194170.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A239050, A239050.P11778751463060976919.a, A274535, A274535.P4233430454223343819.a] {features := []}

end A325299

/-! ## A325299.P1012238323267123158

`A274536(n+1)+A272027(n+1)`
-/

namespace A325299.P1012238323267123158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274536 (n + 1) + A272027 (n + 1)

end

end A325299.P1012238323267123158

namespace A325299

/-- `A274536(n+1)+A272027(n+1)` -/
def P1012238323267123158.Spec : Prop :=
  ∀ n, P1012238323267123158.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1012238323267123158.correct : P1012238323267123158.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P1012238323267123158.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A272027, A272027.P17950759033993077215.a, A274536, A274536.P12250643141026633019.a] {features := []}

end A325299

/-! ## A325299.P8744779803133274588

`A326122(n+1)-A000203(n+1)`
-/

namespace A325299.P8744779803133274588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326122 (n + 1) - A000203 (n + 1)

end

end A325299.P8744779803133274588

namespace A325299

/-- `A326122(n+1)-A000203(n+1)` -/
def P8744779803133274588.Spec : Prop :=
  ∀ n, P8744779803133274588.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8744779803133274588.correct : P8744779803133274588.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P8744779803133274588.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A326122, A326122.P5183926465066856116.a] {features := []}

end A325299

/-! ## A325299.P13229616063508235999

`A272027(n+1)²/A000203(n+1)`
-/

namespace A325299.P13229616063508235999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A272027 (n + 1) ^ 2 : ℚ) / (A000203 (n + 1) : ℚ)

end

end A325299.P13229616063508235999

namespace A325299

/-- `A272027(n+1)²/A000203(n+1)` -/
def P13229616063508235999.Spec : Prop :=
  ∀ n, P13229616063508235999.a n = (A325299 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13229616063508235999.correct : P13229616063508235999.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P13229616063508235999.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A272027, A272027.P17950759033993077215.a] {features := []}

end A325299

/-! ## A325299.P7888027020082970047

`A274536(n+1)²/A239050(n+1)`
-/

namespace A325299.P7888027020082970047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A274536 (n + 1) ^ 2 : ℚ) / (A239050 (n + 1) : ℚ)

end

end A325299.P7888027020082970047

namespace A325299

/-- `A274536(n+1)²/A239050(n+1)` -/
def P7888027020082970047.Spec : Prop :=
  ∀ n, P7888027020082970047.a n = (A325299 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7888027020082970047.correct : P7888027020082970047.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P7888027020082970047.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A239050, A239050.P11778751463060976919.a, A274536, A274536.P12250643141026633019.a] {features := []}

end A325299

/-! ## A325299.P17627629851312400975

`A274535(n+1)+2*A074400(n+1)`
-/

namespace A325299.P17627629851312400975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274535 (n + 1) + 2 * A074400 (n + 1)

end

end A325299.P17627629851312400975

namespace A325299

/-- `A274535(n+1)+2*A074400(n+1)` -/
def P17627629851312400975.Spec : Prop :=
  ∀ n, P17627629851312400975.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17627629851312400975.correct : P17627629851312400975.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P17627629851312400975.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A074400, A074400.P16312391460013478761.a, A274535, A274535.P4233430454223343819.a] {features := []}

end A325299

/-! ## A325299.P807407474188662076

`A319527(n+1)+A000203(n+1)+A000203(n+1)`
-/

namespace A325299.P807407474188662076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319527 (n + 1) + A000203 (n + 1) + A000203 (n + 1)

end

end A325299.P807407474188662076

namespace A325299

/-- `A319527(n+1)+A000203(n+1)+A000203(n+1)` -/
def P807407474188662076.Spec : Prop :=
  ∀ n, P807407474188662076.a n = A325299 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P807407474188662076.correct : P807407474188662076.Spec := by
  sequence_tactic Tactics.unfold_references [A325299] [A325299.P807407474188662076.a, A325299.P10354057562905532224.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A319527, A319527.P18010082604810730284.a] {features := []}

end A325299

