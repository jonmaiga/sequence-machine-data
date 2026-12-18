import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A376800: 3-brilliant numbers with distinct prime factors.

The programs for A376800, there is no canonical definition to state claims against.
-/

/-! ## A376800.P18084758696237429592

`∩[A376703(n+1), A395899(n+1)]`
-/

namespace A376800.P18084758696237429592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376800.P18084758696237429592

/-! ## A376800.P773700608409692557

`filter[A376703(1+n), A008966(#)]`
-/

namespace A376800.P773700608409692557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A376800.P773700608409692557

/-! ## A376800.P16887787483003724205

`filter[A182301(n+1), A354926(#)]`
-/

namespace A376800.P16887787483003724205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A376800.P16887787483003724205

/-! ## A376800.P16606651680940211924

`filter[A199009(n+1), A354926(#)]`
-/

namespace A376800.P16606651680940211924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A376800.P16606651680940211924

/-! ## A376800.P4910452518053918823

`filter[A376703(n+1), A354353(#)]`
-/

namespace A376800.P4910452518053918823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A376800.P4910452518053918823

/-! ## A376800.P15953709414051117954

`filter[A376703(n+1), A354819(#)]`
-/

namespace A376800.P15953709414051117954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A376800.P15953709414051117954

/-! ## A376800.P3563308311692962166

`filter[A376703(n+1), A354926(#)]`
-/

namespace A376800.P3563308311692962166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A376800.P3563308311692962166

/-! ## A376800.P14832724737760087306

`filter[A376703(n+1), A374130(#)]`
-/

namespace A376800.P14832724737760087306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374130 (f1 j).toNat = 1) n)

end

end A376800.P14832724737760087306

/-! ## A376800.P669633835767216305

`filter[A376703(n+1), A374466(#)]`
-/

namespace A376800.P669633835767216305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374466 (f1 j).toNat = 1) n)

end

end A376800.P669633835767216305

/-! ## A376800.P18285027861793351600

`filter[A376703(n+1), A380469(#)]`
-/

namespace A376800.P18285027861793351600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380469 (f1 j).toNat = 1) n)

end

end A376800.P18285027861793351600

/-! ## A376800.P17328243473265930765

`filter[A182301(n+1), A252233(#)]`
-/

namespace A376800.P17328243473265930765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j).toNat = 1) n)

end

end A376800.P17328243473265930765

/-! ## A376800.P3785023429704688280

`filter[A199009(n+1), A252233(#)]`
-/

namespace A376800.P3785023429704688280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j).toNat = 1) n)

end

end A376800.P3785023429704688280

/-! ## A376800.P1674382527202003307

`filter[A376703(n+1), A136565(#)]`
-/

namespace A376800.P1674382527202003307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136565 (f1 j).toNat = 1) n)

end

end A376800.P1674382527202003307

/-! ## A376800.P7997288058490040200

`filter[A376703(n+1), A252233(#)]`
-/

namespace A376800.P7997288058490040200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j).toNat = 1) n)

end

end A376800.P7997288058490040200

/-! ## A376800.P12398938801321088846

`filter[A376703(n+1), A323154(#)]`
-/

namespace A376800.P12398938801321088846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323154 (f1 j).toNat = 1) n)

end

end A376800.P12398938801321088846

/-! ## A376800.P11865074183715241035

`filter[A376703(n+1), A353519(#)]`
-/

namespace A376800.P11865074183715241035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353519 (f1 j).toNat = 1) n)

end

end A376800.P11865074183715241035

/-! ## A376800.P9411427139507083510

`filter[A376703(n+1), A353559(#)]`
-/

namespace A376800.P9411427139507083510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A376800.P9411427139507083510

/-!
# A376801: a(0) = 397; a(n+1) = a(n)^2 if a(n) is prime, floor(a(n)/2) otherwise.

The programs for A376801, there is no canonical definition to state claims against.
-/

/-! ## A376801.P11086464580735712064

`A340419(n)+A124763(A001792(n))`
-/

namespace A376801.P11086464580735712064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340419 n + A124763 (A001792 n).toNat

end

end A376801.P11086464580735712064

/-!
# A376802: Expansion of 1/((1 - x)^3 - 9*x)^(1/3).

The programs for A376802, there is no canonical definition to state claims against.
-/

/-! ## A376802.P5323430216404627154

`∑[A361895(n)]`
-/

namespace A376802.P5323430216404627154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361895 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376802.P5323430216404627154

/-!
# A376803: Expansion of 1/((1 - x)^3 - 9*x^2)^(1/3).

The programs for A376803, there is no canonical definition to state claims against.
-/

/-! ## A376803.P501186450490969237

`A352272(a(n-1)+1)` with `a(0)=1, a(1)=1`
-/

namespace A376803.P501186450490969237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A352272 (a (n - 1) + 1).toNat

end

end A376803.P501186450490969237

/-! ## A376803.P5311850079296653536

`A079932(A001250(n))`
-/

namespace A376803.P5311850079296653536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079932 (A001250 n).toNat

end

end A376803.P5311850079296653536

/-!
# A376805: Expansion of 1/((1 - x^2)^3 - 9*x)^(1/3).

The programs for A376805, there is no canonical definition to state claims against.
-/

/-! ## A376805.P3586485659144109138

`A324477(A011782(3*n))`
-/

namespace A376805.P3586485659144109138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324477 (A011782 (3 * n)).toNat

end

end A376805.P3586485659144109138

/-!
# A376806: Expansion of 1/((1 - x^3)^3 - 9*x)^(1/3).

The programs for A376806, there is no canonical definition to state claims against.
-/

/-! ## A376806.P628562068854918560

`A264230(n+1)-A386586(A304792(n))`
-/

namespace A376806.P628562068854918560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264230 (n + 1) - A386586 (A304792 n).toNat

end

end A376806.P628562068854918560

/-! ## A376806.P8488526976926875233

`A264230(n+1)-A014085(A098854(3*n+1))`
-/

namespace A376806.P8488526976926875233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264230 (n + 1) - A014085 (A098854 (3 * n + 1)).toNat

end

end A376806.P8488526976926875233

/-!
# A376807: Products of distinct prime Fibonacci numbers.

The programs for A376807, there is no canonical definition to state claims against.
-/

/-! ## A376807.P988664605064131768

`record[A007947(A068095(n+1))]`
-/

namespace A376807.P988664605064131768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A068095 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376807.P988664605064131768

/-! ## A376807.P12934782168133009718

`filter[A068095(1+n), A008966(#)]`
-/

namespace A376807.P12934782168133009718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068095 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A376807.P12934782168133009718

/-! ## A376807.P11478863233403795751

`∩[A005117(n+1), A068095(n+1)]`
-/

namespace A376807.P11478863233403795751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376807.P11478863233403795751

/-! ## A376807.P4650877370250246527

`∩[A068095(n+1), A326535(n+1)]`
-/

namespace A376807.P4650877370250246527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068095 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376807.P4650877370250246527

/-! ## A376807.P3333010866242653463

`∩[A068095(n+1), A344308(n+1)]`
-/

namespace A376807.P3333010866242653463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068095 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344308 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376807.P3333010866242653463

/-!
# A376810: Expansion of 1/sqrt(1 - 4*x/(1 - x^2)^2).

The programs for A376810, there is no canonical definition to state claims against.
-/

/-! ## A376810.P9934789880051406801

`A037458(A369839(n+1))`
-/

namespace A376810.P9934789880051406801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037458 (A369839 (n + 1)).toNat

end

end A376810.P9934789880051406801

/-! ## A376810.P17125107124573999937

`A194523(A086462(n))`
-/

namespace A376810.P17125107124573999937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194523 (A086462 n).toNat

end

end A376810.P17125107124573999937

/-!
# A376811: Expansion of 1/sqrt(1 - 4*x/(1 - x^3)^2).

The programs for A376811, there is no canonical definition to state claims against.
-/

/-! ## A376811.P11405502505950362720

`A374599(n)+A339087(A076843(n+1))`
-/

namespace A376811.P11405502505950362720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374599 n + A339087 (A076843 (n + 1)).toNat

end

end A376811.P11405502505950362720

/-!
# A376822: Number of colorings of a toroidal n X n grid using exactly two colors under translational symmetry.

The programs for A376822, there is no canonical definition to state claims against.
-/

/-! ## A376822.P10836597384667655348

`A179043(n+1)-2`
-/

namespace A376822.P10836597384667655348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179043 (n + 1) - 2

end

end A376822.P10836597384667655348

/-! ## A376822.P12369058216791201272

`A294684(∑[1+n])`
-/

namespace A376822.P12369058216791201272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294684 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376822.P12369058216791201272

/-! ## A376822.P10032815909196508463

`A184271(n²+(n+1)²)-2`
-/

namespace A376822.P10032815909196508463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184271 (n ^ 2 + (n + 1) ^ 2) - 2

end

end A376822.P10032815909196508463

/-! ## A376822.P8192308179729902937

`record[Δ[A179043(A006843(n+1))]]`
-/

namespace A376822.P8192308179729902937
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179043 (A006843 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376822.P8192308179729902937

/-! ## A376822.P8867140855190671479

`record[A127672(n)*A294684(n+1)]`
-/

namespace A376822.P8867140855190671479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127672 n * A294684 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376822.P8867140855190671479

/-!
# A376823: Number of colorings of a toroidal n X n grid using exactly three colors under translational symmetry.

The programs for A376823, there is no canonical definition to state claims against.
-/

/-! ## A376823.P9467498464694611135

`A184278(n+1)-3*A179043(n+1)+3`
-/

namespace A376823.P9467498464694611135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184278 (n + 1) - 3 * A179043 (n + 1) + 3

end

end A376823.P9467498464694611135

/-! ## A376823.P3236963226402717377

`A294685(∑[n+1])`
-/

namespace A376823.P3236963226402717377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294685 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376823.P3236963226402717377

/-!
# A376824: Number of colorings of a toroidal n X n grid using exactly four colors under translational symmetry.

The programs for A376824, there is no canonical definition to state claims against.
-/

/-! ## A376824.P9629573346568449356

`A184272(n+1)-4*A184278(n+1)+6*A179043(n+1)-4`
-/

namespace A376824.P9629573346568449356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184272 (n + 1) - 4 * A184278 (n + 1) + 6 * A179043 (n + 1) - 4

end

end A376824.P9629573346568449356

/-! ## A376824.P12581224601875686530

`A294686(∑[n+1])`
-/

namespace A376824.P12581224601875686530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294686 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376824.P12581224601875686530

/-!
# A376825: Number of colorings of a toroidal n X n grid using exactly five colors under translational symmetry.

The programs for A376825, there is no canonical definition to state claims against.
-/

/-! ## A376825.P4522065604603708683

`A294687(∑[n+1])`
-/

namespace A376825.P4522065604603708683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294687 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376825.P4522065604603708683

/-!
# A376826: Array read by antidiagonals: T(n,k) = n! * [x^n] exp(2*x + (k/2)*x^2), n >= 0, k >= 0.

The programs for A376826, there is no canonical definition to state claims against.
-/

/-! ## A376826.P1662899767573216155

`A116925(comp[∑[n-1]]%A128460(n+2))`
-/

namespace A376826.P1662899767573216155
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116925 (Int.tmod (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) (A128460 (n + 2))).toNat

end

end A376826.P1662899767573216155

/-! ## A376826.P13981786685776702957

`A203647(n+1)+A078926(A156950(n))`
-/

namespace A376826.P13981786685776702957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203647 (n + 1) + A078926 (A156950 n).toNat

end

end A376826.P13981786685776702957

/-! ## A376826.P16190501384780275652

`A203647(n+1)+A080343(A157150(n))`
-/

namespace A376826.P16190501384780275652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203647 (n + 1) + A080343 (A157150 n).toNat

end

end A376826.P16190501384780275652

/-! ## A376826.P5401622368645160278

`A203647(n+1)-A240328(A016946(n))`
-/

namespace A376826.P5401622368645160278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203647 (n + 1) - A240328 (A016946 n).toNat

end

end A376826.P5401622368645160278

/-! ## A376826.P463040791986285988

`A179390(A355721(n))`
-/

namespace A376826.P463040791986285988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179390 (A355721 n).toNat

end

end A376826.P463040791986285988

/-!
# A376827: T(n, k) = binomial(n, k)*hypergeom([(1 - n)/2, -n/2], [1], 4).

The programs for A376827, the canonical program `A376827.P12684542555165258029` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376827 has offset 0).

The definition of A376827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376827.P12684542555165258029

`C(row(n), col(n))*A002426(row(n))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376827

/-- `C(row(n), col(n))*A002426(row(n))` -/
def P12684542555165258029.Spec : Prop :=
  ∀ n, P12684542555165258029.a n = A376827 n

theorem P12684542555165258029.correct : P12684542555165258029.Spec := by
  intro n
  simp only [A376827]

end A376827

/-! ## A376827.P631421612567240943

`A002426(row(n))*A007318(n)`
-/

namespace A376827.P631421612567240943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002426 (SequenceMachineLib.triRow n) * A007318 n

end

end A376827.P631421612567240943

namespace A376827

/-- `A002426(row(n))*A007318(n)` -/
def P631421612567240943.Spec : Prop :=
  ∀ n, P631421612567240943.a n = A376827 n

/-- Found by the tactic `unfold_references`. -/
theorem P631421612567240943.correct : P631421612567240943.Spec := by
  intro n
  simp only [A376827, Nat.add_sub_cancel, A376827.P631421612567240943.a, A376827.P12684542555165258029.a, A002426, A002426.P18316219981098248731.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376827

/-! ## A376827.P729589527535175197

`A002426(A003056(n))*A007318(n)`
-/

namespace A376827.P729589527535175197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002426 (A003056 n).toNat * A007318 n

end

end A376827.P729589527535175197

namespace A376827

/-- `A002426(A003056(n))*A007318(n)` -/
def P729589527535175197.Spec : Prop :=
  ∀ n, P729589527535175197.a n = A376827 n

end A376827

/-! ## A376827.P3743422138965915535

`A007318(n)*A163771(A057944(n))`
-/

namespace A376827.P3743422138965915535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A163771 (A057944 n).toNat

end

end A376827.P3743422138965915535

namespace A376827

/-- `A007318(n)*A163771(A057944(n))` -/
def P3743422138965915535.Spec : Prop :=
  ∀ n, P3743422138965915535.a n = A376827 n

end A376827

/-! ## A376827.P4451570793826996700

`A007318(n)*A116883(A168256(n))`
-/

namespace A376827.P4451570793826996700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A116883 (A168256 n).toNat

end

end A376827.P4451570793826996700

namespace A376827

/-- `A007318(n)*A116883(A168256(n))` -/
def P4451570793826996700.Spec : Prop :=
  ∀ n, P4451570793826996700.a n = A376827 n

end A376827

/-!
# A376829: Numbers m whose symmetric representation of sigma(m) has at least a part with maximum width 3.

The programs for A376829, there is no canonical definition to state claims against.
-/

/-! ## A376829.P1109522691517220990

`eq[3, A250068(n+1)]+1`
-/

namespace A376829.P1109522691517220990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250068 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A376829.P1109522691517220990

/-! ## A376829.P14812742085049967269

`eq[3, A250068(A028310(n))]`
-/

namespace A376829.P14812742085049967269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250068 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376829.P14812742085049967269

/-! ## A376829.P7413500102468777827

`A065475(eq[3, A250068(n+1)])`
-/

namespace A376829.P7413500102468777827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250068 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A376829.P7413500102468777827

/-! ## A376829.P17774837275280053872

`eq[3, A250068(A233583(n+1))]`
-/

namespace A376829.P17774837275280053872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250068 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376829.P17774837275280053872

/-! ## A376829.P6025369668139094278

`A253258(A167614(n+1))`
-/

namespace A376829.P6025369668139094278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253258 (A167614 (n + 1)).toNat

end

end A376829.P6025369668139094278

/-!
# A376833: Second smallest prime factor of numbers m that are both squarefree and composite.

The programs for A376833, the canonical program `A376833.P3930033897863993129` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376833 has offset 1).

The definition of A376833 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A119288, A120944, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A376833.P3930033897863993129

`A119288(A120944(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A376833

/-- `A119288(A120944(n+1))` -/
def P3930033897863993129.Spec : Prop :=
  ∀ n, P3930033897863993129.a n = A376833 (n + 1)

theorem P3930033897863993129.correct : P3930033897863993129.Spec := by
  intro n
  simp only [A376833, Nat.add_sub_cancel]

end A376833

/-! ## A376833.P3109828206757594951

`A014673(A120944(1+n))`
-/

namespace A376833.P3109828206757594951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A120944 (1 + n)).toNat

end

end A376833.P3109828206757594951

namespace A376833

/-- `A014673(A120944(1+n))` -/
def P3109828206757594951.Spec : Prop :=
  ∀ n, P3109828206757594951.a n = A376833 (n + 1)

end A376833

/-! ## A376833.P17154923298759091077

`A292269(A000469(n+2))`
-/

namespace A376833.P17154923298759091077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 (A000469 (n + 2)).toNat

end

end A376833.P17154923298759091077

namespace A376833

/-- `A292269(A000469(n+2))` -/
def P17154923298759091077.Spec : Prop :=
  ∀ n, P17154923298759091077.a n = A376833 (n + 1)

end A376833

/-! ## A376833.P16918099940700634308

`p?[A008683(n+1)²*A014673(n+1)]`
-/

namespace A376833.P16918099940700634308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) ^ 2 * A014673 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A376833.P16918099940700634308

namespace A376833

/-- `p?[A008683(n+1)²*A014673(n+1)]` -/
def P16918099940700634308.Spec : Prop :=
  ∀ n, P16918099940700634308.a n = A376833 (n + 1)

end A376833

/-! ## A376833.P13867305580892604219

`A006530(A394049(n+1))`
-/

namespace A376833.P13867305580892604219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A394049 (n + 1)).toNat

end

end A376833.P13867305580892604219

namespace A376833

/-- `A006530(A394049(n+1))` -/
def P13867305580892604219.Spec : Prop :=
  ∀ n, P13867305580892604219.a n = A376833 (n + 1)

end A376833

/-! ## A376833.P12132325967932129089

`A067695(A366807(n+1))`
-/

namespace A376833.P12132325967932129089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067695 (A366807 (n + 1)).toNat

end

end A376833.P12132325967932129089

namespace A376833

/-- `A067695(A366807(n+1))` -/
def P12132325967932129089.Spec : Prop :=
  ∀ n, P12132325967932129089.a n = A376833 (n + 1)

end A376833

/-!
# A376834: Numbers k that have at least 1 powerful number m such that 1 < m <= k that are not prime powers such that rad(m) | k, where rad = A007947.

The programs for A376834, there is no canonical definition to state claims against.
-/

/-! ## A376834.P3429474250188021005

`lt[A382486(1+n), A396068(n+1)]+1`
-/

namespace A376834.P3429474250188021005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382486 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396068 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A376834.P3429474250188021005

/-! ## A376834.P8230458845061917491

`lt[5, A337135(A396068(n+1))]+1`
-/

namespace A376834.P8230458845061917491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337135 (A396068 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A376834.P8230458845061917491

/-!
# A376835: Expansion of 1/((1-x)^4 - 8*x^4)^(1/4).

The programs for A376835, there is no canonical definition to state claims against.
-/

/-! ## A376835.P16377416917145522022

`A004396(A379464(n))`
-/

namespace A376835.P16377416917145522022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A379464 n).toNat

end

end A376835.P16377416917145522022

/-! ## A376835.P8882313675993941394

`A215457(A227035(n))`
-/

namespace A376835.P8882313675993941394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215457 (A227035 n).toNat

end

end A376835.P8882313675993941394

/-! ## A376835.P2067489129867411513

`A353833(A387508(n))`
-/

namespace A376835.P2067489129867411513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353833 (A387508 n).toNat

end

end A376835.P2067489129867411513

/-! ## A376835.P4175976433731602693

`A004741(A227035(n)²)`
-/

namespace A376835.P4175976433731602693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004741 (A227035 n ^ 2).toNat

end

end A376835.P4175976433731602693

/-! ## A376835.P8873841254590955119

`A055086(A227035(n)²)`
-/

namespace A376835.P8873841254590955119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A227035 n ^ 2).toNat

end

end A376835.P8873841254590955119

/-!
# A376836: Expansion of 1/((1-x)^8 - 16*x^8)^(1/8).

The programs for A376836, there is no canonical definition to state claims against.
-/

/-! ## A376836.P5626306714472454290

`A005408(C(n, 8))`
-/

namespace A376836.P5626306714472454290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (Nat.choose n 8)

end

end A376836.P5626306714472454290

/-! ## A376836.P15145378342099358402

`A160144(C(n, 8))`
-/

namespace A376836.P15145378342099358402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160144 (Nat.choose n 8)

end

end A376836.P15145378342099358402

/-! ## A376836.P13056966082134914421

`A237292(C(n, 8))`
-/

namespace A376836.P13056966082134914421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237292 (Nat.choose n 8)

end

end A376836.P13056966082134914421

/-! ## A376836.P11555883676993153911

`A266437(C(n, 8))`
-/

namespace A376836.P11555883676993153911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266437 (Nat.choose n 8)

end

end A376836.P11555883676993153911

/-! ## A376836.P16573721015085632923

`A004273(1+C(n, 8))`
-/

namespace A376836.P16573721015085632923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (1 + Nat.choose n 8)

end

end A376836.P16573721015085632923

/-!
# A376837: a(n) is the number of paths to reach a position outside an 8 X 8 chessboard after n steps, starting in one of the corners, when performing a walk with unit steps on the square lattice.

The programs for A376837, the canonical program `A376837.P3108104471354509935` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376837 has offset 1).

The definition of A376837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376837.P3108104471354509935

`ogf((2-8x-22x^2+102x^3+22x^4-286x^5+84x^6+156x^7-24x^8-16x^9)/(1-5x-9x^2+69x^3-21x^4-225x^5+171x^6+162x^7-108x^8-32x^9+16x^10))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376837

/-- `ogf((2-8x-22x^2+102x^3+22x^4-286x^5+84x^6+156x^7-24x^8-16x^9)/(1-5x-9x^2+69x^3-21x^4-225x^5+171x^6+162x^7-108x^8-32x^9+16x^10))` -/
def P3108104471354509935.Spec : Prop :=
  ∀ n, P3108104471354509935.a n = A376837 (n + 1)

theorem P3108104471354509935.correct : P3108104471354509935.Spec := by
  intro n
  simp only [A376837, Nat.add_sub_cancel]

end A376837

/-! ## A376837.P9460249039376540519

`A126257(4*A005558(n))`
-/

namespace A376837.P9460249039376540519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126257 (4 * A005558 n).toNat

end

end A376837.P9460249039376540519

namespace A376837

/-- `A126257(4*A005558(n))` -/
def P9460249039376540519.Spec : Prop :=
  ∀ n, P9460249039376540519.a n = A376837 (n + 1)

end A376837

/-! ## A376837.P15745263866813519813

`(ceil(1/A269134(3*n+1))+1)*A005558(n)`
-/

namespace A376837.P15745263866813519813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌈1 / (A269134 (3 * n + 1) : ℚ)⌉ + 1) * A005558 n

end

end A376837.P15745263866813519813

namespace A376837

/-- `(ceil(1/A269134(3*n+1))+1)*A005558(n)` -/
def P15745263866813519813.Spec : Prop :=
  ∀ n, P15745263866813519813.a n = A376837 (n + 1)

end A376837

/-!
# A376838: Phase shift (original name "sfasamento") of the tetration base 10*n at height 2.

The programs for A376838, there is no canonical definition to state claims against.
-/

/-! ## A376838.P6694123351389552807

`((((n+1)/10^val(n+1, 10))^(n%8+1))%10)²%10`
-/

namespace A376838.P6694123351389552807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (10 ^ SequenceMachineLib.valuation (n + 1) 10 : ℚ)) ^ (n % 8 + 1))) 10 ^ 2) 10

end

end A376838.P6694123351389552807

/-! ## A376838.P16275131586436225665

`A116081(10*(n+1))`
-/

namespace A376838.P16275131586436225665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116081 (10 * (n + 1))

end

end A376838.P16275131586436225665

/-! ## A376838.P450601596242636719

`(A004151((n+1)²)^A010883(n))%10`
-/

namespace A376838.P450601596242636719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A004151 ((n + 1) ^ 2) : ℚ) ^ (A010883 n : ℤ))) 10

end

end A376838.P450601596242636719

/-!
# A376840: Take the integer partitions with at least 2 parts in order of their associated multinomial coefficients; a(n) is the sum of the n-th partition, i.e., the number of the row of A036038 (or A078760) in which the multinomial coefficient appears. In case of ties, take the sums (or row numbers) in nondecreasing order.

The programs for A376840, there is no canonical definition to state claims against.
-/

/-! ## A376840.P13267851254126059293

`A056239(A376379(n+1))`
-/

namespace A376840.P13267851254126059293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A376379 (n + 1)).toNat

end

end A376840.P13267851254126059293

/-! ## A376840.P12480861149041858834

`∑{d}[A376379(1+n), A297109(#)]`
-/

namespace A376840.P12480861149041858834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376379 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A297109 d

end

end A376840.P12480861149041858834

/-! ## A376840.P9257158973083014025

`A346698(A376379(n+1)*A376379(n+1))`
-/

namespace A376840.P9257158973083014025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (A376379 (n + 1) * A376379 (n + 1)).toNat

end

end A376840.P9257158973083014025

/-!
# A376842: Asymptotic phase shift of the tetration base n written by juxtaposing its representative congruence classes modulo 10 (i.e., the 1, 2, or 4, distinct sfasamenti taken by starting from the minimum height such that the congruence speed of n is constant), and a(n) = -1 if n is a multiple of 10.

The programs for A376842, there is no canonical definition to state claims against.
-/

/-! ## A376842.P8414290564884619834

`A376446(A199368(n+2))`
-/

namespace A376842.P8414290564884619834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376446 (A199368 (n + 2)).toNat

end

end A376842.P8414290564884619834

/-!
# A376844: Numbers k such that (k + k')' = k' + k'', where ' denotes the arithmetic derivative A003415.

The programs for A376844, there is no canonical definition to state claims against.
-/

/-! ## A376844.P13149490426804326050

`A151845(A084652(n+1))`
-/

namespace A376844.P13149490426804326050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151845 (A084652 (n + 1)).toNat

end

end A376844.P13149490426804326050

/-!
# A376846: Number of m <= n such that rad(m) | n and Omega(m) > Omega(n), where rad = A007947 and Omega = A001222.

The programs for A376846, there is no canonical definition to state claims against.
-/

/-! ## A376846.P5826378415568036162

`A010846(n+1)+A376847(n+1)-A376567(n+1)`
-/

namespace A376846.P5826378415568036162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010846 (n + 1) + (A376847 (n + 1) - A376567 (n + 1))

end

end A376846.P5826378415568036162

/-! ## A376846.P9248897977717222850

`n%2*A001221(A038001(n+1))`
-/

namespace A376846.P9248897977717222850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A001221 (A038001 (n + 1)).toNat

end

end A376846.P9248897977717222850

/-! ## A376846.P6812912998214028909

`C(A001221(A038001(n+1)), A040865(n))`
-/

namespace A376846.P6812912998214028909
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001221 (A038001 (n + 1)).toNat).toNat (A040865 n).toNat

end

end A376846.P6812912998214028909

/-! ## A376846.P14833500319482702937

`val(A333765(A395300(n+1)), 2)`
-/

namespace A376846.P14833500319482702937
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A333765 (A395300 (n + 1)).toNat).toNat 2

end

end A376846.P14833500319482702937

/-! ## A376846.P4984690018649548344

`and(A210323(n+1), A339893(n+1))`
-/

namespace A376846.P4984690018649548344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A210323 (n + 1)) (A339893 (n + 1))

end

end A376846.P4984690018649548344

/-!
# A376847: Number of m > n such that rad(m) | n and Omega(m) <= Omega(n), where rad = A007947 and Omega = A001222.

The programs for A376847, there is no canonical definition to state claims against.
-/

/-! ## A376847.P14982681477332981407

`A376567(n+1)+A376846(n+1)-A010846(n+1)`
-/

namespace A376847.P14982681477332981407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376567 (n + 1) + (A376846 (n + 1) - A010846 (n + 1))

end

end A376847.P14982681477332981407

/-! ## A376847.P4266314039130819075

`A214566(A074761(n+1))`
-/

namespace A376847.P4266314039130819075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214566 (A074761 (n + 1)).toNat

end

end A376847.P4266314039130819075

/-! ## A376847.P13756868611725614922

`A146419(n+1)%A114717(n+1)`
-/

namespace A376847.P13756868611725614922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146419 (n + 1)) (A114717 (n + 1))

end

end A376847.P13756868611725614922

/-! ## A376847.P17906680999274221175

`A304458(n+1)%A302776(n+1)`
-/

namespace A376847.P17906680999274221175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A304458 (n + 1)) (A302776 (n + 1))

end

end A376847.P17906680999274221175

/-!
# A376848: Numbers k such that phi(k + phi(k)) = phi(k) + phi(phi(k)), where phi = A000010.

The programs for A376848, there is no canonical definition to state claims against.
-/

/-! ## A376848.P10073221846641292705

`lt[A003961(A329940(n+1)), A329901(n+1)]`
-/

namespace A376848.P10073221846641292705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A329940 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329901 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376848.P10073221846641292705

/-!
# A376851: Numbers k such that sopfr(k + sopfr(k)) = sopfr(k) + sopfr(sopfr(k)), where sopfr = A001414.

The programs for A376851, there is no canonical definition to state claims against.
-/

/-! ## A376851.P9108146624778055809

`A319847(n+1)+A301372(A125853(n+1))`
-/

namespace A376851.P9108146624778055809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319847 (n + 1) + A301372 (A125853 (n + 1)).toNat

end

end A376851.P9108146624778055809

/-!
# A376852: G.f.: Sum_{k>=0} x^(k*(k+1)) * Product_{j=1..k} ((1 + x^j)/(1 - x^j))^2.

The programs for A376852, there is no canonical definition to state claims against.
-/

/-! ## A376852.P12712734231712843907

`A140397(A135197(n+1))+A139714(n)`
-/

namespace A376852.P12712734231712843907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140397 (A135197 (n + 1)).toNat + A139714 n

end

end A376852.P12712734231712843907

/-!
# A376855: Position of first 0 in the n-th differences of the noncomposite numbers (A008578), or 0 if it does not appear.

The programs for A376855, there is no canonical definition to state claims against.
-/

/-! ## A376855.P1734218097856009495

`(A376678(n)+1)%A308647(n)`
-/

namespace A376855.P1734218097856009495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A376678 n + 1) (A308647 n)

end

end A376855.P1734218097856009495

/-!
# A376856: a(1) = 1; for n > 1, a(n) is the smallest unused positive number such that a(n), |a(n) - a(n-1)| and a(1) + ... +a(n) are all palindromes.

The programs for A376856, there is no canonical definition to state claims against.
-/

/-! ## A376856.P6985984384813405002

`A265536(A308251(n))`
-/

namespace A376856.P6985984384813405002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265536 (A308251 n).toNat

end

end A376856.P6985984384813405002

/-! ## A376856.P6004489416186911453

`A265518(A240841(n+1))`
-/

namespace A376856.P6004489416186911453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265518 (A240841 (n + 1)).toNat

end

end A376856.P6004489416186911453

/-! ## A376856.P2338730869102015661

`A073880(A002113(A109872(n+2)))`
-/

namespace A376856.P2338730869102015661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073880 (A002113 (A109872 (n + 2)).toNat).toNat

end

end A376856.P2338730869102015661

/-!
# A376857: Fixed points of A162742.

The programs for A376857, the canonical program `A376857.P11146247838532625083` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376857 has offset 1).

The definition of A376857 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1086 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376857.P11146247838532625083

`∩[2*n+1, A235028(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A376857

/-- `∩[2*n+1, A235028(n+1)]` -/
def P11146247838532625083.Spec : Prop :=
  ∀ n, (P11146247838532625083.a n : ℤ) = A376857 (n + 1)

theorem P11146247838532625083.correct : P11146247838532625083.Spec := by
  intro n
  simp only [A376857, Nat.add_sub_cancel]

end A376857

/-! ## A376857.P16259978616029845452

`∩[A235028(n+1), A060747(n)]`
-/

namespace A376857.P16259978616029845452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235028 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376857.P16259978616029845452

namespace A376857

/-- `∩[A235028(n+1), A060747(n)]` -/
def P16259978616029845452.Spec : Prop :=
  ∀ n, (P16259978616029845452.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P12707203796233092940

`eq[n, A235027(A093178(n))]`
-/

namespace A376857.P12707203796233092940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 (A093178 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376857.P12707203796233092940

namespace A376857

/-- `eq[n, A235027(A093178(n))]` -/
def P12707203796233092940.Spec : Prop :=
  ∀ n, (P12707203796233092940.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P3505579485121262232

`eq[n, A235027(A109613(n))]`
-/

namespace A376857.P3505579485121262232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 (A109613 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376857.P3505579485121262232

namespace A376857

/-- `eq[n, A235027(A109613(n))]` -/
def P3505579485121262232.Spec : Prop :=
  ∀ n, (P3505579485121262232.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P11071407874492327741

`eq[n, A235027(A215495(n))]`
-/

namespace A376857.P11071407874492327741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 (A215495 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376857.P11071407874492327741

namespace A376857

/-- `eq[n, A235027(A215495(n))]` -/
def P11071407874492327741.Spec : Prop :=
  ∀ n, (P11071407874492327741.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P15786725098019625086

`eq[A225058(n), A235027(n)]`
-/

namespace A376857.P15786725098019625086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225058 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376857.P15786725098019625086

namespace A376857

/-- `eq[A225058(n), A235027(n)]` -/
def P15786725098019625086.Spec : Prop :=
  ∀ n, (P15786725098019625086.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P17381130614344690085

`eq[A235027(n), A257088(n)]`
-/

namespace A376857.P17381130614344690085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376857.P17381130614344690085

namespace A376857

/-- `eq[A235027(n), A257088(n)]` -/
def P17381130614344690085.Spec : Prop :=
  ∀ n, (P17381130614344690085.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P3931830460426238747

`eq[A235027(n), A257143(n)]`
-/

namespace A376857.P3931830460426238747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257143 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376857.P3931830460426238747

namespace A376857

/-- `eq[A235027(n), A257143(n)]` -/
def P3931830460426238747.Spec : Prop :=
  ∀ n, (P3931830460426238747.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P7539735599782582588

`eq[A235027(n), A261671(n)]`
-/

namespace A376857.P7539735599782582588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261671 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376857.P7539735599782582588

namespace A376857

/-- `eq[A235027(n), A261671(n)]` -/
def P7539735599782582588.Spec : Prop :=
  ∀ n, (P7539735599782582588.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P18059350601958299174

`eq[n, A235027(A263426(n))]`
-/

namespace A376857.P18059350601958299174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 (A263426 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376857.P18059350601958299174

namespace A376857

/-- `eq[n, A235027(A263426(n))]` -/
def P18059350601958299174.Spec : Prop :=
  ∀ n, (P18059350601958299174.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P10805573315484254115

`eq[n, A235027(A290561(n))]`
-/

namespace A376857.P10805573315484254115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 (A290561 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376857.P10805573315484254115

namespace A376857

/-- `eq[n, A235027(A290561(n))]` -/
def P10805573315484254115.Spec : Prop :=
  ∀ n, (P10805573315484254115.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P11083533003736749749

`eq[A235027(n), A290562(n)]`
-/

namespace A376857.P11083533003736749749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290562 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376857.P11083533003736749749

namespace A376857

/-- `eq[A235027(n), A290562(n)]` -/
def P11083533003736749749.Spec : Prop :=
  ∀ n, (P11083533003736749749.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P5172742294933703831

`filter[A235028(n+1), A000035(#)]`
-/

namespace A376857.P5172742294933703831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235028 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A376857.P5172742294933703831

namespace A376857

/-- `filter[A235028(n+1), A000035(#)]` -/
def P5172742294933703831.Spec : Prop :=
  ∀ n, P5172742294933703831.a n = A376857 (n + 1)

end A376857

/-! ## A376857.P9579120814553150557

`eq[A103889(n+1), A235027(n)]`
-/

namespace A376857.P9579120814553150557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376857.P9579120814553150557

namespace A376857

/-- `eq[A103889(n+1), A235027(n)]` -/
def P9579120814553150557.Spec : Prop :=
  ∀ n, (P9579120814553150557.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P17670338895424756675

`eq[A133090(n+1), A235027(n)]`
-/

namespace A376857.P17670338895424756675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376857.P17670338895424756675

namespace A376857

/-- `eq[A133090(n+1), A235027(n)]` -/
def P17670338895424756675.Spec : Prop :=
  ∀ n, (P17670338895424756675.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P11575591641916841078

`eq[n, A235027(A325962(n+1))]`
-/

namespace A376857.P11575591641916841078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235027 (A325962 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376857.P11575591641916841078

namespace A376857

/-- `eq[n, A235027(A325962(n+1))]` -/
def P11575591641916841078.Spec : Prop :=
  ∀ n, (P11575591641916841078.a n : ℤ) = A376857 (n + 1)

end A376857

/-! ## A376857.P10715364440226855222

`eq[n, A225058(A235027(n))]`
-/

namespace A376857.P10715364440226855222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225058 (A235027 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376857.P10715364440226855222

namespace A376857

/-- `eq[n, A225058(A235027(n))]` -/
def P10715364440226855222.Spec : Prop :=
  ∀ n, (P10715364440226855222.a n : ℤ) = A376857 (n + 1)

end A376857

/-!
# A376858: Fixed points of A071786.

The programs for A376858, there is no canonical definition to state claims against.
-/

/-! ## A376858.P17633177506887162349

`record[gcd(1+n, A071786(n+1))]`
-/

namespace A376858.P17633177506887162349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A071786 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376858.P17633177506887162349

/-! ## A376858.P15521743982896861586

`eq[n, A071786(A028310(n))]`
-/

namespace A376858.P15521743982896861586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071786 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376858.P15521743982896861586

/-! ## A376858.P6780696640419288674

`eq[A000027(n+1), A071786(n+1)]+1`
-/

namespace A376858.P6780696640419288674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071786 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A376858.P6780696640419288674

/-! ## A376858.P5943396918417134839

`A071786(eq[n+1, A071786(n+1)]+1)`
-/

namespace A376858.P5943396918417134839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071786 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071786 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A376858.P5943396918417134839

/-! ## A376858.P421464669440421225

`eq[A151764(n+1), A341090(n+1)]+1`
-/

namespace A376858.P421464669440421225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151764 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341090 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A376858.P421464669440421225

/-! ## A376858.P12051942837289883829

`eq[A004086(n), A161594(A028310(n))]`
-/

namespace A376858.P12051942837289883829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161594 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376858.P12051942837289883829

/-!
# A376861: Numbers with a composite number of prime factors and a composite number of distinct prime factors.

The programs for A376861, there is no canonical definition to state claims against.
-/

/-! ## A376861.P5383055329672002860

`filter[A033993(n+1), A065043(#)]`
-/

namespace A376861.P5383055329672002860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033993 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A376861.P5383055329672002860

/-! ## A376861.P11635704055410295322

`filter[A033993(1+n), A181183(#)]`
-/

namespace A376861.P11635704055410295322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033993 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A181183 (f1 j).toNat = 1) n)

end

end A376861.P11635704055410295322

/-! ## A376861.P12233503725899489473

`filter[A033993(1+n), A353669(#)]`
-/

namespace A376861.P12233503725899489473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033993 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353669 (f1 j).toNat = 1) n)

end

end A376861.P12233503725899489473

/-! ## A376861.P3939738512145285944

`filter[A036116(n+1), A353669(#)]`
-/

namespace A376861.P3939738512145285944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353669 (f1 j).toNat = 1) n)

end

end A376861.P3939738512145285944

/-! ## A376861.P15009665132649996085

`∩[A033993(n+1), A067028(n+1)]`
-/

namespace A376861.P15009665132649996085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376861.P15009665132649996085

/-! ## A376861.P8768111919552678415

`∩[A033993(n+1), A110893(n+1)]`
-/

namespace A376861.P8768111919552678415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376861.P8768111919552678415

/-!
# A376862: Unitary Zumkeller numbers whose divisors can be partitioned into two disjoint subsets with equal sums and cardinalities.

The programs for A376862, there is no canonical definition to state claims against.
-/

/-! ## A376862.P884792116534058436

`∩[A290466(n+1), A347063(n+1)]`
-/

namespace A376862.P884792116534058436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347063 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376862.P884792116534058436

/-! ## A376862.P18272599846426339070

`∩[A290466(n+1), A381874(n+1)]`
-/

namespace A376862.P18272599846426339070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381874 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376862.P18272599846426339070

/-! ## A376862.P9296706591104192405

`∩[A293188(n+1), A381874(n+1)]`
-/

namespace A376862.P9296706591104192405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381874 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376862.P9296706591104192405

/-! ## A376862.P9563423809430557191

`∩[A290466(n+1), A367397(n+1)]`
-/

namespace A376862.P9563423809430557191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367397 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376862.P9563423809430557191

/-! ## A376862.P14726514024169755865

`∩[A293188(n+1), A367397(n+1)]`
-/

namespace A376862.P14726514024169755865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367397 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376862.P14726514024169755865

/-!
# A376864: 4-brilliant numbers with distinct prime factors.

The programs for A376864, there is no canonical definition to state claims against.
-/

/-! ## A376864.P7144398296029310114

`filter[A376704(n+1), A008966(#)]`
-/

namespace A376864.P7144398296029310114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A376864.P7144398296029310114

/-! ## A376864.P18367635249532921571

`filter[A376704(n+1), A354819(#)]`
-/

namespace A376864.P18367635249532921571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A376864.P18367635249532921571

/-! ## A376864.P5945078415672793660

`filter[A376704(n+1), A380469(#)]`
-/

namespace A376864.P5945078415672793660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380469 (f1 j).toNat = 1) n)

end

end A376864.P5945078415672793660

/-!
# A376868: a(n) = n! * 4^binomial(n, 2).

The programs for A376868, the canonical program `A376868.P7740210885381345666` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376868 has offset 0).

The definition of A376868 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376868.P6637626109219944170

`n!*4^C(n, 2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A376868.P6637626109219944170
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * 4 ^ Nat.choose n 2

end

end A376868.P6637626109219944170

namespace A376868

/-- `n!*4^C(n, 2)` -/
def P6637626109219944170.Spec : Prop :=
  ∀ n, (P6637626109219944170.a n : ℤ) = A376868 n

end A376868

/-! ## A376868.P8013990527447070952

`n!*2^(n²-n)`
-/

namespace A376868.P8013990527447070952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (2 : ℚ) ^ ((n ^ 2 : ℤ) - (n : ℤ) : ℤ)

end

end A376868.P8013990527447070952

namespace A376868

/-- `n!*2^(n²-n)` -/
def P8013990527447070952.Spec : Prop :=
  ∀ n, P8013990527447070952.a n = (A376868 n : ℚ)

end A376868

/-! ## A376868.P7740210885381345666

`A000142(n)*A053763(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376868

/-- `A000142(n)*A053763(n)` -/
def P7740210885381345666.Spec : Prop :=
  ∀ n, P7740210885381345666.a n = A376868 n

theorem P7740210885381345666.correct : P7740210885381345666.Spec := by
  intro n
  simp only [A376868]

end A376868

/-! ## A376868.P1635959195914600691

`2^(n*(n-1))*n!`
-/

namespace A376868.P1635959195914600691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) * ((n : ℤ) - 1) : ℤ) * (Nat.factorial n : ℚ)

end

end A376868.P1635959195914600691

namespace A376868

/-- `2^(n*(n-1))*n!` -/
def P1635959195914600691.Spec : Prop :=
  ∀ n, P1635959195914600691.a n = (A376868 n : ℚ)

end A376868

/-! ## A376868.P1118529069302398690

`n*4^(n-1)*a(n-1)` with `a(0)=1`
-/

namespace A376868.P1118529069302398690
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) * (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * a (n - 1)

end

end A376868.P1118529069302398690

namespace A376868

/-- `n*4^(n-1)*a(n-1)` -/
def P1118529069302398690.Spec : Prop :=
  ∀ n, P1118529069302398690.a n = (A376868 n : ℚ)

end A376868

/-!
# A376871: a(n) = Sum_{k=0..n} n^k * hypergeom([-k, k - n], [1], 2).

The programs for A376871, there is no canonical definition to state claims against.
-/

/-! ## A376871.P6055413380666782428

`A275493(A028560(n))+1`
-/

namespace A376871.P6055413380666782428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275493 (A028560 n).toNat + 1

end

end A376871.P6055413380666782428

/-!
# A376872: a(n) = n! * 2^(-n) * binomial(3*n - 1, 2*n) * binomial(2*n, n). Central terms of the Bessel triangle A132062.

The programs for A376872, the canonical program `A376872.P11860476060773288879` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376872 has offset 0).

The definition of A376872 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376872.P11860476060773288879

`a(n-1)*(27*n^3-54*n²+33*n-6)/(2*n²-2*n)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376872

/-- `a(n-1)*(27*n^3-54*n²+33*n-6)/(2*n²-2*n)` -/
def P11860476060773288879.Spec : Prop :=
  ∀ n, P11860476060773288879.a n = (A376872 n : ℚ)

end A376872

/-! ## A376872.P10165653103434729219

`A132062(C(2*n+1, 2)+n)`
-/

namespace A376872.P10165653103434729219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132062 (Nat.choose (2 * n + 1) 2 + n)

end

end A376872.P10165653103434729219

namespace A376872

/-- `A132062(C(2*n+1, 2)+n)` -/
def P10165653103434729219.Spec : Prop :=
  ∀ n, P10165653103434729219.a n = A376872 n

end A376872

/-! ## A376872.P14653121424545014796

`3*(3*n-1)*(3*n-2)/(2*n*(2*n-1))*a(n-1)*A004273(n)` with `a(0)=1, a(1)=1`
-/

namespace A376872.P14653121424545014796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (3 * ((3 * n : ℤ) - 1) * ((3 * n : ℤ) - 2) : ℚ) / ((2 * n : ℤ) * ((2 * n : ℤ) - 1) : ℚ) * a (n - 1) * (A004273 n : ℚ)

end

end A376872.P14653121424545014796

namespace A376872

/-- `3*(3*n-1)*(3*n-2)/(2*n*(2*n-1))*a(n-1)*A004273(n)` -/
def P14653121424545014796.Spec : Prop :=
  ∀ n, P14653121424545014796.a n = (A376872 n : ℚ)

end A376872

/-! ## A376872.P5229730704092931205

`A144299(A022266(n))`
-/

namespace A376872.P5229730704092931205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144299 (A022266 n).toNat

end

end A376872.P5229730704092931205

namespace A376872

/-- `A144299(A022266(n))` -/
def P5229730704092931205.Spec : Prop :=
  ∀ n, P5229730704092931205.a n = A376872 n

end A376872

/-! ## A376872.P14733818238484189620

`A359760(A022267(n))`
-/

namespace A376872.P14733818238484189620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359760 (A022267 n).toNat

end

end A376872.P14733818238484189620

namespace A376872

/-- `A359760(A022267(n))` -/
def P14733818238484189620.Spec : Prop :=
  ∀ n, P14733818238484189620.a n = A376872 n

end A376872

/-!
# A376873: a(n) = n! * |Stirling1(2*n, n)|.

The programs for A376873, the canonical program `A376873.P11691204924923537932` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376873 has offset 0).

The definition of A376873 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376873.P11691204924923537932

`n!*A187646(n)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A376873

/-- `n!*A187646(n)` -/
def P11691204924923537932.Spec : Prop :=
  ∀ n, P11691204924923537932.a n = A376873 n

theorem P11691204924923537932.correct : P11691204924923537932.Spec := by
  intro n
  simp only [A376873]

end A376873

/-! ## A376873.P9988371544464138646

`A225479(C(2*n+1, 2)+n)`
-/

namespace A376873.P9988371544464138646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225479 (Nat.choose (2 * n + 1) 2 + n)

end

end A376873.P9988371544464138646

namespace A376873

/-- `A225479(C(2*n+1, 2)+n)` -/
def P9988371544464138646.Spec : Prop :=
  ∀ n, P9988371544464138646.a n = A376873 n

end A376873

/-! ## A376873.P4923598718344051507

`A344498(2*n)`
-/

namespace A376873.P4923598718344051507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344498 (2 * n)

end

end A376873.P4923598718344051507

namespace A376873

/-- `A344498(2*n)` -/
def P4923598718344051507.Spec : Prop :=
  ∀ n, P4923598718344051507.a n = A376873 n

end A376873

/-! ## A376873.P18095526428163706502

`A225479(∑[4*n])`
-/

namespace A376873.P18095526428163706502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225479 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376873.P18095526428163706502

namespace A376873

/-- `A225479(∑[4*n])` -/
def P18095526428163706502.Spec : Prop :=
  ∀ n, P18095526428163706502.a n = A376873 n

end A376873

/-! ## A376873.P574365752996541486

`A075181(1+2*n²)`
-/

namespace A376873.P574365752996541486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075181 (1 + 2 * n ^ 2)

end

end A376873.P574365752996541486

namespace A376873

/-- `A075181(1+2*n²)` -/
def P574365752996541486.Spec : Prop :=
  ∀ n, P574365752996541486.a n = A376873 n

end A376873

/-!
# A376874: a(n) = A376877(n) / p where p is the largest prime factor of A376877(n).

The programs for A376874, there is no canonical definition to state claims against.
-/

/-! ## A376874.P18220033213360039933

`A376877(n+1)/A006530(A376877(n+1))`
-/

namespace A376874.P18220033213360039933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376877 (n + 1) : ℚ) / (A006530 (A376877 (n + 1)).toNat : ℚ)

end

end A376874.P18220033213360039933

/-! ## A376874.P13586587179397020519

`A294887(A376877(n+1))`
-/

namespace A376874.P13586587179397020519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294887 (A376877 (n + 1)).toNat

end

end A376874.P13586587179397020519

/-! ## A376874.P1691152345704446664

`A052126(A376877(n+1))`
-/

namespace A376874.P1691152345704446664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A376877 (n + 1)).toNat

end

end A376874.P1691152345704446664

/-! ## A376874.P13964619615042946718

`A006039(eq[1, A136708(n+3)])`
-/

namespace A376874.P13964619615042946718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136708 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006039 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A376874.P13964619615042946718

/-!
# A376876: Rademacher's partition formula extended to half-integers. a(n) = round(sqrt(48) * (cosh(h(n)) - sinh(h(n))/h(n)) / (24*n + 11)) where h(n) = sqrt(24*n + 11)*(Pi/6).

The programs for A376876, there is no canonical definition to state claims against.
-/

/-! ## A376876.P16369788499097561938

`A000194(ceil(A325534(3*n+1)/2))`
-/

namespace A376876.P16369788499097561938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 ⌈(A325534 (3 * n + 1) : ℚ) / 2⌉.toNat

end

end A376876.P16369788499097561938

/-! ## A376876.P11321829983711194399

`A000196(A000041(n)*row(A002865(3*(n+1))))`
-/

namespace A376876.P11321829983711194399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A000041 n * (SequenceMachineLib.triRow (A002865 (3 * (n + 1))).toNat : ℤ)).toNat

end

end A376876.P11321829983711194399

/-! ## A376876.P8580186653557100595

`A329978(A027340(n))`
-/

namespace A376876.P8580186653557100595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329978 (A027340 n).toNat

end

end A376876.P8580186653557100595

/-! ## A376876.P14526551878927852200

`A093697(A118084(n+2))`
-/

namespace A376876.P14526551878927852200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093697 (A118084 (n + 2)).toNat

end

end A376876.P14526551878927852200

/-! ## A376876.P5050807219905414008

`A061071(A148451(n))`
-/

namespace A376876.P5050807219905414008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061071 (A148451 n).toNat

end

end A376876.P5050807219905414008

/-!
# A376877: Numbers that have exactly one Zumkeller divisor but are not Zumkeller.

The programs for A376877, there is no canonical definition to state claims against.
-/

/-! ## A376877.P13774652398276171169

`∩[A028982(n+1), A376881(n+1)]`
-/

namespace A376877.P13774652398276171169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376877.P13774652398276171169

/-! ## A376877.P17013366126318301930

`∩[A069265(n+1), A376881(n+1)]`
-/

namespace A376877.P17013366126318301930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376877.P17013366126318301930

/-! ## A376877.P15590207369281317223

`∩[A069562(n+1), A376881(n+1)]`
-/

namespace A376877.P15590207369281317223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069562 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376877.P15590207369281317223

/-! ## A376877.P16800873785311573081

`∩[A088827(n+1), A376881(n+1)]`
-/

namespace A376877.P16800873785311573081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088827 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376877.P16800873785311573081

/-! ## A376877.P8988619689238810682

`∩[A156903(n+1), A376881(n+1)]`
-/

namespace A376877.P8988619689238810682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156903 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376877.P8988619689238810682

/-! ## A376877.P8278584746057208550

`∩[A259231(n+1), A376881(n+1)]`
-/

namespace A376877.P8278584746057208550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376877.P8278584746057208550

/-! ## A376877.P3806237672716461048

`∩[A376881(n+1), A400384(n+1)]`
-/

namespace A376877.P3806237672716461048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376877.P3806237672716461048

/-! ## A376877.P3152516788514044354

`∩[2*A166402(n+1), A376881(n+1)]`
-/

namespace A376877.P3152516788514044354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376877.P3152516788514044354

/-!
# A376878: Triangle read by rows: T(n, k) = n^k * n! * [x^k][y^n]((sec(y) + tan(y)) * exp(x*y)).

The programs for A376878, there is no canonical definition to state claims against.
-/

/-! ## A376878.P10659692839948160118

`row(n)^col(n)*A109449(C(row(n)+1, 2)+col(n))`
-/

namespace A376878.P10659692839948160118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n : ℤ) * A109449 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A376878.P10659692839948160118

/-! ## A376878.P9042948286466564174

`row(n)^col(n)*C(row(n), col(n))*A000111(row(n)-col(n))`
-/

namespace A376878.P9042948286466564174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A000111 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A376878.P9042948286466564174

/-! ## A376878.P7061795937884253655

`abs(row(n)^col(n)*A247453(n))`
-/

namespace A376878.P7061795937884253655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n : ℤ) * A247453 n|

end

end A376878.P7061795937884253655

/-! ## A376878.P11845048580456315274

`A079901(n)*A109449(n)`
-/

namespace A376878.P11845048580456315274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079901 n * A109449 n

end

end A376878.P11845048580456315274

/-! ## A376878.P9787422134083373261

`abs(A247453(n))*A079901(n)`
-/

namespace A376878.P9787422134083373261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A247453 n| * A079901 n

end

end A376878.P9787422134083373261

/-!
# A376879: Numbers that are abundant (A005101) and have no Zumkeller divisors.

The programs for A376879, there is no canonical definition to state claims against.
-/

/-! ## A376879.P10367633153238181846

`filter[A006039(n+1), A378661(#)]`
-/

namespace A376879.P10367633153238181846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006039 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378661 (f1 j).toNat = 1) n)

end

end A376879.P10367633153238181846

/-! ## A376879.P7380710113527255326

`filter[A071395(n+1), A378661(#)]`
-/

namespace A376879.P7380710113527255326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378661 (f1 j).toNat = 1) n)

end

end A376879.P7380710113527255326

/-! ## A376879.P907487489314228470

`filter[A378538(n+1), A378661(#)]`
-/

namespace A376879.P907487489314228470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378661 (f1 j).toNat = 1) n)

end

end A376879.P907487489314228470

/-! ## A376879.P11852286707613987854

`filter[A378538(n+1), A356163(#)]`
-/

namespace A376879.P11852286707613987854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356163 (f1 j).toNat = 1) n)

end

end A376879.P11852286707613987854

/-!
# A376880: Numbers that have Zumkeller divisors.

The programs for A376880, there is no canonical definition to state claims against.
-/

/-! ## A376880.P10598100630292915976

`eq[1, A378539(1+n)]+1`
-/

namespace A376880.P10598100630292915976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378539 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A376880.P10598100630292915976

/-! ## A376880.P7349707021190366852

`filter[round((n+1)/a(n-1)), A378539(#)]` with `a(0)=1`
-/

namespace A376880.P7349707021190366852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) / (f1 (n - 1) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P7349707021190366852

/-! ## A376880.P4326474744298872332

`filter[A326133(n+1), A378539(#)]`
-/

namespace A376880.P4326474744298872332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326133 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P4326474744298872332

/-! ## A376880.P859797902163818049

`filter[A103288(n+1), A378539(#)]`
-/

namespace A376880.P859797902163818049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103288 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P859797902163818049

/-! ## A376880.P966295289145579874

`filter[A177085(n+1), A378539(#)]`
-/

namespace A376880.P966295289145579874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P966295289145579874

/-! ## A376880.P16581338702771712906

`filter[A305980(n+1), A378539(#)]`
-/

namespace A376880.P16581338702771712906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P16581338702771712906

/-! ## A376880.P9022473350760490366

`filter[A363171(n+1), A378539(#)]`
-/

namespace A376880.P9022473350760490366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363171 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P9022473350760490366

/-! ## A376880.P8194264353920668503

`filter[A334166(n+1), A378539(#)]`
-/

namespace A376880.P8194264353920668503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334166 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P8194264353920668503

/-! ## A376880.P4677816375458745999

`filter[A381738(n+1), A378539(#)]`
-/

namespace A376880.P4677816375458745999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381738 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P4677816375458745999

/-! ## A376880.P18113462740201286006

`filter[A119357(n+1), A378539(#)]`
-/

namespace A376880.P18113462740201286006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119357 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P18113462740201286006

/-! ## A376880.P2676776601004890470

`filter[A051774(n+1), A378539(#)]`
-/

namespace A376880.P2676776601004890470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051774 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P2676776601004890470

/-! ## A376880.P12792527577080191313

`filter[A388012(n+1), A378539(#)]`
-/

namespace A376880.P12792527577080191313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388012 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P12792527577080191313

/-! ## A376880.P7607165559638929389

`filter[A353537(n+1), A378539(#)]`
-/

namespace A376880.P7607165559638929389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P7607165559638929389

/-! ## A376880.P11426090207197317386

`filter[A005279(n+1), A378539(#)]`
-/

namespace A376880.P11426090207197317386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005279 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P11426090207197317386

/-! ## A376880.P10142602208059718937

`filter[A389462(n+1), A378539(#)]`
-/

namespace A376880.P10142602208059718937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389462 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P10142602208059718937

/-! ## A376880.P1875111011058078895

`filter[A039725(n+1), A378539(#)]`
-/

namespace A376880.P1875111011058078895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039725 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P1875111011058078895

/-! ## A376880.P7992186541562253909

`filter[A053226(n+1), A378539(#)]`
-/

namespace A376880.P7992186541562253909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053226 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P7992186541562253909

/-! ## A376880.P12859813512649882748

`lt[0, A378446(n+1)]+1`
-/

namespace A376880.P12859813512649882748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378446 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A376880.P12859813512649882748

/-! ## A376880.P8231647087179098693

`filter[A343597(n+1), A378539(#)]`
-/

namespace A376880.P8231647087179098693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P8231647087179098693

/-! ## A376880.P978443819961627930

`filter[A054741(n+1), A378539(#)]`
-/

namespace A376880.P978443819961627930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054741 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A376880.P978443819961627930

/-!
# A376881: Numbers that have exactly one Zumkeller divisor.

The programs for A376881, there is no canonical definition to state claims against.
-/

/-! ## A376881.P13913406467703927439

`∪[A180332(n+1), A376877(n+1)]`
-/

namespace A376881.P13913406467703927439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180332 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376877 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A376881.P13913406467703927439

/-!
# A376882: a(n) is the product of the Zumkeller divisors of n.

The programs for A376882, there is no canonical definition to state claims against.
-/

/-! ## A376882.P895345756806050521

`A171147(A098315(n))`
-/

namespace A376882.P895345756806050521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171147 (A098315 n).toNat

end

end A376882.P895345756806050521

/-! ## A376882.P1616183417086183763

`A112682(A400479(n))`
-/

namespace A376882.P1616183417086183763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112682 (A400479 n).toNat

end

end A376882.P1616183417086183763

/-! ## A376882.P9963842661569464466

`A143364(A140495(n+1))`
-/

namespace A376882.P9963842661569464466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143364 (A140495 (n + 1)).toNat

end

end A376882.P9963842661569464466

/-! ## A376882.P1101821443170662636

`A135899(A265163(n+1))`
-/

namespace A376882.P1101821443170662636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135899 (A265163 (n + 1)).toNat

end

end A376882.P1101821443170662636

/-! ## A376882.P18111543752924384662

`A231655(A350793(n+1))`
-/

namespace A376882.P18111543752924384662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231655 (A350793 (n + 1)).toNat

end

end A376882.P18111543752924384662

/-!
# A376884: Number of binary n-sequences ending in 1 with exactly one more occurrence of 11 than 10.

The programs for A376884, the canonical program `A376884.P12267395289628900681` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376884 has offset 0).

The definition of A376884 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376884.P12267395289628900681

`∑{#}[floor((n+1)/3)-1, C(2*(#+1)-1, #+1)*C(n-2*(#+1), #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376884

/-- `∑{#}[floor((n+1)/3)-1, C(2*(#+1)-1, #+1)*C(n-2*(#+1), #)]` -/
def P12267395289628900681.Spec : Prop :=
  ∀ n, (P12267395289628900681.a n : ℤ) = A376884 n

theorem P12267395289628900681.correct : P12267395289628900681.Spec := by
  intro n
  simp only [A376884]

end A376884

/-! ## A376884.P2195141453719486071

`A360309(n+1)/2`
-/

namespace A376884.P2195141453719486071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A360309 (n + 1) : ℚ) / 2

end

end A376884.P2195141453719486071

namespace A376884

/-- `A360309(n+1)/2` -/
def P2195141453719486071.Spec : Prop :=
  ∀ n, P2195141453719486071.a n = (A376884 n : ℚ)

end A376884

/-! ## A376884.P4588673206256583170

`Δ[A217615(n)/2]`
-/

namespace A376884.P4588673206256583170
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217615 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376884.P4588673206256583170

namespace A376884

/-- `Δ[A217615(n)/2]` -/
def P4588673206256583170.Spec : Prop :=
  ∀ n, P4588673206256583170.a n = (A376884 n : ℚ)

end A376884

/-! ## A376884.P4576302143651081805

`abs(A217615(n)-A217615(n+1))/2`
-/

namespace A376884.P4576302143651081805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|A217615 n - A217615 (n + 1)| : ℚ) / 2

end

end A376884.P4576302143651081805

namespace A376884

/-- `abs(A217615(n)-A217615(n+1))/2` -/
def P4576302143651081805.Spec : Prop :=
  ∀ n, P4576302143651081805.a n = (A376884 n : ℚ)

end A376884

/-! ## A376884.P10186274454751511537

`Δ[A371564(n)-A371358(n)]`
-/

namespace A376884.P10186274454751511537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371564 n - A371358 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376884.P10186274454751511537

namespace A376884

/-- `Δ[A371564(n)-A371358(n)]` -/
def P10186274454751511537.Spec : Prop :=
  ∀ n, P10186274454751511537.a n = A376884 n

end A376884

/-! ## A376884.P8932304778353926956

`Δ[2^n-A163493(n)-A371358(n)-A371358(n)]`
-/

namespace A376884.P8932304778353926956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A163493 n - A371358 n - A371358 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376884.P8932304778353926956

namespace A376884

/-- `Δ[2^n-A163493(n)-A371358(n)-A371358(n)]` -/
def P8932304778353926956.Spec : Prop :=
  ∀ n, P8932304778353926956.a n = A376884 n

end A376884

/-!
# A376885: The number of factors of n of the form p^(k!) counted with multiplicity, where p is a prime and k >= 1, when the factorization is uniquely done using the factorial-base representation of the exponents in the prime factorization of n.

The programs for A376885, the canonical program `A376885.P14720572819041160036` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376885 has offset 1).

The definition of A376885 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376885.P1939610392246056327

`ceil(log2(A376887(1+n)))`
-/

namespace A376885.P1939610392246056327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A376887 (1 + n) : ℝ)⌉

end

end A376885.P1939610392246056327

namespace A376885

/-- `ceil(log2(A376887(1+n)))` -/
def P1939610392246056327.Spec : Prop :=
  ∀ n, P1939610392246056327.a n = A376885 (n + 1)

end A376885

/-! ## A376885.P1824382597597815930

`∑{e}[1+n, A034968(#)]`
-/

namespace A376885.P1824382597597815930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A034968 (Nat.factorization (f1 n) p)

end

end A376885.P1824382597597815930

namespace A376885

/-- `∑{e}[1+n, A034968(#)]` -/
def P1824382597597815930.Spec : Prop :=
  ∀ n, P1824382597597815930.a n = A376885 (n + 1)

end A376885

/-! ## A376885.P14720572819041160036

`∑{e}[1+n, A276150(#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A376885

/-- `∑{e}[1+n, A276150(#)]` -/
def P14720572819041160036.Spec : Prop :=
  ∀ n, P14720572819041160036.a n = A376885 (n + 1)

theorem P14720572819041160036.correct : P14720572819041160036.Spec := by
  intro n
  simp only [A376885, Nat.add_sub_cancel]

end A376885

/-! ## A376885.P12368608447919119029

`∑{e}[n+1, A341513(#)]`
-/

namespace A376885.P12368608447919119029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A341513 (Nat.factorization (f1 n) p)

end

end A376885.P12368608447919119029

namespace A376885

/-- `∑{e}[n+1, A341513(#)]` -/
def P12368608447919119029.Spec : Prop :=
  ∀ n, P12368608447919119029.a n = A376885 (n + 1)

end A376885

/-! ## A376885.P8288937437268842394

`A003313(A376887(n+1))`
-/

namespace A376885.P8288937437268842394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003313 (A376887 (n + 1)).toNat

end

end A376885.P8288937437268842394

namespace A376885

/-- `A003313(A376887(n+1))` -/
def P8288937437268842394.Spec : Prop :=
  ∀ n, P8288937437268842394.a n = A376885 (n + 1)

end A376885

/-! ## A376885.P5325765949212383696

`A064547((n+1)*A008833(A000188(n+1)))`
-/

namespace A376885.P5325765949212383696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 ((n + 1 : ℤ) * A008833 (A000188 (n + 1)).toNat).toNat

end

end A376885.P5325765949212383696

namespace A376885

/-- `A064547((n+1)*A008833(A000188(n+1)))` -/
def P5325765949212383696.Spec : Prop :=
  ∀ n, P5325765949212383696.a n = A376885 (n + 1)

end A376885

/-! ## A376885.P5590016848889224721

`A257991(A124859(n+1)%A217577(n+1))`
-/

namespace A376885.P5590016848889224721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (Int.tmod (A124859 (n + 1)) (A217577 (n + 1))).toNat

end

end A376885.P5590016848889224721

namespace A376885

/-- `A257991(A124859(n+1)%A217577(n+1))` -/
def P5590016848889224721.Spec : Prop :=
  ∀ n, P5590016848889224721.a n = A376885 (n + 1)

end A376885

/-! ## A376885.P13672490663030386105

`A257991(A124859(n+1))`
-/

namespace A376885.P13672490663030386105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (A124859 (n + 1)).toNat

end

end A376885.P13672490663030386105

namespace A376885

/-- `A257991(A124859(n+1))` -/
def P13672490663030386105.Spec : Prop :=
  ∀ n, P13672490663030386105.a n = A376885 (n + 1)

end A376885

/-! ## A376885.P12818766013692682578

`∑{e}[n+1, A118914(A109155(#))]`
-/

namespace A376885.P12818766013692682578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A118914 (A109155 (Nat.factorization (f1 n) p)).toNat

end

end A376885.P12818766013692682578

namespace A376885

/-- `∑{e}[n+1, A118914(A109155(#))]` -/
def P12818766013692682578.Spec : Prop :=
  ∀ n, P12818766013692682578.a n = A376885 (n + 1)

end A376885

/-! ## A376885.P8860173140671624575

`A071330(A286324(n+1)%A195928(n+1))`
-/

namespace A376885.P8860173140671624575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071330 (Int.tmod (A286324 (n + 1)) (A195928 (n + 1))).toNat

end

end A376885.P8860173140671624575

namespace A376885

/-- `A071330(A286324(n+1)%A195928(n+1))` -/
def P8860173140671624575.Spec : Prop :=
  ∀ n, P8860173140671624575.a n = A376885 (n + 1)

end A376885

/-!
# A376886: The number of distinct factors of n of the form p^(k!), where p is a prime and k >= 1, when the factorization is uniquely done using the factorial-base representation of the exponents in the prime factorization of n.

The programs for A376886, the canonical program `A376886.P1891403199738971229` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376886 has offset 1).

The definition of A376886 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376886.P1229551421561575454

`A371090(1+n)`
-/

namespace A376886.P1229551421561575454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371090 (1 + n)

end

end A376886.P1229551421561575454

namespace A376886

/-- `A371090(1+n)` -/
def P1229551421561575454.Spec : Prop :=
  ∀ n, P1229551421561575454.a n = A376886 (n + 1)

end A376886

/-! ## A376886.P8985016257281838036

`∑{e}[1+n, A060130(#)]`
-/

namespace A376886.P8985016257281838036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A060130 (Nat.factorization (f1 n) p)

end

end A376886.P8985016257281838036

namespace A376886

/-- `∑{e}[1+n, A060130(#)]` -/
def P8985016257281838036.Spec : Prop :=
  ∀ n, P8985016257281838036.a n = A376886 (n + 1)

end A376886

/-! ## A376886.P9676119589858096483

`∑{e}[n+1, A257695(#)]`
-/

namespace A376886.P9676119589858096483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A257695 (Nat.factorization (f1 n) p)

end

end A376886.P9676119589858096483

namespace A376886

/-- `∑{e}[n+1, A257695(#)]` -/
def P9676119589858096483.Spec : Prop :=
  ∀ n, P9676119589858096483.a n = A376886 (n + 1)

end A376886

/-! ## A376886.P1891403199738971229

`∑{e}[1+n, A267263(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A376886

/-- `∑{e}[1+n, A267263(#)]` -/
def P1891403199738971229.Spec : Prop :=
  ∀ n, P1891403199738971229.a n = A376886 (n + 1)

theorem P1891403199738971229.correct : P1891403199738971229.Spec := by
  intro n
  simp only [A376886, Nat.add_sub_cancel]

end A376886

/-! ## A376886.P7388128089979235253

`∑{e}[A376887(n+1), #]`
-/

namespace A376886.P7388128089979235253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376887 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A376886.P7388128089979235253

namespace A376886

/-- `∑{e}[A376887(n+1), #]` -/
def P7388128089979235253.Spec : Prop :=
  ∀ n, (P7388128089979235253.a n : ℤ) = A376886 (n + 1)

end A376886

/-! ## A376886.P547385557337678963

`A001222(A376887(n+1))`
-/

namespace A376886.P547385557337678963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A376887 (n + 1)).toNat

end

end A376886.P547385557337678963

namespace A376886

/-- `A001222(A376887(n+1))` -/
def P547385557337678963.Spec : Prop :=
  ∀ n, P547385557337678963.a n = A376886 (n + 1)

end A376886

/-! ## A376886.P8433999383620560059

`A376885(C(A376887(n+1), A376885(n+1)))`
-/

namespace A376886.P8433999383620560059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376885 (Nat.choose (A376887 (n + 1)).toNat (A376885 (n + 1)).toNat)

end

end A376886.P8433999383620560059

namespace A376886

/-- `A376885(C(A376887(n+1), A376885(n+1)))` -/
def P8433999383620560059.Spec : Prop :=
  ∀ n, P8433999383620560059.a n = A376886 (n + 1)

end A376886

/-!
# A376887: The number of divisors of n that are products of factors of the form p^(k!) with multiplicities not larger than their multiplicity in n, where p is a prime and k >= 1, when the factorization of n is uniquely done using the factorial-base representation of the exponents in the prime factorization of n.

The programs for A376887, the canonical program `A376887.P3906699374513094039` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376887 has offset 1).

The definition of A376887 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376887.P2851023535401766436

`∏{e}[1+n, A227154(#)]`
-/

namespace A376887.P2851023535401766436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A227154 (Nat.factorization (f1 n) p)

end

end A376887.P2851023535401766436

namespace A376887

/-- `∏{e}[1+n, A227154(#)]` -/
def P2851023535401766436.Spec : Prop :=
  ∀ n, P2851023535401766436.a n = A376887 (n + 1)

end A376887

/-! ## A376887.P5283073527328758944

`∏{e}[1+n, A275735(#)]`
-/

namespace A376887.P5283073527328758944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A275735 (Nat.factorization (f1 n) p)

end

end A376887.P5283073527328758944

namespace A376887

/-- `∏{e}[1+n, A275735(#)]` -/
def P5283073527328758944.Spec : Prop :=
  ∀ n, P5283073527328758944.a n = A376887 (n + 1)

end A376887

/-! ## A376887.P3906699374513094039

`∏{e}[1+n, A324655(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A376887

/-- `∏{e}[1+n, A324655(#)]` -/
def P3906699374513094039.Spec : Prop :=
  ∀ n, P3906699374513094039.a n = A376887 (n + 1)

theorem P3906699374513094039.correct : P3906699374513094039.Spec := by
  intro n
  simp only [A376887, Nat.add_sub_cancel]

end A376887

/-! ## A376887.P13787958802758841417

`∏{e}[n+1, A328835(#)]`
-/

namespace A376887.P13787958802758841417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A328835 (Nat.factorization (f1 n) p)

end

end A376887.P13787958802758841417

namespace A376887

/-- `∏{e}[n+1, A328835(#)]` -/
def P13787958802758841417.Spec : Prop :=
  ∀ n, P13787958802758841417.a n = A376887 (n + 1)

end A376887

/-! ## A376887.P4465892060376743467

`A038148(A355264(n+1))`
-/

namespace A376887.P4465892060376743467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038148 (A355264 (n + 1)).toNat

end

end A376887.P4465892060376743467

namespace A376887

/-- `A038148(A355264(n+1))` -/
def P4465892060376743467.Spec : Prop :=
  ∀ n, P4465892060376743467.a n = A376887 (n + 1)

end A376887

/-!
# A376889: Numbers k such that A376888(k) = 2*k.

The programs for A376889, there is no canonical definition to state claims against.
-/

/-! ## A376889.P2965095916040679793

`A058007(2*n+1)*A119666(A373339(n))`
-/

namespace A376889.P2965095916040679793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058007 (2 * n + 1) * A119666 (A373339 n).toNat

end

end A376889.P2965095916040679793

/-!
# A376890: Alternating sum of twin primes (A001097).

The programs for A376890, the canonical program `A376890.P3945601980111199333` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376890 has offset 1).

The definition of A376890 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376890.P3945601980111199333

`∑[(-1)^n*A001097(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A376890

/-- `∑[(-1)^n*A001097(n+1)]` -/
def P3945601980111199333.Spec : Prop :=
  ∀ n, P3945601980111199333.a n = A376890 (n + 1)

theorem P3945601980111199333.correct : P3945601980111199333.Spec := by
  intro n
  simp only [A376890, Nat.add_sub_cancel]

end A376890

/-! ## A376890.P481780398672100179

`∑[A001097(1+n)*A033999(n)]`
-/

namespace A376890.P481780398672100179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (1 + n) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376890.P481780398672100179

namespace A376890

/-- `∑[A001097(1+n)*A033999(n)]` -/
def P481780398672100179.Spec : Prop :=
  ∀ n, P481780398672100179.a n = A376890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P481780398672100179.correct : P481780398672100179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376890] [A376890.P481780398672100179.f1, A376890.P481780398672100179.a, A376890.P3945601980111199333.f1, A376890.P3945601980111199333.a] [A001097, A001097.P4407188800978097637.a, A033999, A033999.P17703899380244199787.a, A171821, A171821.P6124203405807324285.a, A077800, A077800.P16009445446139691322.a, A130706, A130706.P6943270999618007984.a, A096281, A096281.P9870488552655544131.a]

end A376890

/-! ## A376890.P10702148358068483150

`∑[A001097(n+1)/A033999(n)]`
-/

namespace A376890.P10702148358068483150
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001097 (n + 1) : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376890.P10702148358068483150

namespace A376890

/-- `∑[A001097(n+1)/A033999(n)]` -/
def P10702148358068483150.Spec : Prop :=
  ∀ n, P10702148358068483150.a n = (A376890 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10702148358068483150.correct : P10702148358068483150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376890] [A376890.P10702148358068483150.f1, A376890.P10702148358068483150.a, A376890.P3945601980111199333.f1, A376890.P3945601980111199333.a] [A001097, A001097.P4407188800978097637.a, A033999, A033999.P17703899380244199787.a, A171821, A171821.P6124203405807324285.a, A077800, A077800.P16009445446139691322.a, A130706, A130706.P6943270999618007984.a, A096281, A096281.P9870488552655544131.a]

end A376890

/-! ## A376890.P1311794374882535397

`∑[A001097(1+n)*A062157(n+1)]`
-/

namespace A376890.P1311794374882535397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (1 + n) * A062157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376890.P1311794374882535397

namespace A376890

/-- `∑[A001097(1+n)*A062157(n+1)]` -/
def P1311794374882535397.Spec : Prop :=
  ∀ n, P1311794374882535397.a n = A376890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1311794374882535397.correct : P1311794374882535397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376890] [A376890.P1311794374882535397.f1, A376890.P1311794374882535397.a, A376890.P3945601980111199333.f1, A376890.P3945601980111199333.a] [A001097, A001097.P4407188800978097637.a, A062157, A062157.P13834877263571195293.a, A171821, A171821.P6124203405807324285.a, A077800, A077800.P16009445446139691322.a, A130706, A130706.P6943270999618007984.a, A096281, A096281.P9870488552655544131.a]

end A376890

/-! ## A376890.P5996571843443639992

`∑[A001097(n+1)*A009001(2*n)]`
-/

namespace A376890.P5996571843443639992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1) * A009001 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376890.P5996571843443639992

namespace A376890

/-- `∑[A001097(n+1)*A009001(2*n)]` -/
def P5996571843443639992.Spec : Prop :=
  ∀ n, P5996571843443639992.a n = A376890 (n + 1)

end A376890

/-! ## A376890.P16116103416680730761

`∑[A001097(n+1)/A056594(2*n)]`
-/

namespace A376890.P16116103416680730761
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001097 (n + 1) : ℚ) / (A056594 (2 * n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376890.P16116103416680730761

namespace A376890

/-- `∑[A001097(n+1)/A056594(2*n)]` -/
def P16116103416680730761.Spec : Prop :=
  ∀ n, P16116103416680730761.a n = (A376890 (n + 1) : ℚ)

end A376890

/-! ## A376890.P5222075940946517391

`∑[A001097(n+1)*A056594(2*(n+2))]`
-/

namespace A376890.P5222075940946517391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1) * A056594 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376890.P5222075940946517391

namespace A376890

/-- `∑[A001097(n+1)*A056594(2*(n+2))]` -/
def P5222075940946517391.Spec : Prop :=
  ∀ n, P5222075940946517391.a n = A376890 (n + 1)

end A376890

/-! ## A376890.P13897093431341560305

`∑[A001097(n+1)*A057077(2*(n+2))]`
-/

namespace A376890.P13897093431341560305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1) * A057077 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376890.P13897093431341560305

namespace A376890

/-- `∑[A001097(n+1)*A057077(2*(n+2))]` -/
def P13897093431341560305.Spec : Prop :=
  ∀ n, P13897093431341560305.a n = A376890 (n + 1)

end A376890

/-! ## A376890.P3111666244828063671

`∑[A001097(n+1)*A156872(2*(n+2))]`
-/

namespace A376890.P3111666244828063671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1) * A156872 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376890.P3111666244828063671

namespace A376890

/-- `∑[A001097(n+1)*A156872(2*(n+2))]` -/
def P3111666244828063671.Spec : Prop :=
  ∀ n, P3111666244828063671.a n = A376890 (n + 1)

end A376890

