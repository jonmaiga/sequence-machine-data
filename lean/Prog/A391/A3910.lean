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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A391000: Number of one-sided polyforms with n cells of two types: unit squares and isosceles right triangles whose short sides have unit length. Cells are joined along sides of equal lengths.

The programs for A391000, there is no canonical definition to state claims against.
-/

/-! ## A391000.P12649615127935464743

`A091171(n+1)+A090245(A005117(n+1))`
-/

namespace A391000.P12649615127935464743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091171 (n + 1) + A090245 (A005117 (n + 1)).toNat

end

end A391000.P12649615127935464743

/-!
# A391003: Numbers k such that k is prime and k + 1 is semiperfect and k can be represented as the sum of some subset of the divisors of k + 1.

The programs for A391003, there is no canonical definition to state claims against.
-/

/-! ## A391003.P10429702768305936944

`∩[A085493(n+1), A138837(n+1)]`
-/

namespace A391003.P10429702768305936944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085493 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138837 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P10429702768305936944

/-! ## A391003.P16473386769332298151

`∩[A085498(n+1), A138837(n+1)]`
-/

namespace A391003.P16473386769332298151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138837 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P16473386769332298151

/-! ## A391003.P14169879724929367632

`∩[A085498(n+1), A185208(n+1)]`
-/

namespace A391003.P14169879724929367632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P14169879724929367632

/-! ## A391003.P13291559815509637935

`∩[A085498(n+1), A294277(n+1)]`
-/

namespace A391003.P13291559815509637935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P13291559815509637935

/-! ## A391003.P1084112194168895699

`∩[A085498(n+1), A295584(n+1)]`
-/

namespace A391003.P1084112194168895699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P1084112194168895699

/-! ## A391003.P6409049262874032101

`∩[A085498(n+1), A161790(n+1)]`
-/

namespace A391003.P6409049262874032101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161790 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P6409049262874032101

/-! ## A391003.P7691547024644980231

`∩[A085498(n+1), A143263(n+1)]`
-/

namespace A391003.P7691547024644980231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143263 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P7691547024644980231

/-! ## A391003.P12698245832886153410

`∩[A085498(n+1), A347771(n+1)]`
-/

namespace A391003.P12698245832886153410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P12698245832886153410

/-! ## A391003.P15183351307014702979

`∩[A080765(n+1), A085498(n+1)]`
-/

namespace A391003.P15183351307014702979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P15183351307014702979

/-! ## A391003.P11482132307509936562

`∩[A085498(n+1), A257739(n+1)]`
-/

namespace A391003.P11482132307509936562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257739 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P11482132307509936562

/-! ## A391003.P408355281116341344

`∩[A085498(n+1), A175431(n+1)]`
-/

namespace A391003.P408355281116341344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175431 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P408355281116341344

/-! ## A391003.P983756508743530524

`∩[A085498(n+1), A391250(n+1)]`
-/

namespace A391003.P983756508743530524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391250 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P983756508743530524

/-! ## A391003.P2092639710944386514

`∩[A085498(n+1), A101082(n+1)]`
-/

namespace A391003.P2092639710944386514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P2092639710944386514

/-! ## A391003.P11208846596397818563

`∩[A085498(n+1), A328594(n+1)]`
-/

namespace A391003.P11208846596397818563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P11208846596397818563

/-! ## A391003.P17973824206128444257

`∩[A062289(n+1), A085498(n+1)]`
-/

namespace A391003.P17973824206128444257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062289 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P17973824206128444257

/-! ## A391003.P4602121539041350502

`filter[A085498(n+1), A043545(#)]`
-/

namespace A391003.P4602121539041350502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A043545 (f1 j).toNat = 1) n)

end

end A391003.P4602121539041350502

/-! ## A391003.P14568303842149249425

`filter[A085498(n+1), A267442(#)]`
-/

namespace A391003.P14568303842149249425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267442 (f1 j).toNat = 1) n)

end

end A391003.P14568303842149249425

/-! ## A391003.P16032627087248798778

`∩[A085498(n+1), A133398(n+1)]`
-/

namespace A391003.P16032627087248798778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133398 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P16032627087248798778

/-! ## A391003.P397353486461290923

`∩[A085498(n+1), A138836(n+1)]`
-/

namespace A391003.P397353486461290923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138836 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P397353486461290923

/-! ## A391003.P10439050703059710287

`∩[A085498(n+1), A161155(n+1)]`
-/

namespace A391003.P10439050703059710287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391003.P10439050703059710287

/-!
# A391004: Primes p that can be represented as the sum of distinct nontrivial divisors of p + 1.

The programs for A391004, there is no canonical definition to state claims against.
-/

/-! ## A391004.P5323475820879091866

`∩[A276112(n+1), A391005(n+1)]`
-/

namespace A391004.P5323475820879091866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276112 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391004.P5323475820879091866

/-!
# A391005: Semiperfect primes: p is a semiperfect prime <=> p is prime and p + 1 is semiperfect.

The programs for A391005, there is no canonical definition to state claims against.
-/

/-! ## A391005.P5110740345285121616

`p?[A317048(n+1)]`
-/

namespace A391005.P5110740345285121616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A391005.P5110740345285121616

/-! ## A391005.P12880239583228863586

`filter[A164319(1+n), A043545(#)]`
-/

namespace A391005.P12880239583228863586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164319 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A043545 (f1 j).toNat = 1) n)

end

end A391005.P12880239583228863586

/-! ## A391005.P8826914461624871597

`filter[A317048(1+n), A010051(#)]`
-/

namespace A391005.P8826914461624871597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317048 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A391005.P8826914461624871597

/-! ## A391005.P2910603210028660916

`filter[A317048(n+1), A080339(#)]`
-/

namespace A391005.P2910603210028660916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A391005.P2910603210028660916

/-! ## A391005.P4143116925384578123

`filter[A317048(n+1), A080545(#)]`
-/

namespace A391005.P4143116925384578123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A391005.P4143116925384578123

/-! ## A391005.P2714735078692378963

`filter[A164319(n+1), A267442(#)]`
-/

namespace A391005.P2714735078692378963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267442 (f1 j).toNat = 1) n)

end

end A391005.P2714735078692378963

/-! ## A391005.P5849589096920064661

`filter[A317048(n+1), A171387(#)]`
-/

namespace A391005.P5849589096920064661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A391005.P5849589096920064661

/-! ## A391005.P2697932290263191161

`filter[A317048(n+1), A302777(#)]`
-/

namespace A391005.P2697932290263191161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A391005.P2697932290263191161

/-! ## A391005.P3764612037478773947

`filter[A317048(n+1), A323152(#)]`
-/

namespace A391005.P3764612037478773947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A391005.P3764612037478773947

/-! ## A391005.P11821055414599110979

`filter[A317048(n+1), A323153(#)]`
-/

namespace A391005.P11821055414599110979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317048 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A391005.P11821055414599110979

/-!
# A391007: Prime numbers p that cannot be represented as either the sum of distinct nontrivial divisors of p - 1 or the sum of distinct nontrivial divisors of p + 1.

The programs for A391007, there is no canonical definition to state claims against.
-/

/-! ## A391007.P3231559015897849744

`record[p?[A329335(2*n)]]`
-/

namespace A391007.P3231559015897849744
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329335 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A391007.P3231559015897849744

/-!
# A391009: Number of (undirected) Hamiltonian paths on the 9 X n knight graph.

The programs for A391009, there is no canonical definition to state claims against.
-/

/-! ## A391009.P6328424416880828818

`A390833(A374010(n+1))`
-/

namespace A391009.P6328424416880828818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390833 (A374010 (n + 1)).toNat

end

end A391009.P6328424416880828818

/-!
# A391010: Triangle read by rows: T(n, k) is the maximum number of divisors a number with k distinct and n total prime factors can have.

The programs for A391010, there is no canonical definition to state claims against.
-/

/-! ## A391010.P17824535348109099309

`A091538(n)-A025427(A279991(n))`
-/

namespace A391010.P17824535348109099309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091538 n - A025427 (A279991 n).toNat

end

end A391010.P17824535348109099309

/-!
# A391011: Quartic-full (4-full) Achilles numbers.

The programs for A391011, there is no canonical definition to state claims against.
-/

/-! ## A391011.P17654811287584003437

`∩[A036967(n+1), A052486(n+1)]`
-/

namespace A391011.P17654811287584003437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391011.P17654811287584003437

/-! ## A391011.P8333658309912816861

`∩[A036967(n+1), A388293(n+1)]`
-/

namespace A391011.P8333658309912816861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391011.P8333658309912816861

/-! ## A391011.P12387450504286924543

`∩[A052486(n+1), A372841(n+1)]`
-/

namespace A391011.P12387450504286924543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391011.P12387450504286924543

/-! ## A391011.P12419254969292322440

`∩[A036967(n+1), A391980(n+1)]`
-/

namespace A391011.P12419254969292322440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391980 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391011.P12419254969292322440

/-! ## A391011.P1279640482474544781

`∩[A036967(n+1), A393816(n+1)]`
-/

namespace A391011.P1279640482474544781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393816 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391011.P1279640482474544781

/-!
# A391014: Indices of zeroless primes.

The programs for A391014, the canonical program `A391014.P14223201722542292743` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391014 has offset 1).

The definition of A391014 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7122 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A391014.P13528269181693746114

`A000720(A038618(n+1))`
-/

namespace A391014.P13528269181693746114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A038618 (n + 1)).toNat

end

end A391014.P13528269181693746114

namespace A391014

/-- `A000720(A038618(n+1))` -/
def P13528269181693746114.Spec : Prop :=
  ∀ n, P13528269181693746114.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P14223201722542292743

`record[gcd(n+1, A085974(n+1))]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A391014

/-- `record[gcd(n+1, A085974(n+1))]` -/
def P14223201722542292743.Spec : Prop :=
  ∀ n, (P14223201722542292743.a n : ℤ) = A391014 (n + 1)

theorem P14223201722542292743.correct : P14223201722542292743.Spec := by
  intro n
  simp only [A391014, Nat.add_sub_cancel]

end A391014

/-! ## A391014.P9839911842059604716

`A061395(A038618(1+n))`
-/

namespace A391014.P9839911842059604716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A038618 (1 + n)).toNat

end

end A391014.P9839911842059604716

namespace A391014

/-- `A061395(A038618(1+n))` -/
def P9839911842059604716.Spec : Prop :=
  ∀ n, P9839911842059604716.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P6192492773027424242

`comp[(1-A053666(n+1))*(n+1)]`
-/

namespace A391014.P6192492773027424242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A053666 (n + 1)) * (n + 1 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A391014.P6192492773027424242

namespace A391014

/-- `comp[(1-A053666(n+1))*(n+1)]` -/
def P6192492773027424242.Spec : Prop :=
  ∀ n, (P6192492773027424242.a n : ℤ) = A391014 (n + 1)

end A391014

/-! ## A391014.P10989007539801740118

`A049084(A038618(1+n))`
-/

namespace A391014.P10989007539801740118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A038618 (1 + n)).toNat

end

end A391014.P10989007539801740118

namespace A391014

/-- `A049084(A038618(1+n))` -/
def P10989007539801740118.Spec : Prop :=
  ∀ n, P10989007539801740118.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P7594157443723502667

`record[A003963(A004719(n+1))]`
-/

namespace A391014.P7594157443723502667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A004719 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A391014.P7594157443723502667

namespace A391014

/-- `record[A003963(A004719(n+1))]` -/
def P7594157443723502667.Spec : Prop :=
  ∀ n, P7594157443723502667.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P8118078648737337483

`record[A003963(A052382(n+1))]`
-/

namespace A391014.P8118078648737337483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A052382 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A391014.P8118078648737337483

namespace A391014

/-- `record[A003963(A052382(n+1))]` -/
def P8118078648737337483.Spec : Prop :=
  ∀ n, P8118078648737337483.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P17842321732477465066

`record[A003963(A195943(n+1))]`
-/

namespace A391014.P17842321732477465066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A195943 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A391014.P17842321732477465066

namespace A391014

/-- `record[A003963(A195943(n+1))]` -/
def P17842321732477465066.Spec : Prop :=
  ∀ n, P17842321732477465066.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P16750738022344720045

`record[A056239(A052382(n+2))]`
-/

namespace A391014.P16750738022344720045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A052382 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A391014.P16750738022344720045

namespace A391014

/-- `record[A056239(A052382(n+2))]` -/
def P16750738022344720045.Spec : Prop :=
  ∀ n, P16750738022344720045.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P15696468308714214083

`A056239(∩[A000040(n+1), A052382(n+1)])`
-/

namespace A391014.P15696468308714214083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A391014.P15696468308714214083

namespace A391014

/-- `A056239(∩[A000040(n+1), A052382(n+1)])` -/
def P15696468308714214083.Spec : Prop :=
  ∀ n, P15696468308714214083.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P13253568659012036116

`A139169(∩[A000040(n+1), A195943(n+1)])`
-/

namespace A391014.P13253568659012036116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195943 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139169 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A391014.P13253568659012036116

namespace A391014

/-- `A139169(∩[A000040(n+1), A195943(n+1)])` -/
def P13253568659012036116.Spec : Prop :=
  ∀ n, P13253568659012036116.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P15984794258609914242

`A003963(2*A038618(n+1))`
-/

namespace A391014.P15984794258609914242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (2 * A038618 (n + 1)).toNat

end

end A391014.P15984794258609914242

namespace A391014

/-- `A003963(2*A038618(n+1))` -/
def P15984794258609914242.Spec : Prop :=
  ∀ n, P15984794258609914242.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P15239961874379469527

`A056172(2*A038618(n+1))`
-/

namespace A391014.P15239961874379469527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (2 * A038618 (n + 1)).toNat

end

end A391014.P15239961874379469527

namespace A391014

/-- `A056172(2*A038618(n+1))` -/
def P15239961874379469527.Spec : Prop :=
  ∀ n, P15239961874379469527.a n = A391014 (n + 1)

end A391014

/-! ## A391014.P11977342883016586759

`A316524(4*A038618(n+1))`
-/

namespace A391014.P11977342883016586759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (4 * A038618 (n + 1)).toNat

end

end A391014.P11977342883016586759

namespace A391014

/-- `A316524(4*A038618(n+1))` -/
def P11977342883016586759.Spec : Prop :=
  ∀ n, P11977342883016586759.a n = A391014 (n + 1)

end A391014

/-!
# A391017: Starting values k of Collatz orbits that achieve a new minimum of Product_{j == 4 mod 6 in "3x+1" orbit of k} (j-1)/j.

The programs for A391017, there is no canonical definition to state claims against.
-/

/-! ## A391017.P3543467018070021923

`A117048(n+1)-A006519(A001411(n))`
-/

namespace A391017.P3543467018070021923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117048 (n + 1) - A006519 (A001411 n).toNat

end

end A391017.P3543467018070021923

/-! ## A391017.P16969981857320968021

`A117048(n+1)-A048250(A000244(n))`
-/

namespace A391017.P16969981857320968021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117048 (n + 1) - A048250 (A000244 n).toNat

end

end A391017.P16969981857320968021

/-!
# A391018: a(n) = A006577(A391017(n)).

The programs for A391018, there is no canonical definition to state claims against.
-/

/-! ## A391018.P13614112013710285522

`A006577(A391017(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A391018.P13614112013710285522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (A391017 (n + 1)).toNat

end

end A391018.P13614112013710285522

/-! ## A391018.P3833685284975473342

`A112695(4*A391017(n+1))`
-/

namespace A391018.P3833685284975473342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112695 (4 * A391017 (n + 1)).toNat

end

end A391018.P3833685284975473342

/-! ## A391018.P3624094228389798414

`A139399(4*A391017(n+1))`
-/

namespace A391018.P3624094228389798414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (4 * A391017 (n + 1)).toNat

end

end A391018.P3624094228389798414

/-!
# A391019: The unique set of nine distinct squarefree numbers whose reciprocals add to 1/2, with the property that each number has exactly two distinct prime factors.

The programs for A391019, there is no canonical definition to state claims against.
-/

/-! ## A391019.P808300174946827916

`A320911(A383332(n)+A239141(n+1))`
-/

namespace A391019.P808300174946827916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320911 (A383332 n + A239141 (n + 1)).toNat

end

end A391019.P808300174946827916

/-! ## A391019.P14155463059947442050

`A006881(A187182(3*n+1)+A000045(n))`
-/

namespace A391019.P14155463059947442050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (A187182 (3 * n + 1) + A000045 n).toNat

end

end A391019.P14155463059947442050

/-!
# A391020: Numbers k such that no numbers of the form 1 + (product of k distinct primes of first k+1 primes) are prime.

The programs for A391020, there is no canonical definition to state claims against.
-/

/-! ## A391020.P11728111249231514644

`eq[0, A135715(n+1)]`
-/

namespace A391020.P11728111249231514644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135715 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A391020.P11728111249231514644

/-! ## A391020.P16292235816391205952

`lt[A135715(n+1), A286334(A023416(n))]`
-/

namespace A391020.P16292235816391205952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286334 (A023416 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A391020.P16292235816391205952

/-!
# A391023: Numbers with more than 1 distinct prime factor and whose largest prime factor exponent is 2.

The programs for A391023, the canonical program `A391023.P8301791934320593997` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391023 has offset 1).

The definition of A391023 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9953 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A391023.P8301791934320593997

`filter[A067259(1+n), A355447(#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A391023

/-- `filter[A067259(1+n), A355447(#)]` -/
def P8301791934320593997.Spec : Prop :=
  ∀ n, P8301791934320593997.a n = A391023 (n + 1)

theorem P8301791934320593997.correct : P8301791934320593997.Spec := by
  intro n
  simp only [A391023, Nat.add_sub_cancel]

end A391023

/-! ## A391023.P9121609161909910104

`filter[A342393(n+1), A355447(#)]`
-/

namespace A391023.P9121609161909910104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342393 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A391023.P9121609161909910104

namespace A391023

/-- `filter[A342393(n+1), A355447(#)]` -/
def P9121609161909910104.Spec : Prop :=
  ∀ n, P9121609161909910104.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P10887124419651357739

`filter[A126706(n+1), A212793(#)]`
-/

namespace A391023.P10887124419651357739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A391023.P10887124419651357739

namespace A391023

/-- `filter[A126706(n+1), A212793(#)]` -/
def P10887124419651357739.Spec : Prop :=
  ∀ n, P10887124419651357739.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P16133365246001486711

`filter[A126706(n+1), A359429(#)]`
-/

namespace A391023.P16133365246001486711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A391023.P16133365246001486711

namespace A391023

/-- `filter[A126706(n+1), A359429(#)]` -/
def P16133365246001486711.Spec : Prop :=
  ∀ n, P16133365246001486711.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P18287026332387559102

`∩[A067259(n+1), A126706(n+1)]`
-/

namespace A391023.P18287026332387559102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391023.P18287026332387559102

namespace A391023

/-- `∩[A067259(n+1), A126706(n+1)]` -/
def P18287026332387559102.Spec : Prop :=
  ∀ n, (P18287026332387559102.a n : ℤ) = A391023 (n + 1)

end A391023

/-! ## A391023.P9763138129406195359

`filter[A126706(n+1), A295657(#)]`
-/

namespace A391023.P9763138129406195359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295657 (f1 j).toNat = 1) n)

end

end A391023.P9763138129406195359

namespace A391023

/-- `filter[A126706(n+1), A295657(#)]` -/
def P9763138129406195359.Spec : Prop :=
  ∀ n, P9763138129406195359.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P8173481837337880989

`filter[A058080(n+1), A359429(#)]`
-/

namespace A391023.P8173481837337880989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A391023.P8173481837337880989

namespace A391023

/-- `filter[A058080(n+1), A359429(#)]` -/
def P8173481837337880989.Spec : Prop :=
  ∀ n, P8173481837337880989.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P2719777343292098874

`∩[A058080(n+1), A067259(n+1)]`
-/

namespace A391023.P2719777343292098874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391023.P2719777343292098874

namespace A391023

/-- `∩[A058080(n+1), A067259(n+1)]` -/
def P2719777343292098874.Spec : Prop :=
  ∀ n, (P2719777343292098874.a n : ℤ) = A391023 (n + 1)

end A391023

/-! ## A391023.P13483522361815500617

`filter[A033942(n+1), A359429(#)]`
-/

namespace A391023.P13483522361815500617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A391023.P13483522361815500617

namespace A391023

/-- `filter[A033942(n+1), A359429(#)]` -/
def P13483522361815500617.Spec : Prop :=
  ∀ n, P13483522361815500617.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P11992304646613862928

`filter[A111087(n+1), A359429(#)]`
-/

namespace A391023.P11992304646613862928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A391023.P11992304646613862928

namespace A391023

/-- `filter[A111087(n+1), A359429(#)]` -/
def P11992304646613862928.Spec : Prop :=
  ∀ n, P11992304646613862928.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P8818058654882934498

`∩[A033942(n+1), A067259(n+1)]`
-/

namespace A391023.P8818058654882934498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033942 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391023.P8818058654882934498

namespace A391023

/-- `∩[A033942(n+1), A067259(n+1)]` -/
def P8818058654882934498.Spec : Prop :=
  ∀ n, (P8818058654882934498.a n : ℤ) = A391023 (n + 1)

end A391023

/-! ## A391023.P685798832728174232

`∩[A067259(n+1), A111087(n+1)]`
-/

namespace A391023.P685798832728174232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391023.P685798832728174232

namespace A391023

/-- `∩[A067259(n+1), A111087(n+1)]` -/
def P685798832728174232.Spec : Prop :=
  ∀ n, (P685798832728174232.a n : ℤ) = A391023 (n + 1)

end A391023

/-! ## A391023.P10959784779162299553

`filter[A123240(n+1), A359429(#)]`
-/

namespace A391023.P10959784779162299553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123240 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A391023.P10959784779162299553

namespace A391023

/-- `filter[A123240(n+1), A359429(#)]` -/
def P10959784779162299553.Spec : Prop :=
  ∀ n, P10959784779162299553.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P313489071422565433

`∩[A067259(n+1), A123240(n+1)]`
-/

namespace A391023.P313489071422565433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391023.P313489071422565433

namespace A391023

/-- `∩[A067259(n+1), A123240(n+1)]` -/
def P313489071422565433.Spec : Prop :=
  ∀ n, (P313489071422565433.a n : ℤ) = A391023 (n + 1)

end A391023

/-! ## A391023.P15442690788801166994

`filter[A390289(n+1), A087049(#)]`
-/

namespace A391023.P15442690788801166994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A391023.P15442690788801166994

namespace A391023

/-- `filter[A390289(n+1), A087049(#)]` -/
def P15442690788801166994.Spec : Prop :=
  ∀ n, P15442690788801166994.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P5351044701863393101

`filter[A390289(n+1), A353470(#)]`
-/

namespace A391023.P5351044701863393101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353470 (f1 j).toNat = 1) n)

end

end A391023.P5351044701863393101

namespace A391023

/-- `filter[A390289(n+1), A353470(#)]` -/
def P5351044701863393101.Spec : Prop :=
  ∀ n, P5351044701863393101.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P967933347131287495

`filter[A390289(n+1), A355447(#)]`
-/

namespace A391023.P967933347131287495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A391023.P967933347131287495

namespace A391023

/-- `filter[A390289(n+1), A355447(#)]` -/
def P967933347131287495.Spec : Prop :=
  ∀ n, P967933347131287495.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P10880074060342506304

`filter[A390289(n+1), A359429(#)]`
-/

namespace A391023.P10880074060342506304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A391023.P10880074060342506304

namespace A391023

/-- `filter[A390289(n+1), A359429(#)]` -/
def P10880074060342506304.Spec : Prop :=
  ∀ n, P10880074060342506304.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P13992027290335859976

`filter[A377880(n+1), A355447(#)]`
-/

namespace A391023.P13992027290335859976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377880 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A391023.P13992027290335859976

namespace A391023

/-- `filter[A377880(n+1), A355447(#)]` -/
def P13992027290335859976.Spec : Prop :=
  ∀ n, P13992027290335859976.a n = A391023 (n + 1)

end A391023

/-! ## A391023.P16264826112870748960

`filter[A100959(n+1), A359429(#)]`
-/

namespace A391023.P16264826112870748960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A391023.P16264826112870748960

namespace A391023

/-- `filter[A100959(n+1), A359429(#)]` -/
def P16264826112870748960.Spec : Prop :=
  ∀ n, P16264826112870748960.a n = A391023 (n + 1)

end A391023

/-!
# A391024: Classification of numbers predicated according to prime powers, squarefree, powerful, and perfect powers.

The programs for A391024, there is no canonical definition to state claims against.
-/

/-! ## A391024.P1429012306245133643

`A182850(round(sqrt(A124768(3*n+1)+n²)))`
-/

namespace A391024.P1429012306245133643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (SequenceMachineLib.roundAway (Real.sqrt (A124768 (3 * n + 1) + (n ^ 2 : ℤ) : ℝ))).toNat

end

end A391024.P1429012306245133643

/-! ## A391024.P17260578777091908821

`A323014(floor(A018247(n)/A015898(3*(n+1)))+n)`
-/

namespace A391024.P17260578777091908821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (⌊(A018247 n : ℚ) / (A015898 (3 * (n + 1)) : ℚ)⌋ + (n : ℤ)).toNat

end

end A391024.P17260578777091908821

/-! ## A391024.P3375000357530056343

`A389146(A103314(n))`
-/

namespace A391024.P3375000357530056343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389146 (A103314 n).toNat

end

end A391024.P3375000357530056343

/-! ## A391024.P11487280067002920028

`A323014(∏{d}[n, #])`
-/

namespace A391024.P11487280067002920028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (∏ d ∈ Nat.divisors (f1 n), d)

end

end A391024.P11487280067002920028

/-! ## A391024.P8832482111462355404

`A341596(∏{d}[n, #])`
-/

namespace A391024.P8832482111462355404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341596 (∏ d ∈ Nat.divisors (f1 n), d)

end

end A391024.P8832482111462355404

/-!
# A391025: Odd numbers that are neither powerful nor squarefree.

The programs for A391025, the canonical program `A391025.P15150800664500928125` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391025 has offset 1).

The definition of A391025 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6012 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A391025.P15150800664500928125

`filter[2*n+1, A389905(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A391025

/-- `filter[2*n+1, A389905(#)]` -/
def P15150800664500928125.Spec : Prop :=
  ∀ n, (P15150800664500928125.a n : ℤ) = A391025 (n + 1)

theorem P15150800664500928125.correct : P15150800664500928125.Spec := by
  intro n
  simp only [A391025, Nat.add_sub_cancel]

end A391025

/-! ## A391025.P1657421403899358611

`∩[2*n+1, A386294(n+1)]`
-/

namespace A391025.P1657421403899358611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386294 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P1657421403899358611

namespace A391025

/-- `∩[2*n+1, A386294(n+1)]` -/
def P1657421403899358611.Spec : Prop :=
  ∀ n, (P1657421403899358611.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P192532499643544699

`∩[2*n+1, A387919(n+1)]`
-/

namespace A391025.P192532499643544699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387919 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P192532499643544699

namespace A391025

/-- `∩[2*n+1, A387919(n+1)]` -/
def P192532499643544699.Spec : Prop :=
  ∀ n, (P192532499643544699.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P3663565056825566751

`filter[A332785(n+1), #%2]`
-/

namespace A391025.P3663565056825566751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A391025.P3663565056825566751

namespace A391025

/-- `filter[A332785(n+1), #%2]` -/
def P3663565056825566751.Spec : Prop :=
  ∀ n, P3663565056825566751.a n = A391025 (n + 1)

end A391025

/-! ## A391025.P1540834029612185788

`∩[A053850(n+1), A332785(n+1)]`
-/

namespace A391025.P1540834029612185788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053850 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P1540834029612185788

namespace A391025

/-- `∩[A053850(n+1), A332785(n+1)]` -/
def P1540834029612185788.Spec : Prop :=
  ∀ n, (P1540834029612185788.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P2830584904348577083

`∩[A082686(n+1), A317616(n+1)]`
-/

namespace A391025.P2830584904348577083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317616 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P2830584904348577083

namespace A391025

/-- `∩[A082686(n+1), A317616(n+1)]` -/
def P2830584904348577083.Spec : Prop :=
  ∀ n, (P2830584904348577083.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P17783727880025346760

`∩[A082686(n+1), A332785(n+1)]`
-/

namespace A391025.P17783727880025346760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082686 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P17783727880025346760

namespace A391025

/-- `∩[A082686(n+1), A332785(n+1)]` -/
def P17783727880025346760.Spec : Prop :=
  ∀ n, (P17783727880025346760.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P3519104477225417483

`∩[A061346(n+1), A332785(n+1)]`
-/

namespace A391025.P3519104477225417483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061346 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P3519104477225417483

namespace A391025

/-- `∩[A061346(n+1), A332785(n+1)]` -/
def P3519104477225417483.Spec : Prop :=
  ∀ n, (P3519104477225417483.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P5121299842393511274

`∩[A014076(n+1), A332785(n+1)]`
-/

namespace A391025.P5121299842393511274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P5121299842393511274

namespace A391025

/-- `∩[A014076(n+1), A332785(n+1)]` -/
def P5121299842393511274.Spec : Prop :=
  ∀ n, (P5121299842393511274.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P13282657880432921244

`∩[A071904(n+1), A332785(n+1)]`
-/

namespace A391025.P13282657880432921244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P13282657880432921244

namespace A391025

/-- `∩[A071904(n+1), A332785(n+1)]` -/
def P13282657880432921244.Spec : Prop :=
  ∀ n, (P13282657880432921244.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P6853955573026506820

`∩[A327922(n+1), A332785(n+1)]`
-/

namespace A391025.P6853955573026506820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327922 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P6853955573026506820

namespace A391025

/-- `∩[A327922(n+1), A332785(n+1)]` -/
def P6853955573026506820.Spec : Prop :=
  ∀ n, (P6853955573026506820.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P16915327799650223078

`∩[A216848(n+1), A332785(n+1)]`
-/

namespace A391025.P16915327799650223078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216848 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P16915327799650223078

namespace A391025

/-- `∩[A216848(n+1), A332785(n+1)]` -/
def P16915327799650223078.Spec : Prop :=
  ∀ n, (P16915327799650223078.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P6005235920279301382

`∩[A255763(n+1), A332785(n+1)]`
-/

namespace A391025.P6005235920279301382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P6005235920279301382

namespace A391025

/-- `∩[A255763(n+1), A332785(n+1)]` -/
def P6005235920279301382.Spec : Prop :=
  ∀ n, (P6005235920279301382.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P13380941170451771180

`∩[A193071(n+1), A332785(n+1)]`
-/

namespace A391025.P13380941170451771180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P13380941170451771180

namespace A391025

/-- `∩[A193071(n+1), A332785(n+1)]` -/
def P13380941170451771180.Spec : Prop :=
  ∀ n, (P13380941170451771180.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P4907747506499617998

`∩[A305635(n+1), A317616(n+1)]`
-/

namespace A391025.P4907747506499617998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305635 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317616 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P4907747506499617998

namespace A391025

/-- `∩[A305635(n+1), A317616(n+1)]` -/
def P4907747506499617998.Spec : Prop :=
  ∀ n, (P4907747506499617998.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P17001881491068905043

`∩[A088828(n+1), A317616(n+1)]`
-/

namespace A391025.P17001881491068905043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088828 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317616 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P17001881491068905043

namespace A391025

/-- `∩[A088828(n+1), A317616(n+1)]` -/
def P17001881491068905043.Spec : Prop :=
  ∀ n, (P17001881491068905043.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P5058808366306548847

`∩[A088828(n+1), A332785(n+1)]`
-/

namespace A391025.P5058808366306548847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088828 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P5058808366306548847

namespace A391025

/-- `∩[A088828(n+1), A332785(n+1)]` -/
def P5058808366306548847.Spec : Prop :=
  ∀ n, (P5058808366306548847.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P8723189238516170834

`∩[A004276(n), A332785(n+1)]`
-/

namespace A391025.P8723189238516170834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004276 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P8723189238516170834

namespace A391025

/-- `∩[A004276(n), A332785(n+1)]` -/
def P8723189238516170834.Spec : Prop :=
  ∀ n, (P8723189238516170834.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P13996991947083769941

`∩[A088948(n+1), A332785(n+1)]`
-/

namespace A391025.P13996991947083769941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P13996991947083769941

namespace A391025

/-- `∩[A088948(n+1), A332785(n+1)]` -/
def P13996991947083769941.Spec : Prop :=
  ∀ n, (P13996991947083769941.a n : ℤ) = A391025 (n + 1)

end A391025

/-! ## A391025.P15841887006740511200

`∩[A256421(n+1), A332785(n+1)]`
-/

namespace A391025.P15841887006740511200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256421 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391025.P15841887006740511200

namespace A391025

/-- `∩[A256421(n+1), A332785(n+1)]` -/
def P15841887006740511200.Spec : Prop :=
  ∀ n, (P15841887006740511200.a n : ℤ) = A391025 (n + 1)

end A391025

/-!
# A391026: Even numbers that are neither powerful nor squarefree.

The programs for A391026, the canonical program `A391026.P7612980702264081441` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391026 has offset 1).

The definition of A391026 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7629 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A391026.P532229142408414006

`filter[2*(1+n), A389905(#)]`
-/

namespace A391026.P532229142408414006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j) = 1) n)

end

end A391026.P532229142408414006

namespace A391026

/-- `filter[2*(1+n), A389905(#)]` -/
def P532229142408414006.Spec : Prop :=
  ∀ n, (P532229142408414006.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P11932497543005126458

`lt[(n+1)%2, A389905(n+1)]+1`
-/

namespace A391026.P11932497543005126458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389905 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A391026.P11932497543005126458

namespace A391026

/-- `lt[(n+1)%2, A389905(n+1)]+1` -/
def P11932497543005126458.Spec : Prop :=
  ∀ n, (P11932497543005126458.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P7335251908862817759

`∩[2*n, A332785(n+1)]`
-/

namespace A391026.P7335251908862817759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391026.P7335251908862817759

namespace A391026

/-- `∩[2*n, A332785(n+1)]` -/
def P7335251908862817759.Spec : Prop :=
  ∀ n, (P7335251908862817759.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P7612980702264081441

`filter[A332785(n+1), A354034(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A391026

/-- `filter[A332785(n+1), A354034(#)]` -/
def P7612980702264081441.Spec : Prop :=
  ∀ n, P7612980702264081441.a n = A391026 (n + 1)

theorem P7612980702264081441.correct : P7612980702264081441.Spec := by
  intro n
  simp only [A391026, Nat.add_sub_cancel]

end A391026

/-! ## A391026.P6543111260074474934

`∩[A332785(n+1), A020739(n)]`
-/

namespace A391026.P6543111260074474934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391026.P6543111260074474934

namespace A391026

/-- `∩[A332785(n+1), A020739(n)]` -/
def P6543111260074474934.Spec : Prop :=
  ∀ n, (P6543111260074474934.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P4342363285314043320

`∩[A332785(n+1), A020744(n)]`
-/

namespace A391026.P4342363285314043320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020744 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391026.P4342363285314043320

namespace A391026

/-- `∩[A332785(n+1), A020744(n)]` -/
def P4342363285314043320.Spec : Prop :=
  ∀ n, (P4342363285314043320.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P14971437172812045333

`filter[A332785(n+1), A019426(#)]`
-/

namespace A391026.P14971437172812045333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A019426 (f1 j).toNat = 1) n)

end

end A391026.P14971437172812045333

namespace A391026

/-- `filter[A332785(n+1), A019426(#)]` -/
def P14971437172812045333.Spec : Prop :=
  ∀ n, P14971437172812045333.a n = A391026 (n + 1)

end A391026

/-! ## A391026.P5110307432559814513

`filter[A332785(n+1), A084360(#)]`
-/

namespace A391026.P5110307432559814513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A084360 (f1 j).toNat = 1) n)

end

end A391026.P5110307432559814513

namespace A391026

/-- `filter[A332785(n+1), A084360(#)]` -/
def P5110307432559814513.Spec : Prop :=
  ∀ n, P5110307432559814513.a n = A391026 (n + 1)

end A391026

/-! ## A391026.P4387105518899097721

`eq[A010712(n), A391024(n)]`
-/

namespace A391026.P4387105518899097721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010712 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A391026.P4387105518899097721

namespace A391026

/-- `eq[A010712(n), A391024(n)]` -/
def P4387105518899097721.Spec : Prop :=
  ∀ n, (P4387105518899097721.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P7822208166542438741

`eq[A010713(n), A391024(n)]`
-/

namespace A391026.P7822208166542438741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010713 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A391026.P7822208166542438741

namespace A391026

/-- `eq[A010713(n), A391024(n)]` -/
def P7822208166542438741.Spec : Prop :=
  ∀ n, (P7822208166542438741.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P11163255385012100862

`eq[A010714(n), A391024(n)]`
-/

namespace A391026.P11163255385012100862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010714 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A391026.P11163255385012100862

namespace A391026

/-- `eq[A010714(n), A391024(n)]` -/
def P11163255385012100862.Spec : Prop :=
  ∀ n, (P11163255385012100862.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P2766866653726195489

`eq[A010715(n), A391024(n)]`
-/

namespace A391026.P2766866653726195489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010715 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A391026.P2766866653726195489

namespace A391026

/-- `eq[A010715(n), A391024(n)]` -/
def P2766866653726195489.Spec : Prop :=
  ∀ n, (P2766866653726195489.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P18232006593472243595

`eq[A059132(n), A391024(n)]`
-/

namespace A391026.P18232006593472243595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059132 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A391026.P18232006593472243595

namespace A391026

/-- `eq[A059132(n), A391024(n)]` -/
def P18232006593472243595.Spec : Prop :=
  ∀ n, (P18232006593472243595.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P13284564762348100229

`eq[A059139(n), A391024(n)]`
-/

namespace A391026.P13284564762348100229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059139 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A391026.P13284564762348100229

namespace A391026

/-- `eq[A059139(n), A391024(n)]` -/
def P13284564762348100229.Spec : Prop :=
  ∀ n, (P13284564762348100229.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P16385070234163167192

`eq[A059152(n), A391024(n)]`
-/

namespace A391026.P16385070234163167192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059152 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A391026.P16385070234163167192

namespace A391026

/-- `eq[A059152(n), A391024(n)]` -/
def P16385070234163167192.Spec : Prop :=
  ∀ n, (P16385070234163167192.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P9592172405247388679

`eq[A266447(n), A391024(n)]`
-/

namespace A391026.P9592172405247388679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266447 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391024 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A391026.P9592172405247388679

namespace A391026

/-- `eq[A266447(n), A391024(n)]` -/
def P9592172405247388679.Spec : Prop :=
  ∀ n, (P9592172405247388679.a n : ℤ) = A391026 (n + 1)

end A391026

/-! ## A391026.P4871747355411241971

`filter[A332785(n+1), A000034(#)]`
-/

namespace A391026.P4871747355411241971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000034 (f1 j).toNat = 1) n)

end

end A391026.P4871747355411241971

namespace A391026

/-- `filter[A332785(n+1), A000034(#)]` -/
def P4871747355411241971.Spec : Prop :=
  ∀ n, P4871747355411241971.a n = A391026 (n + 1)

end A391026

/-! ## A391026.P5166623827949050439

`filter[A332785(n+1), A033999(#)]`
-/

namespace A391026.P5166623827949050439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A033999 (f1 j).toNat = 1) n)

end

end A391026.P5166623827949050439

namespace A391026

/-- `filter[A332785(n+1), A033999(#)]` -/
def P5166623827949050439.Spec : Prop :=
  ∀ n, P5166623827949050439.a n = A391026 (n + 1)

end A391026

/-! ## A391026.P10096616276330170725

`filter[A332785(n+1), A059841(#)]`
-/

namespace A391026.P10096616276330170725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A391026.P10096616276330170725

namespace A391026

/-- `filter[A332785(n+1), A059841(#)]` -/
def P10096616276330170725.Spec : Prop :=
  ∀ n, P10096616276330170725.a n = A391026 (n + 1)

end A391026

/-!
# A391027: Number of tetrahedra in the n X n white bishop graph.

The programs for A391027, the canonical program `A391027.P9511795967540376643` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391027 has offset 1).

The definition of A391027 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391027.P9511795967540376643

`ogf((x^3+2x^4+16x^5+6x^6+7x^7)/(1-2x-3x^2+8x^3+2x^4-12x^5+2x^6+8x^7-3x^8-2x^9+x^10))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391027

/-- `ogf((x^3+2x^4+16x^5+6x^6+7x^7)/(1-2x-3x^2+8x^3+2x^4-12x^5+2x^6+8x^7-3x^8-2x^9+x^10))` -/
def P9511795967540376643.Spec : Prop :=
  ∀ n, P9511795967540376643.a n = A391027 (n + 1)

theorem P9511795967540376643.correct : P9511795967540376643.Spec := by
  intro n
  simp only [A391027, Nat.add_sub_cancel]

end A391027

/-!
# A391029: Expansion of g/(1 - x^3*g), where g = 1+x*g^2 is the g.f. of A000108.

The programs for A391029, there is no canonical definition to state claims against.
-/

/-! ## A391029.P15424086732826144808

`A220658(A119254(n))`
-/

namespace A391029.P15424086732826144808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220658 (A119254 n).toNat

end

end A391029.P15424086732826144808

/-! ## A391029.P4175917557076749849

`A023190(A148989(n))`
-/

namespace A391029.P4175917557076749849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023190 (A148989 n).toNat

end

end A391029.P4175917557076749849

/-! ## A391029.P6890704154469756895

`A337125(A036675(n))`
-/

namespace A391029.P6890704154469756895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337125 (A036675 n).toNat

end

end A391029.P6890704154469756895

/-!
# A391030: Expansion of g/(1 - x^4*g), where g = 1+x*g^2 is the g.f. of A000108.

The programs for A391030, there is no canonical definition to state claims against.
-/

/-! ## A391030.P2848878709091604307

`A360274(n)-A085982(A260381(3*(n+1)))`
-/

namespace A391030.P2848878709091604307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360274 n - A085982 (A260381 (3 * (n + 1))).toNat

end

end A391030.P2848878709091604307

/-! ## A391030.P14504441918914305582

`A071742(A004880(n+1))`
-/

namespace A391030.P14504441918914305582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071742 (A004880 (n + 1)).toNat

end

end A391030.P14504441918914305582

/-!
# A391031: Expansion of g/(1 - x^3*g^2), where g = 1+x*g^2 is the g.f. of A000108.

The programs for A391031, there is no canonical definition to state claims against.
-/

/-! ## A391031.P4911285252058954173

`A289133(A080938(n))+A000108(n)`
-/

namespace A391031.P4911285252058954173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289133 (A080938 n).toNat + A000108 n

end

end A391031.P4911285252058954173

/-! ## A391031.P12966895656591945888

`xor(A327695(A214899(n)), A356783(n))`
-/

namespace A391031.P12966895656591945888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A327695 (A214899 n).toNat) (A356783 n)

end

end A391031.P12966895656591945888

/-! ## A391031.P14209009584086889198

`A265187(A287383(n+1)+A000108(n))`
-/

namespace A391031.P14209009584086889198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265187 (A287383 (n + 1) + A000108 n).toNat

end

end A391031.P14209009584086889198

/-! ## A391031.P4394314829965733683

`A288315(A000108(n)%A002080(n+2))`
-/

namespace A391031.P4394314829965733683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288315 (Int.tmod (A000108 n) (A002080 (n + 2))).toNat

end

end A391031.P4394314829965733683

/-!
# A391032: Expansion of g/(1 - x^4*g^2), where g = 1+x*g^2 is the g.f. of A000108.

The programs for A391032, there is no canonical definition to state claims against.
-/

/-! ## A391032.P9352529757445442239

`A135665(A000088(n))+A000108(n)`
-/

namespace A391032.P9352529757445442239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135665 (A000088 n).toNat + A000108 n

end

end A391032.P9352529757445442239

/-! ## A391032.P4467549368547190448

`A148354(A073788(n))`
-/

namespace A391032.P4467549368547190448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148354 (A073788 n).toNat

end

end A391032.P4467549368547190448

/-! ## A391032.P1098235251625551314

`A187041(A079225(n))`
-/

namespace A391032.P1098235251625551314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187041 (A079225 n).toNat

end

end A391032.P1098235251625551314

/-!
# A391033: Expansion of g/(1 - x^3*g^3), where g = 1+x*g^2 is the g.f. of A000108.

The programs for A391033, the canonical program `A391033.P7879007244763992493` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391033 has offset 0).

The definition of A391033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391033.P7879007244763992493

`1/(n+1)*∑{#}[floor(n/3), (3*#+1)*C(2*n-3*#, n)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391033

/-- `1/(n+1)*∑{#}[floor(n/3), (3*#+1)*C(2*n-3*#, n)]` -/
def P7879007244763992493.Spec : Prop :=
  ∀ n, P7879007244763992493.a n = (A391033 n : ℚ)

end A391033

/-! ## A391033.P9664008949472948865

`2*A105872(n)-A390702(n)`
-/

namespace A391033.P9664008949472948865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A105872 n - A390702 n

end

end A391033.P9664008949472948865

namespace A391033

/-- `2*A105872(n)-A390702(n)` -/
def P9664008949472948865.Spec : Prop :=
  ∀ n, P9664008949472948865.a n = A391033 n

end A391033

/-! ## A391033.P16657225221979701902

`A004277(∑{#}[n, (-3)^#*C(2*n+#+3, n-#)])-A390702(n)`
-/

namespace A391033.P16657225221979701902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (∑ k ∈ Finset.range (f1 n + 1), (-3) ^ k * (Nat.choose (2 * n + k + 3) ((n : ℤ) - (k : ℤ)).toNat : ℤ)).toNat - A390702 n

end

end A391033.P16657225221979701902

namespace A391033

/-- `A004277(∑{#}[n, (-3)^#*C(2*n+#+3, n-#)])-A390702(n)` -/
def P16657225221979701902.Spec : Prop :=
  ∀ n, P16657225221979701902.a n = A391033 n

end A391033

/-! ## A391033.P16202712479309801043

`A004277(A118923((2*n+1)²-2*n²))-∑{#}[n, (-3)^#*C(2*n+#+4, n-#)]`
-/

namespace A391033.P16202712479309801043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A118923 ((2 * n + 1) ^ 2 - 2 * n ^ 2)).toNat - ∑ k ∈ Finset.range (f1 n + 1), (-3) ^ k * (Nat.choose (2 * n + k + 4) ((n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A391033.P16202712479309801043

namespace A391033

/-- `A004277(A118923((2*n+1)²-2*n²))-∑{#}[n, (-3)^#*C(2*n+#+4, n-#)]` -/
def P16202712479309801043.Spec : Prop :=
  ∀ n, P16202712479309801043.a n = A391033 n

end A391033

/-!
# A391034: Expansion of g/(1 - x^4*g^3), where g = 1+x*g^2 is the g.f. of A000108.

The programs for A391034, there is no canonical definition to state claims against.
-/

/-! ## A391034.P10053485676626728516

`A037918(A148302(n))`
-/

namespace A391034.P10053485676626728516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037918 (A148302 n).toNat

end

end A391034.P10053485676626728516

/-! ## A391034.P7415397521082849127

`A239161(A291190(n+1))`
-/

namespace A391034.P7415397521082849127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239161 (A291190 (n + 1)).toNat

end

end A391034.P7415397521082849127

/-! ## A391034.P15364621178078142912

`A083382(A280740(n+1)+A033453(n))`
-/

namespace A391034.P15364621178078142912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083382 (A280740 (n + 1) + A033453 n).toNat

end

end A391034.P15364621178078142912

/-!
# A391035: Expansion of g/(1 - x^4*g^4), where g = 1+x*g^2 is the g.f. of A000108.

The programs for A391035, the canonical program `A391035.P4968607742076271102` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391035 has offset 0).

The definition of A391035 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391035.P4968607742076271102

`1/(n+1)*∑{#}[floor(n/4), (4*#+1)*C(2*n-4*#, n)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391035

/-- `1/(n+1)*∑{#}[floor(n/4), (4*#+1)*C(2*n-4*#, n)]` -/
def P4968607742076271102.Spec : Prop :=
  ∀ n, P4968607742076271102.a n = (A391035 n : ℚ)

end A391035

/-! ## A391035.P9059309568858237466

`A172513(a(n-1))+1` with `a(0)=1, a(1)=1`
-/

namespace A391035.P9059309568858237466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A172513 (a (n - 1)).toNat + 1

end

end A391035.P9059309568858237466

namespace A391035

/-- `A172513(a(n-1))+1` -/
def P9059309568858237466.Spec : Prop :=
  ∀ n, P9059309568858237466.a n = A391035 n

end A391035

/-! ## A391035.P11421375920959641150

`A023193(A350717(n))`
-/

namespace A391035.P11421375920959641150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A350717 n).toNat

end

end A391035.P11421375920959641150

namespace A391035

/-- `A023193(A350717(n))` -/
def P11421375920959641150.Spec : Prop :=
  ∀ n, P11421375920959641150.a n = A391035 n

end A391035

/-!
# A391036: Expansion of g/(1 - x^2*g^5), where g = 1+x*g^2 is the g.f. of A000108.

The programs for A391036, the canonical program `A391036.P12089055954902736063` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391036 has offset 0).

The definition of A391036 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391036.P12089055954902736063

`∑{#}[floor(n/2), (5*#+1)*C(2*n+#+1, n-2*#)/(2*n+#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391036

/-- `∑{#}[floor(n/2), (5*#+1)*C(2*n+#+1, n-2*#)/(2*n+#+1)]` -/
def P12089055954902736063.Spec : Prop :=
  ∀ n, P12089055954902736063.a n = (A391036 n : ℚ)

end A391036

/-! ## A391036.P5511235850817493081

`A110656(A246986(n))`
-/

namespace A391036.P5511235850817493081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A246986 n).toNat

end

end A391036.P5511235850817493081

namespace A391036

/-- `A110656(A246986(n))` -/
def P5511235850817493081.Spec : Prop :=
  ∀ n, P5511235850817493081.a n = A391036 n

end A391036

/-! ## A391036.P14671464498727347630

`A316964(A149359(n))`
-/

namespace A391036.P14671464498727347630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316964 (A149359 n).toNat

end

end A391036.P14671464498727347630

namespace A391036

/-- `A316964(A149359(n))` -/
def P14671464498727347630.Spec : Prop :=
  ∀ n, P14671464498727347630.a n = A391036 n

end A391036

/-!
# A391042: Row lengths of A391041.

The programs for A391042, there is no canonical definition to state claims against.
-/

/-! ## A391042.P15247410283270647689

`val(A322312(A382154(2*(n+1))), 2)`
-/

namespace A391042.P15247410283270647689
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A322312 (A382154 (2 * (n + 1))).toNat).toNat 2

end

end A391042.P15247410283270647689

/-!
# A391043: Triangle read by rows: T(n,k) is the number of i <= n such that A020481(i) = prime(k).

The programs for A391043, there is no canonical definition to state claims against.
-/

/-! ## A391043.P12719875184011576281

`A003114(∑{e}[A347940(3*(n+1)), #])`
-/

namespace A391043.P12719875184011576281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347940 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003114 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A391043.P12719875184011576281

/-! ## A391043.P1804468601719243828

`A384157(A236104(n+1)+A008619(n+1))`
-/

namespace A391043.P1804468601719243828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384157 (A236104 (n + 1) + A008619 (n + 1)).toNat

end

end A391043.P1804468601719243828

/-! ## A391043.P2057236122089285901

`A070939(C(A000009(n), A059365(3*n+2)))`
-/

namespace A391043.P2057236122089285901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (Nat.choose (A000009 n).toNat (A059365 (3 * n + 2)).toNat)

end

end A391043.P2057236122089285901

/-!
# A391045: Triangle read by rows: T(n,k) = binomial(n+1,k+1)*binomial(2*n-k+1,k)/(n+1), 0<=k<=n.

The programs for A391045, the canonical program `A391045.P6027820538757814092` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391045 has offset 0).

The definition of A391045 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391045.P6027820538757814092

`C(row(n)+1, col(n)+1)*C(2*row(n)-col(n)+1, col(n))/(row(n)+1)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391045

/-- `C(row(n)+1, col(n)+1)*C(2*row(n)-col(n)+1, col(n))/(row(n)+1)` -/
def P6027820538757814092.Spec : Prop :=
  ∀ n, P6027820538757814092.a n = (A391045 n : ℚ)

end A391045

/-!
# A391046: Triangle read by rows: T(n,k) = binomial(n+1,k+1) * binomial(3*n-2*k+1,k) / (n+1), 0<=k<=n.

The programs for A391046, the canonical program `A391046.P3783400287908323432` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391046 has offset 0).

The definition of A391046 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391046.P3783400287908323432

`C(row(n)+1, col(n)+1)*C(3*row(n)-2*col(n)+1, col(n))/(row(n)+1)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391046

/-- `C(row(n)+1, col(n)+1)*C(3*row(n)-2*col(n)+1, col(n))/(row(n)+1)` -/
def P3783400287908323432.Spec : Prop :=
  ∀ n, P3783400287908323432.a n = (A391046 n : ℚ)

end A391046

/-!
# A391047: Triangle read by rows: T(n,k) = binomial(n+1,k+1) * binomial(4*n-3*k+1,k) / (n+1), 0<=k<=n.

The programs for A391047, the canonical program `A391047.P8670866521005716276` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391047 has offset 0).

The definition of A391047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391047.P8670866521005716276

`C(row(n)+1, col(n)+1)*C(4*row(n)-3*col(n)+1, col(n))/(row(n)+1)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391047

/-- `C(row(n)+1, col(n)+1)*C(4*row(n)-3*col(n)+1, col(n))/(row(n)+1)` -/
def P8670866521005716276.Spec : Prop :=
  ∀ n, P8670866521005716276.a n = (A391047 n : ℚ)

end A391047

/-!
# A391048: Triangle read by rows: T(n,k) = binomial(n+1,k+1) * binomial(5*n-4*k+1,k) / (n+1), 0<=k<=n.

The programs for A391048, the canonical program `A391048.P8262913611129230581` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391048 has offset 0).

The definition of A391048 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391048.P8262913611129230581

`C(row(n)+1, col(n)+1)*C(5*row(n)-4*col(n)+1, col(n))/(row(n)+1)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391048

/-- `C(row(n)+1, col(n)+1)*C(5*row(n)-4*col(n)+1, col(n))/(row(n)+1)` -/
def P8262913611129230581.Spec : Prop :=
  ∀ n, P8262913611129230581.a n = (A391048 n : ℚ)

end A391048

/-! ## A391048.P3031467500161872221

`A115180(A109001(n))`
-/

namespace A391048.P3031467500161872221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115180 (A109001 n).toNat

end

end A391048.P3031467500161872221

namespace A391048

/-- `A115180(A109001(n))` -/
def P3031467500161872221.Spec : Prop :=
  ∀ n, P3031467500161872221.a n = A391048 n

end A391048

/-!
# A391049: Primes p such that p^2 - 4*q*r = s^2, where q, r are primes and s > 0.

The programs for A391049, the canonical program `A391049.P16899425426740408334` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391049 has offset 1).

The definition of A391049 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A391049.P16899425426740408334

`∪[A005385(n+1), A006512(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A391049

/-- `∪[A005385(n+1), A006512(n+1)]` -/
def P16899425426740408334.Spec : Prop :=
  ∀ n, (P16899425426740408334.a n : ℤ) = A391049 (n + 1)

theorem P16899425426740408334.correct : P16899425426740408334.Spec := by
  intro n
  simp only [A391049, Nat.add_sub_cancel]

end A391049

/-! ## A391049.P16969189136737818758

`∪[A005385(n+1), A172057(n+1)]`
-/

namespace A391049.P16969189136737818758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A391049.P16969189136737818758

namespace A391049

/-- `∪[A005385(n+1), A172057(n+1)]` -/
def P16969189136737818758.Spec : Prop :=
  ∀ n, (P16969189136737818758.a n : ℤ) = A391049 (n + 1)

end A391049

/-! ## A391049.P2174950156703227645

`∪[A014574(n+1), A077065(n+1)]+1`
-/

namespace A391049.P2174950156703227645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077065 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A391049.P2174950156703227645

namespace A391049

/-- `∪[A014574(n+1), A077065(n+1)]+1` -/
def P2174950156703227645.Spec : Prop :=
  ∀ n, (P2174950156703227645.a n : ℤ) = A391049 (n + 1)

end A391049

/-! ## A391049.P2719301117591358150

`∪[A001097(2*n+3), A005385(n+1)]`
-/

namespace A391049.P2719301117591358150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A391049.P2719301117591358150

namespace A391049

/-- `∪[A001097(2*n+3), A005385(n+1)]` -/
def P2719301117591358150.Spec : Prop :=
  ∀ n, (P2719301117591358150.a n : ℤ) = A391049 (n + 1)

end A391049

/-! ## A391049.P12401822194455607074

`∩[A242932(n+1)+1, A000040(n+1)]`
-/

namespace A391049.P12401822194455607074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242932 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391049.P12401822194455607074

namespace A391049

/-- `∩[A242932(n+1)+1, A000040(n+1)]` -/
def P12401822194455607074.Spec : Prop :=
  ∀ n, (P12401822194455607074.a n : ℤ) = A391049 (n + 1)

end A391049

/-!
# A391051: Number of combinatorially distinct (n-1)-dimensional links in all edgewise triangulations of a simplex.

The programs for A391051, there is no canonical definition to state claims against.
-/

/-! ## A391051.P12113167283022510132

`A303121(10*a(n-2)+1)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=12, a(4)=28, a(5)=62, a(6)=136`
-/

namespace A391051.P12113167283022510132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5, 12, 28, 62, 136] fun n a =>
  A303121 (10 * a (n - 2) + 1).toNat

end

end A391051.P12113167283022510132

/-! ## A391051.P1334150286406915151

`A005041(A151075(n))`
-/

namespace A391051.P1334150286406915151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (A151075 n).toNat

end

end A391051.P1334150286406915151

/-! ## A391051.P16813848690390994363

`A161205(A002310(n))`
-/

namespace A391051.P16813848690390994363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161205 (A002310 n).toNat

end

end A391051.P16813848690390994363

/-!
# A391052: a(n) = A065072(n) / A256043(n).

The programs for A391052, there is no canonical definition to state claims against.
-/

/-! ## A391052.P13860438614010014821

`A006153(a(n-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1, a(6)=5`
-/

namespace A391052.P13860438614010014821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 1, 5] fun n a =>
  A006153 (a (n - 1)).toNat

end

end A391052.P13860438614010014821

/-! ## A391052.P3788115652247529611

`A121428(A137745(n))`
-/

namespace A391052.P3788115652247529611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121428 (A137745 n).toNat

end

end A391052.P3788115652247529611

/-! ## A391052.P15937264310797231288

`A121432(A350249(n))`
-/

namespace A391052.P15937264310797231288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121432 (A350249 n).toNat

end

end A391052.P15937264310797231288

/-! ## A391052.P3730044903586292810

`A271107(A049181(n+1))`
-/

namespace A391052.P3730044903586292810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271107 (A049181 (n + 1)).toNat

end

end A391052.P3730044903586292810

/-!
# A391054: a(n) = 9*n+1 if n is odd and (n + (n mod 4))/4 if n is even.

The programs for A391054, the canonical program `A391054.P1851313567108275429` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391054 has offset 0).

The definition of A391054 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391054.P2885178596816169804

`ogf((10x+x^2+18x^3+8x^5)/(1-x^2-x^4+x^6))`
-/

namespace A391054.P2885178596816169804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 1, 18, 0, 8] [1, 0, -1, 0, -1, 0, 1] n

end

end A391054.P2885178596816169804

namespace A391054

/-- `ogf((10x+x^2+18x^3+8x^5)/(1-x^2-x^4+x^6))` -/
def P2885178596816169804.Spec : Prop :=
  ∀ n, P2885178596816169804.a n = A391054 n

/-- Found by the tactic `generating_function`. -/
theorem P2885178596816169804.correct : P2885178596816169804.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A391054, Nat.add_sub_cancel, A391054.P2885178596816169804.a, A391054.P1851313567108275429.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A391054

/-! ## A391054.P1851313567108275429

`a(n-2)+a(n-4)-a(n-6)` with `a(0)=0, a(1)=10, a(2)=1, a(3)=28, a(4)=1, a(5)=46`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391054

/-- `a(n-2)+a(n-4)-a(n-6)` -/
def P1851313567108275429.Spec : Prop :=
  ∀ n, P1851313567108275429.a n = A391054 n

theorem P1851313567108275429.correct : P1851313567108275429.Spec := by
  intro n
  simp only [A391054]

end A391054

/-!
# A391056: Triangle read by rows: T(n,k) = 9*(q+1)*q/2 + (3*q+2)*(n mod 3) - 3*k + 3 for 1 <= k <= n, where q = floor(n/3).

The programs for A391056, there is no canonical definition to state claims against.
-/

/-! ## A391056.P6941272208131083698

`A064429(A367844(n))`
-/

namespace A391056.P6941272208131083698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (A367844 n).toNat

end

end A391056.P6941272208131083698

/-! ## A391056.P5639934374347577133

`A367844(n)+A102283(A002024(n+1))`
-/

namespace A391056.P5639934374347577133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367844 n + A102283 (A002024 (n + 1)).toNat

end

end A391056.P5639934374347577133

/-!
# A391058: Expansion of g/(1 - x^2*g), where g = 1+x*g^3 is the g.f. of A001764.

The programs for A391058, there is no canonical definition to state claims against.
-/

/-! ## A391058.P17825905218173852028

`A004526(A390518(n)+∑[A001764(n)])`
-/

namespace A391058.P17825905218173852028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A390518 n + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A391058.P17825905218173852028

/-! ## A391058.P15381394253613508022

`A101237(A380950(n))`
-/

namespace A391058.P15381394253613508022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101237 (A380950 n).toNat

end

end A391058.P15381394253613508022

/-!
# A391059: Expansion of g/(1 - x^3*g), where g = 1+x*g^3 is the g.f. of A001764.

The programs for A391059, there is no canonical definition to state claims against.
-/

/-! ## A391059.P11545162363110229740

`A364728(A149923(n))-n`
-/

namespace A391059.P11545162363110229740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364728 (A149923 n).toNat - (n : ℤ)

end

end A391059.P11545162363110229740

/-! ## A391059.P11148824619529724553

`floor(record[A122689(n+1)]/A028310(2*n))`
-/

namespace A391059.P11148824619529724553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122689 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A028310 (2 * n) : ℚ)⌋

end

end A391059.P11148824619529724553

/-!
# A391060: Expansion of g/(1 - x^2*g^2), where g = 1+x*g^3 is the g.f. of A001764.

The programs for A391060, there is no canonical definition to state claims against.
-/

/-! ## A391060.P7530423064700826042

`A023193(2*∑{#}[n, (-2)^#*C(3*n+#, n-#)])`
-/

namespace A391060.P7530423064700826042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (2 * (∑ k ∈ Finset.range (f1 n + 1), (-2) ^ k * (Nat.choose (3 * n + k) ((n : ℤ) - (k : ℤ)).toNat : ℤ))).toNat

end

end A391060.P7530423064700826042

/-! ## A391060.P8361057849574749052

`A241183(A294586(n))`
-/

namespace A391060.P8361057849574749052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241183 (A294586 n).toNat

end

end A391060.P8361057849574749052

/-!
# A391061: Expansion of g/(1 - x^3*g^2), where g = 1+x*g^3 is the g.f. of A001764.

The programs for A391061, there is no canonical definition to state claims against.
-/

/-! ## A391061.P10702525966713877415

`A108161(A304969(n))`
-/

namespace A391061.P10702525966713877415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108161 (A304969 n).toNat

end

end A391061.P10702525966713877415

/-! ## A391061.P14983764334373729790

`A381856(A089022(n)-C(n+1, 2))`
-/

namespace A391061.P14983764334373729790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381856 (A089022 n - (Nat.choose (n + 1) 2 : ℤ)).toNat

end

end A391061.P14983764334373729790

/-!
# A391062: Expansion of g/(1 - x^3*g^3), where g = 1+x*g^3 is the g.f. of A001764.

The programs for A391062, there is no canonical definition to state claims against.
-/

/-! ## A391062.P11342496966162567003

`A109613(A395331(n+1)+A389286(n)%A389283(n+1))`
-/

namespace A391062.P11342496966162567003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A395331 (n + 1) + Int.tmod (A389286 n) (A389283 (n + 1))).toNat

end

end A391062.P11342496966162567003

/-! ## A391062.P7236652505166108690

`A001462(A326091(n))-n`
-/

namespace A391062.P7236652505166108690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A326091 n).toNat - (n : ℤ)

end

end A391062.P7236652505166108690

/-!
# A391063: Expansion of g/(1 - x^3*g^5), where g = 1+x*g^3 is the g.f. of A001764.

The programs for A391063, there is no canonical definition to state claims against.
-/

/-! ## A391063.P13024522054362467890

`A252735(A191365(n))+A001764(n)`
-/

namespace A391063.P13024522054362467890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (A191365 n).toNat + A001764 n

end

end A391063.P13024522054362467890

/-! ## A391063.P11147406842063873671

`A165640(A248883(n))`
-/

namespace A391063.P11147406842063873671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165640 (A248883 n).toNat

end

end A391063.P11147406842063873671

/-!
# A391064: Expansion of g/(1 - x^3*g^6), where g = 1+x*g^3 is the g.f. of A001764.

The programs for A391064, the canonical program `A391064.P1504483668838269020` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391064 has offset 0).

The definition of A391064 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391064.P1504483668838269020

`1/(2*n+1)*∑{#}[floor(n/3), (6*#+1)*C(3*n-3*#, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391064

/-- `1/(2*n+1)*∑{#}[floor(n/3), (6*#+1)*C(3*n-3*#, n-3*#)]` -/
def P1504483668838269020.Spec : Prop :=
  ∀ n, P1504483668838269020.a n = (A391064 n : ℚ)

end A391064

/-! ## A391064.P712502374198710674

`A371632(A382542(n)+n)`
-/

namespace A391064.P712502374198710674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371632 (A382542 n + (n : ℤ)).toNat

end

end A391064.P712502374198710674

namespace A391064

/-- `A371632(A382542(n)+n)` -/
def P712502374198710674.Spec : Prop :=
  ∀ n, P712502374198710674.a n = A391064 n

end A391064

/-!
# A391065: Expansion of g/(1 - x^3*g^9), where g = 1+x*g^3 is the g.f. of A001764.

The programs for A391065, the canonical program `A391065.P14936398831443175368` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391065 has offset 0).

The definition of A391065 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391065.P14936398831443175368

`1/(3*n+1)*∑{#}[floor(n/3), (9*#+1)*C(3*n+1, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391065

/-- `1/(3*n+1)*∑{#}[floor(n/3), (9*#+1)*C(3*n+1, n-3*#)]` -/
def P14936398831443175368.Spec : Prop :=
  ∀ n, P14936398831443175368.a n = (A391065 n : ℚ)

end A391065

/-! ## A391065.P2163615098330248486

`A376958(A005651(n))`
-/

namespace A391065.P2163615098330248486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376958 (A005651 n).toNat

end

end A391065.P2163615098330248486

namespace A391065

/-- `A376958(A005651(n))` -/
def P2163615098330248486.Spec : Prop :=
  ∀ n, P2163615098330248486.a n = A391065 n

end A391065

/-!
# A391066: a(n) is the last term of the map x -> A087207(x) starting with A019565(n) before reaching 1 or -1 if 1 is never reached.

The programs for A391066, there is no canonical definition to state claims against.
-/

/-! ## A391066.P7749010815232889859

`2^A391067(n+1)`
-/

namespace A391066.P7749010815232889859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A391067 (n + 1) : ℤ)

end

end A391066.P7749010815232889859

/-! ## A391066.P9989732200701136592

`A000079(A391067(n+1))`
-/

namespace A391066.P9989732200701136592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A391067 (n + 1)).toNat

end

end A391066.P9989732200701136592

/-! ## A391066.P18287426261966998640

`A011782(A391067(n+1)+1)`
-/

namespace A391066.P18287426261966998640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A391067 (n + 1) + 1).toNat

end

end A391066.P18287426261966998640

/-! ## A391066.P4440076800077365007

`A016116(2*A391067(n+1))`
-/

namespace A391066.P4440076800077365007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (2 * A391067 (n + 1)).toNat

end

end A391066.P4440076800077365007

/-!
# A391067: a(n) is the exponent of 2 of the last term of the map x -> A087207(x) before reaching 1 when starting with A019565(n) or -1 if 1 is never reached.

The programs for A391067, there is no canonical definition to state claims against.
-/

/-! ## A391067.P17426871347362165647

`A007814(A391066(n+1))`
-/

namespace A391067.P17426871347362165647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A391066 (n + 1)).toNat

end

end A391067.P17426871347362165647

/-! ## A391067.P13354605435852638067

`log2(A391066(n+1))`
-/

namespace A391067.P13354605435852638067
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A391066 (n + 1) : ℝ)

end

end A391067.P13354605435852638067

/-! ## A391067.P731230563164611663

`∑{e}[A391066(1+n), #]`
-/

namespace A391067.P731230563164611663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391066 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A391067.P731230563164611663

/-! ## A391067.P3322490104821270193

`A231204(A391066(n+1)+1)`
-/

namespace A391067.P3322490104821270193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231204 (A391066 (n + 1) + 1).toNat

end

end A391067.P3322490104821270193

/-! ## A391067.P6178462988671357811

`A000120(A391066(n+1)-1)`
-/

namespace A391067.P6178462988671357811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A391066 (n + 1) - 1).toNat

end

end A391067.P6178462988671357811

/-!
# A391068: Triangle read by rows: T(n,k) = Sum_{j=0..k} (-1)^j * binomial(k,j) * (2-j)^n.

The programs for A391068, the canonical program `A391068.P8859133773593688533` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391068 has offset 0).

The definition of A391068 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2190 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A391068.P8859133773593688533

`(T(n-1,k-1)-T(n-1,k))*col(n)+2*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391068

/-- `(T(n-1,k-1)-T(n-1,k))*col(n)+2*T(n-1,k)` -/
def P8859133773593688533.Spec : Prop :=
  ∀ n, P8859133773593688533.a n = A391068 n

theorem P8859133773593688533.correct : P8859133773593688533.Spec := by
  intro n
  simp only [A391068]

end A391068

/-! ## A391068.P4510152233187625070

`2*T(n-1,k)-(T(n-1,k)-T(n-1,k-1))*col(n)` with `a(0)=1`
-/

namespace A391068.P4510152233187625070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triCol n : ℤ)

end

end A391068.P4510152233187625070

namespace A391068

/-- `2*T(n-1,k)-(T(n-1,k)-T(n-1,k-1))*col(n)` -/
def P4510152233187625070.Spec : Prop :=
  ∀ n, P4510152233187625070.a n = A391068 n

end A391068

/-!
# A391072: Numbers of twin prime candidates in primorial interval of prime(n)# after elimination by prime factor prime(n-1).

The programs for A391072, there is no canonical definition to state claims against.
-/

/-! ## A391072.P8922197606349013574

`A049095(2*n+1)*A305444(A375522(n))`
-/

namespace A391072.P8922197606349013574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049095 (2 * n + 1) * A305444 (A375522 n).toNat

end

end A391072.P8922197606349013574

/-!
# A391073: a(n) is the number of nondegenerate triangles (n, n + d, n + 2*d) with integer area for some nonnegative integers d.

The programs for A391073, there is no canonical definition to state claims against.
-/

/-! ## A391073.P2507712793465690662

`A145673(n+1)%A307372(3*n+1)`
-/

namespace A391073.P2507712793465690662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A145673 (n + 1)) (A307372 (3 * n + 1))

end

end A391073.P2507712793465690662

/-! ## A391073.P2772891352063716294

`A267401(A267401(n+3))%A357156(n+3)`
-/

namespace A391073.P2772891352063716294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267401 (A267401 (n + 3)).toNat) (A357156 (n + 3))

end

end A391073.P2772891352063716294

/-! ## A391073.P12391250945735768608

`A051159(A005117(n+1))%A307372(3*n+1)`
-/

namespace A391073.P12391250945735768608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051159 (A005117 (n + 1)).toNat) (A307372 (3 * n + 1))

end

end A391073.P12391250945735768608

/-! ## A391073.P8217271330247129537

`A219924(A003415(n+1))%A307372(3*n+1)`
-/

namespace A391073.P8217271330247129537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A219924 (A003415 (n + 1)).toNat) (A307372 (3 * n + 1))

end

end A391073.P8217271330247129537

/-! ## A391073.P3324372051310427885

`A077798(n+1)%A374993(A307372(3*n+1))`
-/

namespace A391073.P3324372051310427885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077798 (n + 1)) (A374993 (A307372 (3 * n + 1)).toNat)

end

end A391073.P3324372051310427885

/-!
# A391074: a(n) is the number of nonuniform divisors of n.

The programs for A391074, the canonical program `A391074.P7066598171140740427` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391074 has offset 1).

The definition of A391074 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A327527, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A391074.P7066598171140740427

`A000005(n+1)-A327527(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A391074

/-- `A000005(n+1)-A327527(n+1)` -/
def P7066598171140740427.Spec : Prop :=
  ∀ n, P7066598171140740427.a n = A391074 (n + 1)

theorem P7066598171140740427.correct : P7066598171140740427.Spec := by
  intro n
  simp only [A391074, Nat.add_sub_cancel]

end A391074

/-! ## A391074.P8613656063803786599

`A000005(n+1)-A034444(n+1)-A368251(n+1)`
-/

namespace A391074.P8613656063803786599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A034444 (n + 1) - A368251 (n + 1)

end

end A391074.P8613656063803786599

namespace A391074

/-- `A000005(n+1)-A034444(n+1)-A368251(n+1)` -/
def P8613656063803786599.Spec : Prop :=
  ∀ n, P8613656063803786599.a n = A391074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8613656063803786599.correct : P8613656063803786599.Spec := by
  intro n
  simp only [A391074, Nat.add_sub_cancel, A391074.P8613656063803786599.a, A391074.P7066598171140740427.a, A000005, A000005.P16091521709108585461.a, A034444, A034444.P6574915864346323298.a, A327527, A327527.P5386732114295116358.f1, A327527.P5386732114295116358.a, A368251, A368251.P3199248697924659099.a, A000007, A000007.P6599383543502402472.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A062977, A062977.P9824039652820841542.a, A051731, A051731.P11318043630102858095.a, A051903, A051903.P2322391309586276104.a, A051904, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A028310, A028310.P18130301328277559831.a, A048158, A048158.P1757030368331788429.a, A067029, A067029.P8935409760018782162.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A391074

/-! ## A391074.P15187262686958763986

`abs(A327527(n+1)-∏{e}[n+1, #+1])`
-/

namespace A391074.P15187262686958763986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A327527 (n + 1) - ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)|

end

end A391074.P15187262686958763986

namespace A391074

/-- `abs(A327527(n+1)-∏{e}[n+1, #+1])` -/
def P15187262686958763986.Spec : Prop :=
  ∀ n, P15187262686958763986.a n = A391074 (n + 1)

end A391074

/-! ## A391074.P6920863738172153550

`Δ[A006218(n)]-A327527(n+1)`
-/

namespace A391074.P6920863738172153550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A327527 (n + 1)

end

end A391074.P6920863738172153550

namespace A391074

/-- `Δ[A006218(n)]-A327527(n+1)` -/
def P6920863738172153550.Spec : Prop :=
  ∀ n, P6920863738172153550.a n = A391074 (n + 1)

end A391074

/-! ## A391074.P1393866624737382644

`A048105(n+1)-A368251(n+1)`
-/

namespace A391074.P1393866624737382644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048105 (n + 1) - A368251 (n + 1)

end

end A391074.P1393866624737382644

namespace A391074

/-- `A048105(n+1)-A368251(n+1)` -/
def P1393866624737382644.Spec : Prop :=
  ∀ n, P1393866624737382644.a n = A391074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1393866624737382644.correct : P1393866624737382644.Spec := by
  intro n
  simp only [A391074, Nat.add_sub_cancel, A391074.P1393866624737382644.a, A391074.P7066598171140740427.a, A000005, A000005.P16091521709108585461.a, A048105, A048105.P14513846835403787716.a, A327527, A327527.P5386732114295116358.f1, A327527.P5386732114295116358.a, A368251, A368251.P3199248697924659099.a, A000007, A000007.P6599383543502402472.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A034444, A034444.P6574915864346323298.a, A062977, A062977.P9824039652820841542.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A051731, A051731.P11318043630102858095.a, A051903, A051903.P2322391309586276104.a, A051904, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A028310, A028310.P18130301328277559831.a, A048158, A048158.P1757030368331788429.a, A067029, A067029.P8935409760018782162.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A391074

/-! ## A391074.P14596465193868645818

`A387633(n+1)%(n+1)-A368251(n+1)`
-/

namespace A391074.P14596465193868645818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A387633 (n + 1)) (n + 1 : ℤ) - A368251 (n + 1)

end

end A391074.P14596465193868645818

namespace A391074

/-- `A387633(n+1)%(n+1)-A368251(n+1)` -/
def P14596465193868645818.Spec : Prop :=
  ∀ n, P14596465193868645818.a n = A391074 (n + 1)

end A391074

/-! ## A391074.P2194511726665942537

`A032742(A062011(n+1))-A327527(n+1)`
-/

namespace A391074.P2194511726665942537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A062011 (n + 1)).toNat - A327527 (n + 1)

end

end A391074.P2194511726665942537

namespace A391074

/-- `A032742(A062011(n+1))-A327527(n+1)` -/
def P2194511726665942537.Spec : Prop :=
  ∀ n, P2194511726665942537.a n = A391074 (n + 1)

end A391074

/-! ## A391074.P13544576703170069909

`A001227(A003961(n+1))-A327527(n+1)`
-/

namespace A391074.P13544576703170069909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A003961 (n + 1)).toNat - A327527 (n + 1)

end

end A391074.P13544576703170069909

namespace A391074

/-- `A001227(A003961(n+1))-A327527(n+1)` -/
def P13544576703170069909.Spec : Prop :=
  ∀ n, P13544576703170069909.a n = A391074 (n + 1)

end A391074

/-! ## A391074.P17596515890424425117

`∑{d}[A357852(n+1), A363131(#)]`
-/

namespace A391074.P17596515890424425117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357852 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A363131 d

end

end A391074.P17596515890424425117

namespace A391074

/-- `∑{d}[A357852(n+1), A363131(#)]` -/
def P17596515890424425117.Spec : Prop :=
  ∀ n, P17596515890424425117.a n = A391074 (n + 1)

end A391074

/-! ## A391074.P18135255821805505337

`∑{d}[n+1, A205303(#)*A363131((n+1)/#)]`
-/

namespace A391074.P18135255821805505337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A205303 d * A363131 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A391074.P18135255821805505337

namespace A391074

/-- `∑{d}[n+1, A205303(#)*A363131((n+1)/#)]` -/
def P18135255821805505337.Spec : Prop :=
  ∀ n, P18135255821805505337.a n = A391074 (n + 1)

end A391074

/-!
# A391075: a(n) = 25*n+1 if n is odd and floor((n+6)/8) if n is even.

The programs for A391075, the canonical program `A391075.P17698031144604397816` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391075 has offset 0).

The definition of A391075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391075.P16177361912424513709

`ogf((26x+x^2+50x^3+50x^5+50x^7+24x^9)/(1-x^2-x^8+x^10))`
-/

namespace A391075.P16177361912424513709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 26, 1, 50, 0, 50, 0, 50, 0, 24] [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1] n

end

end A391075.P16177361912424513709

namespace A391075

/-- `ogf((26x+x^2+50x^3+50x^5+50x^7+24x^9)/(1-x^2-x^8+x^10))` -/
def P16177361912424513709.Spec : Prop :=
  ∀ n, P16177361912424513709.a n = A391075 n

/-- Found by the tactic `generating_function`. -/
theorem P16177361912424513709.correct : P16177361912424513709.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A391075, Nat.add_sub_cancel, A391075.P16177361912424513709.a, A391075.P17698031144604397816.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A391075

/-! ## A391075.P17698031144604397816

`a(n-2)+a(n-8)-a(n-10)` with `a(0)=0, a(1)=26, a(2)=1, a(3)=76, a(4)=1, a(5)=126, a(6)=1, a(7)=176, a(8)=1, a(9)=226`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391075

/-- `a(n-2)+a(n-8)-a(n-10)` -/
def P17698031144604397816.Spec : Prop :=
  ∀ n, P17698031144604397816.a n = A391075 n

theorem P17698031144604397816.correct : P17698031144604397816.Spec := by
  intro n
  simp only [A391075]

end A391075

/-!
# A391078: Primes that are (product + sum) of a sequence of consecutive primes.

The programs for A391078, there is no canonical definition to state claims against.
-/

/-! ## A391078.P3542258633249042891

`∩[A066725(n+1), A095779(n+1)]`
-/

namespace A391078.P3542258633249042891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066725 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391078.P3542258633249042891

/-!
# A391079: Expansion of g^2/(1 - x^3*g^2), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391079, there is no canonical definition to state claims against.
-/

/-! ## A391079.P13906518758987651598

`A210608(A000219(n))+A069271(n)`
-/

namespace A391079.P13906518758987651598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210608 (A000219 n).toNat + A069271 n

end

end A391079.P13906518758987651598

/-! ## A391079.P8707457821625267545

`A389653(n)+A339659(A000108(n))`
-/

namespace A391079.P8707457821625267545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389653 n + A339659 (A000108 n).toNat

end

end A391079.P8707457821625267545

/-!
# A391080: Expansion of g^2/(1 - x^2*g^3), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391080, there is no canonical definition to state claims against.
-/

/-! ## A391080.P12509968505174126845

`A375114((n+3)^n)`
-/

namespace A391080.P12509968505174126845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375114 ((n + 3) ^ n)

end

end A391080.P12509968505174126845

/-!
# A391081: Expansion of g^2/(1 - x^3*g^3), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391081, there is no canonical definition to state claims against.
-/

/-! ## A391081.P12831377752703364016

`A225819(A052961(n))`
-/

namespace A391081.P12831377752703364016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225819 (A052961 n).toNat

end

end A391081.P12831377752703364016

/-!
# A391082: Expansion of g^2/(1 - x^2*g^4), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391082, there is no canonical definition to state claims against.
-/

/-! ## A391082.P12442829781755750892

`A115065(A262280(n))`
-/

namespace A391082.P12442829781755750892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115065 (A262280 n).toNat

end

end A391082.P12442829781755750892

/-!
# A391083: Expansion of g^2/(1 - x^3*g^4), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391083, there is no canonical definition to state claims against.
-/

/-! ## A391083.P9166888040972493715

`A389653(n)+A219023(A048143(n))`
-/

namespace A391083.P9166888040972493715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389653 n + A219023 (A048143 n).toNat

end

end A391083.P9166888040972493715

/-! ## A391083.P15328139559268880567

`A103168(2*n+2)+A028310(A391081(n))`
-/

namespace A391083.P15328139559268880567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103168 (2 * n + 2) + A028310 (A391081 n).toNat

end

end A391083.P15328139559268880567

/-!
# A391084: Expansion of g^2/(1 - x^2*g^6), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391084, the canonical program `A391084.P5274828509348224964` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391084 has offset 0).

The definition of A391084 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391084.P5274828509348224964

`1/(n+1)*∑{#}[n, (-1)^#*(#+1)*C(4*n-#+2, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391084

/-- `1/(n+1)*∑{#}[n, (-1)^#*(#+1)*C(4*n-#+2, n-#)]` -/
def P5274828509348224964.Spec : Prop :=
  ∀ n, P5274828509348224964.a n = (A391084 n : ℚ)

end A391084

/-! ## A391084.P14334952518192175503

`(A391104(n)+A006632(n+1))/2`
-/

namespace A391084.P14334952518192175503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A391104 n + A006632 (n + 1) : ℚ) / 2

end

end A391084.P14334952518192175503

namespace A391084

/-- `(A391104(n)+A006632(n+1))/2` -/
def P14334952518192175503.Spec : Prop :=
  ∀ n, P14334952518192175503.a n = (A391084 n : ℚ)

end A391084

/-! ## A391084.P11670947545999172782

`(A006632(n+1)+1/(3*n+1)*∑{#}[floor(n/2), (6*#+1)*C(4*n-2*#, n-2*#)])/2`
-/

namespace A391084.P11670947545999172782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A006632 (n + 1) : ℚ) + 1 / (3 * n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, (6 * k + 1) * Nat.choose ((4 * n : ℤ) - (2 * k : ℤ)).toNat ((n : ℤ) - (2 * k : ℤ)).toNat : ℕ) : ℚ)) / 2

end

end A391084.P11670947545999172782

namespace A391084

/-- `(A006632(n+1)+1/(3*n+1)*∑{#}[floor(n/2), (6*#+1)*C(4*n-2*#, n-2*#)])/2` -/
def P11670947545999172782.Spec : Prop :=
  ∀ n, P11670947545999172782.a n = (A391084 n : ℚ)

end A391084

/-!
# A391085: Exponential abundant numbers that are not exponential unitary abundant.

The programs for A391085, there is no canonical definition to state claims against.
-/

/-! ## A391085.P13863257120206202312

`∩[A129575(n+1), A391090(n+1)]`
-/

namespace A391085.P13863257120206202312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129575 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391085.P13863257120206202312

/-! ## A391085.P2278502567711038936

`∩[A129575(n+1), A389330(n+1)]`
-/

namespace A391085.P2278502567711038936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129575 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391085.P2278502567711038936

/-! ## A391085.P17562843823929896818

`∩[A321206(n+1), A389330(n+1)]`
-/

namespace A391085.P17562843823929896818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391085.P17562843823929896818

/-! ## A391085.P2718130831043183640

`∩[A321206(n+1), A391090(n+1)]`
-/

namespace A391085.P2718130831043183640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391085.P2718130831043183640

/-! ## A391085.P12540186585535126142

`filter[A391090(n+1), A379959(#)]`
-/

namespace A391085.P12540186585535126142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379959 (f1 j).toNat = 1) n)

end

end A391085.P12540186585535126142

/-!
# A391086: Primitive exponential abundant numbers that are not primitive exponential unitary abundant.

The programs for A391086, there is no canonical definition to state claims against.
-/

/-! ## A391086.P8786934445328474759

`∩[A328136(n+1), A391091(n+1)]`
-/

namespace A391086.P8786934445328474759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391086.P8786934445328474759

/-! ## A391086.P6905479078155760584

`∩[A328136(n+1), A391085(n+1)]`
-/

namespace A391086.P6905479078155760584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391086.P6905479078155760584

/-! ## A391086.P13472787566586124861

`∩[A391085(n+1), A391087(n+1)]`
-/

namespace A391086.P13472787566586124861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391086.P13472787566586124861

/-! ## A391086.P12087722389180365542

`∩[A391085(n+1), A391091(n+1)]`
-/

namespace A391086.P12087722389180365542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391086.P12087722389180365542

/-! ## A391086.P13595851115518189073

`∩[A391085(n+1), A391143(n+1)]`
-/

namespace A391086.P13595851115518189073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391086.P13595851115518189073

/-! ## A391086.P3222402562435434677

`∩[A328136(n+1), A391090(n+1)]`
-/

namespace A391086.P3222402562435434677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391086.P3222402562435434677

/-!
# A391087: Primitive exponential Zumkeller numbers: powerful numbers whose exponential divisors can be partitioned into two disjoint subsets of equal sum.

The programs for A391087, there is no canonical definition to state claims against.
-/

/-! ## A391087.P17254316422678632674

`∪[A391089(n+1), A391091(n+1)]`
-/

namespace A391087.P17254316422678632674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391089 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P17254316422678632674

/-! ## A391087.P6616109239889323583

`∩[A001694(n+1), A335218(n+1)]`
-/

namespace A391087.P6616109239889323583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P6616109239889323583

/-! ## A391087.P9975308262273266476

`∩[A192636(n+1), A335218(n+1)]`
-/

namespace A391087.P9975308262273266476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P9975308262273266476

/-! ## A391087.P5283118353232926278

`∩[A286708(n+1), A335218(n+1)]`
-/

namespace A391087.P5283118353232926278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P5283118353232926278

/-! ## A391087.P9718328734049796231

`∩[A325240(n+1), A335218(n+1)]`
-/

namespace A391087.P9718328734049796231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P9718328734049796231

/-! ## A391087.P2986727943529783822

`∩[A335218(n+1), A335851(n+1)]`
-/

namespace A391087.P2986727943529783822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335851 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P2986727943529783822

/-! ## A391087.P9624026268709778047

`∩[A335218(n+1), A363169(n+1)]`
-/

namespace A391087.P9624026268709778047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363169 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P9624026268709778047

/-! ## A391087.P3730111644735972737

`∩[A335218(n+1), A363216(n+1)]`
-/

namespace A391087.P3730111644735972737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363216 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P3730111644735972737

/-! ## A391087.P17677639979524437482

`∩[A335218(n+1), A376172(n+1)]`
-/

namespace A391087.P17677639979524437482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376172 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P17677639979524437482

/-! ## A391087.P6514615605426307129

`∩[A335218(n+1), A376217(n+1)]`
-/

namespace A391087.P6514615605426307129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P6514615605426307129

/-! ## A391087.P12168013675914288316

`∩[A335218(n+1), A387256(n+1)]`
-/

namespace A391087.P12168013675914288316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P12168013675914288316

/-! ## A391087.P12049475600299307883

`∩[A335218(n+1), A390010(n+1)]`
-/

namespace A391087.P12049475600299307883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390010 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P12049475600299307883

/-! ## A391087.P3796620917636587191

`∩[A335218(n+1), A391139(n+1)]`
-/

namespace A391087.P3796620917636587191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391087.P3796620917636587191

/-!
# A391088: Exponential unitary Zumkeller numbers: numbers whose exponential unitary divisors can be partitioned into two disjoint subsets of equal sum.

The programs for A391088, there is no canonical definition to state claims against.
-/

/-! ## A391088.P11821624284877096179

`filter[A335218(1+n), A307430(#)]`
-/

namespace A391088.P11821624284877096179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A307430 (f1 j).toNat = 1) n)

end

end A391088.P11821624284877096179

/-! ## A391088.P17957947468047259181

`filter[A335218(1+n), A370598(#)]`
-/

namespace A391088.P17957947468047259181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335218 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370598 (f1 j).toNat = 1) n)

end

end A391088.P17957947468047259181

/-! ## A391088.P14328278677901572923

`∪[A074853(n+1), A321145(n+1)]`
-/

namespace A391088.P14328278677901572923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074853 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A391088.P14328278677901572923

/-! ## A391088.P4563490721761692141

`∪[A162143(n+1), A321145(n+1)]`
-/

namespace A391088.P4563490721761692141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162143 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A391088.P4563490721761692141

/-! ## A391088.P10269815800653238740

`∪[A321145(n+1), A336680(n+1)]`
-/

namespace A391088.P10269815800653238740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336680 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A391088.P10269815800653238740

/-!
# A391089: Primitive exponential unitary Zumkeller numbers: powerful numbers whose exponential unitary divisors can be partitioned into two disjoint subsets of equal sum.

The programs for A391089, there is no canonical definition to state claims against.
-/

/-! ## A391089.P1396336948170798650

`∩[A001694(n+1), A391088(n+1)]`
-/

namespace A391089.P1396336948170798650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P1396336948170798650

/-! ## A391089.P11155052624979030340

`∩[A192636(n+1), A391088(n+1)]`
-/

namespace A391089.P11155052624979030340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P11155052624979030340

/-! ## A391089.P17618451545477867243

`∩[A286708(n+1), A391088(n+1)]`
-/

namespace A391089.P17618451545477867243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P17618451545477867243

/-! ## A391089.P3937294557556294461

`∩[A325240(n+1), A391088(n+1)]`
-/

namespace A391089.P3937294557556294461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P3937294557556294461

/-! ## A391089.P10683546547108200629

`∩[A335851(n+1), A391088(n+1)]`
-/

namespace A391089.P10683546547108200629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P10683546547108200629

/-! ## A391089.P10726364056774281669

`∩[A363169(n+1), A391088(n+1)]`
-/

namespace A391089.P10726364056774281669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P10726364056774281669

/-! ## A391089.P16083365047982216187

`∩[A363216(n+1), A391088(n+1)]`
-/

namespace A391089.P16083365047982216187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363216 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P16083365047982216187

/-! ## A391089.P7656209855047683414

`∩[A376172(n+1), A391088(n+1)]`
-/

namespace A391089.P7656209855047683414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P7656209855047683414

/-! ## A391089.P2829526330076354114

`∩[A376217(n+1), A391088(n+1)]`
-/

namespace A391089.P2829526330076354114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P2829526330076354114

/-! ## A391089.P1716876842829337365

`∩[A387256(n+1), A391088(n+1)]`
-/

namespace A391089.P1716876842829337365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391089.P1716876842829337365

/-!
# A391090: Exponential Zumkeller numbers that are not exponential unitary Zumkeller numbers.

The programs for A391090, there is no canonical definition to state claims against.
-/

/-! ## A391090.P1083045892097591540

`∪[A322858(1+n), A391085(n+1)]`
-/

namespace A391090.P1083045892097591540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322858 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A391090.P1083045892097591540

/-! ## A391090.P3896104160308300302

`∩[A318100(n+1), A389330(n+1)]`
-/

namespace A391090.P3896104160308300302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391090.P3896104160308300302

/-!
# A391091: Primitive exponential Zumkeller numbers that are not primitive exponential unitary Zumkeller numbers.

The programs for A391091, there is no canonical definition to state claims against.
-/

/-! ## A391091.P7336073289218408378

`∩[A391087(n+1), A391090(n+1)]`
-/

namespace A391091.P7336073289218408378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391091.P7336073289218408378

/-! ## A391091.P3245577798510956976

`∩[A391090(n+1), A391143(n+1)]`
-/

namespace A391091.P3245577798510956976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A391091.P3245577798510956976

/-!
# A391092: a(n) is the number of 2 X 2 matrices with elements 1..n where at least one row, at least one column and at least one of the two diagonals is strictly increasing.

The programs for A391092, the canonical program `A391092.P5526526414319194207` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391092 has offset 0).

The definition of A391092 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391092.P5255988735685018282

`ogf((2x^2+9x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A391092.P5255988735685018282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 9, 1] [1, -5, 10, -10, 5, -1] n

end

end A391092.P5255988735685018282

namespace A391092

/-- `ogf((2x^2+9x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5255988735685018282.Spec : Prop :=
  ∀ n, P5255988735685018282.a n = A391092 n

/-- Found by the tactic `generating_function`. -/
theorem P5255988735685018282.correct : P5255988735685018282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A391092, Nat.add_sub_cancel, A391092.P5255988735685018282.a, A391092.P5526526414319194207.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A391092

/-! ## A391092.P8981712859271708864

`n*(n²*(3*n-5)+2)/6`
-/

namespace A391092.P8981712859271708864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n ^ 2 : ℤ) * ((3 * n : ℤ) - 5) + 2) : ℚ) / 6

end

end A391092.P8981712859271708864

namespace A391092

/-- `n*(n²*(3*n-5)+2)/6` -/
def P8981712859271708864.Spec : Prop :=
  ∀ n, P8981712859271708864.a n = (A391092 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8981712859271708864.correct : P8981712859271708864.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A391092, Nat.add_sub_cancel, A391092.P8981712859271708864.a, A391092.P5526526414319194207.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A391092, Nat.add_sub_cancel, A391092.P8981712859271708864.a, A391092.P5526526414319194207.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A391092

/-! ## A391092.P5526526414319194207

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=19, a(4)=76`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391092

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P5526526414319194207.Spec : Prop :=
  ∀ n, P5526526414319194207.a n = A391092 n

theorem P5526526414319194207.correct : P5526526414319194207.Spec := by
  intro n
  simp only [A391092]

end A391092

/-! ## A391092.P9473923345821132163

`∑[∑[∑[a(n-1)+12]]]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=13`
-/

namespace A391092.P9473923345821132163
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 13] fun n f3 =>
  f3 (n - 1) + 12

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A391092.P9473923345821132163

namespace A391092

/-- `∑[∑[∑[a(n-1)+12]]]` -/
def P9473923345821132163.Spec : Prop :=
  ∀ n, (P9473923345821132163.a n : ℤ) = A391092 n

end A391092

/-! ## A391092.P5080354975201225224

`A100855(n)-∑[n²]`
-/

namespace A391092.P5080354975201225224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100855 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A391092.P5080354975201225224

namespace A391092

/-- `A100855(n)-∑[n²]` -/
def P5080354975201225224.Spec : Prop :=
  ∀ n, P5080354975201225224.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5080354975201225224.correct : P5080354975201225224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P5080354975201225224.f1, A391092.P5080354975201225224.a, A391092.P5526526414319194207.a] [A100855, A100855.P13074682991775852589.a]

end A391092

/-! ## A391092.P10175695029527172679

`A027441(n)-A004068(n)`
-/

namespace A391092.P10175695029527172679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027441 n - A004068 n

end

end A391092.P10175695029527172679

namespace A391092

/-- `A027441(n)-A004068(n)` -/
def P10175695029527172679.Spec : Prop :=
  ∀ n, P10175695029527172679.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10175695029527172679.correct : P10175695029527172679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P10175695029527172679.a, A391092.P5526526414319194207.a] [A004068, A004068.P10357954129654491446.a, A027441, A027441.P15301790606305427808.a]

end A391092

/-! ## A391092.P2791113628419961090

`A037270(n)-A002413(n)`
-/

namespace A391092.P2791113628419961090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037270 n - A002413 n

end

end A391092.P2791113628419961090

namespace A391092

/-- `A037270(n)-A002413(n)` -/
def P2791113628419961090.Spec : Prop :=
  ∀ n, P2791113628419961090.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2791113628419961090.correct : P2791113628419961090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P2791113628419961090.a, A391092.P5526526414319194207.a] [A002413, A002413.P712612398417191463.a, A037270, A037270.P2151832567254615611.a]

end A391092

/-! ## A391092.P16037090608707777729

`A062392(n)-A004467(n)`
-/

namespace A391092.P16037090608707777729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062392 n - A004467 n

end

end A391092.P16037090608707777729

namespace A391092

/-- `A062392(n)-A004467(n)` -/
def P16037090608707777729.Spec : Prop :=
  ∀ n, P16037090608707777729.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16037090608707777729.correct : P16037090608707777729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P16037090608707777729.a, A391092.P5526526414319194207.a] [A004467, A004467.P4989319355349146346.a, A062392, A062392.P10738096969649155249.a]

end A391092

/-! ## A391092.P4814334939620849970

`A103220(n)-A004188(n)`
-/

namespace A391092.P4814334939620849970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103220 n - A004188 n

end

end A391092.P4814334939620849970

namespace A391092

/-- `A103220(n)-A004188(n)` -/
def P4814334939620849970.Spec : Prop :=
  ∀ n, P4814334939620849970.a n = A391092 n

end A391092

/-! ## A391092.P11700892227627790301

`A101375(n)-A006527(n)`
-/

namespace A391092.P11700892227627790301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101375 n - A006527 n

end

end A391092.P11700892227627790301

namespace A391092

/-- `A101375(n)-A006527(n)` -/
def P11700892227627790301.Spec : Prop :=
  ∀ n, P11700892227627790301.a n = A391092 n

end A391092

/-! ## A391092.P17366282092963481739

`A071252(n)-A051925(n)`
-/

namespace A391092.P17366282092963481739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071252 n - A051925 n

end

end A391092.P17366282092963481739

namespace A391092

/-- `A071252(n)-A051925(n)` -/
def P17366282092963481739.Spec : Prop :=
  ∀ n, P17366282092963481739.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17366282092963481739.correct : P17366282092963481739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P17366282092963481739.a, A391092.P5526526414319194207.a] [A051925, A051925.P17489283095479781563.a, A071252, A071252.P13937739183146272210.a]

end A391092

/-! ## A391092.P15715605931316571349

`A212560(n)-A004126(n)`
-/

namespace A391092.P15715605931316571349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212560 n - A004126 n

end

end A391092.P15715605931316571349

namespace A391092

/-- `A212560(n)-A004126(n)` -/
def P15715605931316571349.Spec : Prop :=
  ∀ n, P15715605931316571349.a n = A391092 n

end A391092

/-! ## A391092.P13745581400626062489

`A220212(n)-A007588(n)`
-/

namespace A391092.P13745581400626062489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220212 n - A007588 n

end

end A391092.P13745581400626062489

namespace A391092

/-- `A220212(n)-A007588(n)` -/
def P13745581400626062489.Spec : Prop :=
  ∀ n, P13745581400626062489.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13745581400626062489.correct : P13745581400626062489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P13745581400626062489.a, A391092.P5526526414319194207.a] [A007588, A007588.P13302891266756921093.a, A220212, A220212.P12962839179224411176.a]

end A391092

/-! ## A391092.P17933796411623104256

`A101374(n)-A203552(n)`
-/

namespace A391092.P17933796411623104256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101374 n - A203552 n

end

end A391092.P17933796411623104256

namespace A391092

/-- `A101374(n)-A203552(n)` -/
def P17933796411623104256.Spec : Prop :=
  ∀ n, P17933796411623104256.a n = A391092 n

end A391092

/-! ## A391092.P1644992742869086336

`A110450(n)-A215646(n)`
-/

namespace A391092.P1644992742869086336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110450 n - A215646 n

end

end A391092.P1644992742869086336

namespace A391092

/-- `A110450(n)-A215646(n)` -/
def P1644992742869086336.Spec : Prop :=
  ∀ n, P1644992742869086336.a n = A391092 n

end A391092

/-! ## A391092.P16534121729274872037

`A212523(n)-A135503(n)`
-/

namespace A391092.P16534121729274872037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212523 n - A135503 n

end

end A391092.P16534121729274872037

namespace A391092

/-- `A212523(n)-A135503(n)` -/
def P16534121729274872037.Spec : Prop :=
  ∀ n, P16534121729274872037.a n = A391092 n

end A391092

/-! ## A391092.P9743892030021740005

`A212090(n)-A264854(n)`
-/

namespace A391092.P9743892030021740005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212090 n - A264854 n

end

end A391092.P9743892030021740005

namespace A391092

/-- `A212090(n)-A264854(n)` -/
def P9743892030021740005.Spec : Prop :=
  ∀ n, P9743892030021740005.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9743892030021740005.correct : P9743892030021740005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P9743892030021740005.a, A391092.P5526526414319194207.a] [A212090, A212090.P14385314295040635438.a, A264854, A264854.P13806705136347477574.a]

end A391092

/-! ## A391092.P7816818621152675068

`A389090(n)-A101375(n)`
-/

namespace A391092.P7816818621152675068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389090 n - A101375 n

end

end A391092.P7816818621152675068

namespace A391092

/-- `A389090(n)-A101375(n)` -/
def P7816818621152675068.Spec : Prop :=
  ∀ n, P7816818621152675068.a n = A391092 n

end A391092

/-! ## A391092.P10598392505039628812

`A366478(n)-A228394(n+1)`
-/

namespace A391092.P10598392505039628812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366478 n - A228394 (n + 1)

end

end A391092.P10598392505039628812

namespace A391092

/-- `A366478(n)-A228394(n+1)` -/
def P10598392505039628812.Spec : Prop :=
  ∀ n, P10598392505039628812.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10598392505039628812.correct : P10598392505039628812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P10598392505039628812.a, A391092.P5526526414319194207.a] [A228394, A228394.P11996796893435404555.a, A366478, A366478.P16117180814378493131.a]

end A391092

/-! ## A391092.P1146941890798723363

`A292058(n+1)-A092966(n+1)`
-/

namespace A391092.P1146941890798723363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292058 (n + 1) - A092966 (n + 1)

end

end A391092.P1146941890798723363

namespace A391092

/-- `A292058(n+1)-A092966(n+1)` -/
def P1146941890798723363.Spec : Prop :=
  ∀ n, P1146941890798723363.a n = A391092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1146941890798723363.correct : P1146941890798723363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A391092] [A391092.P1146941890798723363.a, A391092.P5526526414319194207.a] [A092966, A092966.P3958599955101723644.a, A292058, A292058.P826891010732806113.a]

end A391092

/-!
# A391094: a(n) is the number of closed binary operations on a set of n labeled elements with empty center.

The programs for A391094, the canonical program `A391094.P14433475328138324240` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391094 has offset 0).

The definition of A391094 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A391094.P14433475328138324240

`∑{#}[n, (-1)^#*C(n, #)*n^(C(#+1, 2)+n*(n-#))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A391094

/-- `∑{#}[n, (-1)^#*C(n, #)*n^(C(#+1, 2)+n*(n-#))]` -/
def P14433475328138324240.Spec : Prop :=
  ∀ n, P14433475328138324240.a n = (A391094 n : ℚ)

end A391094

/-! ## A391094.P11581781821184157210

`A386681(∑[n])`
-/

namespace A391094.P11581781821184157210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386681 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A391094.P11581781821184157210

namespace A391094

/-- `A386681(∑[n])` -/
def P11581781821184157210.Spec : Prop :=
  ∀ n, P11581781821184157210.a n = A391094 n

end A391094

/-! ## A391094.P18412544658561013799

`A391154(A000217(n))`
-/

namespace A391094.P18412544658561013799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391154 (A000217 n).toNat

end

end A391094.P18412544658561013799

namespace A391094

/-- `A391154(A000217(n))` -/
def P18412544658561013799.Spec : Prop :=
  ∀ n, P18412544658561013799.a n = A391094 n

end A391094

/-!
# A391095: Integers k such that Sum_{j|k, j!=k} A036044(j) = A036044(k).

The programs for A391095, there is no canonical definition to state claims against.
-/

/-! ## A391095.P1917361729291768700

`A391638(A239024(n+1))`
-/

namespace A391095.P1917361729291768700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391638 (A239024 (n + 1)).toNat

end

end A391095.P1917361729291768700

/-!
# A391096: a(n) is largest number such that the sequence contains a total of a(n) base 10 digits + commas through n terms (assuming one comma between each pair of terms).

The programs for A391096, the canonical program `A391096.P15625190028387691659` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A391096 has offset 1).

The definition of A391096 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A391096.P15625190028387691659

`A130174(n+3)-3`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A391096

/-- `A130174(n+3)-3` -/
def P15625190028387691659.Spec : Prop :=
  ∀ n, P15625190028387691659.a n = A391096 (n + 1)

theorem P15625190028387691659.correct : P15625190028387691659.Spec := by
  intro n
  simp only [A391096, Nat.add_sub_cancel]

end A391096

/-! ## A391096.P246886912937476820

`A080751(n+2)-2`
-/

namespace A391096.P246886912937476820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080751 (n + 2) - 2

end

end A391096.P246886912937476820

namespace A391096

/-- `A080751(n+2)-2` -/
def P246886912937476820.Spec : Prop :=
  ∀ n, P246886912937476820.a n = A391096 (n + 1)

end A391096

/-! ## A391096.P15020784014776921050

`A023444(A080751(2+n))`
-/

namespace A391096.P15020784014776921050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A080751 (2 + n)).toNat

end

end A391096.P15020784014776921050

namespace A391096

/-- `A023444(A080751(2+n))` -/
def P15020784014776921050.Spec : Prop :=
  ∀ n, P15020784014776921050.a n = A391096 (n + 1)

end A391096

/-! ## A391096.P9857439039014809733

`∑[A055642(A072178(n+1)+24*n)]`
-/

namespace A391096.P9857439039014809733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A072178 (n + 1) + (24 * n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A391096.P9857439039014809733

namespace A391096

/-- `∑[A055642(A072178(n+1)+24*n)]` -/
def P9857439039014809733.Spec : Prop :=
  ∀ n, P9857439039014809733.a n = A391096 (n + 1)

end A391096

/-! ## A391096.P15372166186076547454

`∑[row(A070939(A029803(2*(n+2))))]`
-/

namespace A391096.P15372166186076547454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A070939 (A029803 (2 * (n + 2))).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A391096.P15372166186076547454

namespace A391096

/-- `∑[row(A070939(A029803(2*(n+2))))]` -/
def P15372166186076547454.Spec : Prop :=
  ∀ n, (P15372166186076547454.a n : ℤ) = A391096 (n + 1)

end A391096

/-! ## A391096.P9734094291545555158

`∑[∑[A023533(A329201(n))]]`
-/

namespace A391096.P9734094291545555158
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023533 (A329201 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A391096.P9734094291545555158

namespace A391096

/-- `∑[∑[A023533(A329201(n))]]` -/
def P9734094291545555158.Spec : Prop :=
  ∀ n, P9734094291545555158.a n = A391096 (n + 1)

end A391096

/-! ## A391096.P14234042812411544348

`∑[floor(A029837(A335486(n+1))/ϕ)]`
-/

namespace A391096.P14234042812411544348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A029837 (A335486 (n + 1)).toNat : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A391096.P14234042812411544348

namespace A391096

/-- `∑[floor(A029837(A335486(n+1))/ϕ)]` -/
def P14234042812411544348.Spec : Prop :=
  ∀ n, P14234042812411544348.a n = A391096 (n + 1)

end A391096

/-! ## A391096.P3913777634650131125

`A318919(n+3)-4`
-/

namespace A391096.P3913777634650131125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318919 (n + 3) - 4

end

end A391096.P3913777634650131125

namespace A391096

/-- `A318919(n+3)-4` -/
def P3913777634650131125.Spec : Prop :=
  ∀ n, P3913777634650131125.a n = A391096 (n + 1)

end A391096

/-!
# A391097: Expansion of g/(1 - x^2*g^2), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391097, there is no canonical definition to state claims against.
-/

/-! ## A391097.P2627176912504908645

`A034888(2*A391099(n))`
-/

namespace A391097.P2627176912504908645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034888 (2 * A391099 n).toNat

end

end A391097.P2627176912504908645

/-!
# A391098: Expansion of g/(1 - x^3*g^2), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391098, there is no canonical definition to state claims against.
-/

/-! ## A391098.P3149174364409633524

`A008615(Δ[A000162(n+2)]+1)`
-/

namespace A391098.P3149174364409633524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000162 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (f1 (n + 1) - f1 n + 1).toNat

end

end A391098.P3149174364409633524

/-! ## A391098.P9522442849375729176

`A076046(A218495(n))+A002293(n)`
-/

namespace A391098.P9522442849375729176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076046 (A218495 n).toNat + A002293 n

end

end A391098.P9522442849375729176

/-!
# A391099: Expansion of g/(1 - x^2*g^3), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A391099, there is no canonical definition to state claims against.
-/

/-! ## A391099.P1729474265354231752

`A102563(A000172(n))+1`
-/

namespace A391099.P1729474265354231752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102563 (A000172 n).toNat + 1

end

end A391099.P1729474265354231752

/-! ## A391099.P5084579777001291405

`A270032(n+1)+A258037(A375633(n))`
-/

namespace A391099.P5084579777001291405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270032 (n + 1) + A258037 (A375633 n).toNat

end

end A391099.P5084579777001291405

