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
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B003.C005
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
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A372400: Position of 30^n among 5-smooth numbers A051037.

The programs for A372400, there is no canonical definition to state claims against.
-/

/-! ## A372400.P12677265678513445140

`∑[(4*n)²+2]-1-A001221(A105045(2*n+1))`
-/

namespace A372400.P12677265678513445140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 * n) ^ 2 + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 - A001221 (A105045 (2 * n + 1)).toNat

end

end A372400.P12677265678513445140

/-! ## A372400.P13302819914179579769

`∑[A010006(n)-A000007(A246611(n))]`
-/

namespace A372400.P13302819914179579769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010006 n - A000007 (A246611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372400.P13302819914179579769

/-! ## A372400.P12454769167179947861

`A063496(n+1)-A001221(A060206(n))`
-/

namespace A372400.P12454769167179947861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063496 (n + 1) - A001221 (A060206 n).toNat

end

end A372400.P12454769167179947861

/-!
# A372403: Number of k < 2^n that are neither squarefree nor prime powers.

The programs for A372403, there is no canonical definition to state claims against.
-/

/-! ## A372403.P14348010576717618109

`2^(n+4)-A036386(n+4)-A143658(n+4)`
-/

namespace A372403.P14348010576717618109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 4) : ℤ) - A036386 (n + 4) - A143658 (n + 4)

end

end A372403.P14348010576717618109

/-! ## A372403.P14128702376325981917

`lt[4, A358089(n+1)]+1`
-/

namespace A372403.P14128702376325981917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358089 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A372403.P14128702376325981917

/-! ## A372403.P17544308391943743189

`A379771(2^(n+4))`
-/

namespace A372403.P17544308391943743189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379771 (2 ^ (n + 4))

end

end A372403.P17544308391943743189

/-!
# A372404: Powerful numbers that are neither prime powers nor cubefree.

The programs for A372404, there is no canonical definition to state claims against.
-/

/-! ## A372404.P12928548298773602114

`∪[A052486(n+1), A391416(n+1)]`
-/

namespace A372404.P12928548298773602114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391416 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P12928548298773602114

/-! ## A372404.P13705551580717983664

`∪[A359280(n+1), A372695(n+1)]`
-/

namespace A372404.P13705551580717983664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P13705551580717983664

/-! ## A372404.P13463922817505233668

`∪[A359280(n+1), A376936(n+1)]`
-/

namespace A372404.P13463922817505233668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P13463922817505233668

/-! ## A372404.P16866052046856426

`∪[A359280(n+1), A387255(n+1)]`
-/

namespace A372404.P16866052046856426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387255 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P16866052046856426

/-! ## A372404.P18283419052639955788

`∪[A359280(n+1), A388304(n+1)]`
-/

namespace A372404.P18283419052639955788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388304 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P18283419052639955788

/-! ## A372404.P14513755510658308543

`∪[A359280(n+1), A391416(n+1)]`
-/

namespace A372404.P14513755510658308543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391416 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P14513755510658308543

/-! ## A372404.P8400123162437116555

`∪[A372695(n+1), A389558(n+1)]`
-/

namespace A372404.P8400123162437116555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372695 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389558 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P8400123162437116555

/-! ## A372404.P1852236720260437976

`∪[A376936(n+1), A389558(n+1)]`
-/

namespace A372404.P1852236720260437976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389558 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P1852236720260437976

/-! ## A372404.P16071882565168968775

`∪[A376936(n+1), A391491(n+1)]`
-/

namespace A372404.P16071882565168968775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391491 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P16071882565168968775

/-! ## A372404.P12579222336451129796

`∩[A286708(n+1), A320966(n+1)]`
-/

namespace A372404.P12579222336451129796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P12579222336451129796

/-! ## A372404.P2826353173483320588

`∩[A001694(n+1), A389528(n+1)]`
-/

namespace A372404.P2826353173483320588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P2826353173483320588

/-! ## A372404.P16022284516066863219

`∩[A286708(n+1), A389528(n+1)]`
-/

namespace A372404.P16022284516066863219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P16022284516066863219

/-! ## A372404.P15136618623827145569

`∩[A320966(n+1), A389528(n+1)]`
-/

namespace A372404.P15136618623827145569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P15136618623827145569

/-! ## A372404.P17450533775903356762

`∩[A059172(n+1), A286708(n+1)]`
-/

namespace A372404.P17450533775903356762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P17450533775903356762

/-! ## A372404.P15610575389084085805

`∩[A320966(n+1), A370266(n+1)]`
-/

namespace A372404.P15610575389084085805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370266 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P15610575389084085805

/-! ## A372404.P2684198116726916379

`∩[A286708(n+1), A360558(n+1)]`
-/

namespace A372404.P2684198116726916379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360558 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P2684198116726916379

/-! ## A372404.P6626472874359223010

`∩[A036785(n+1), A320966(n+1)]`
-/

namespace A372404.P6626472874359223010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P6626472874359223010

/-! ## A372404.P10430099524717233951

`∪[A359280(n+1), A390905(n+1)]`
-/

namespace A372404.P10430099524717233951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390905 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P10430099524717233951

/-! ## A372404.P9921614515640106057

`∩[A320966(n+1), A361098(n+1)]`
-/

namespace A372404.P9921614515640106057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P9921614515640106057

/-! ## A372404.P5810226616196756603

`∩[A320966(n+1), A398375(n+1)]`
-/

namespace A372404.P5810226616196756603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372404.P5810226616196756603

/-!
# A372405: Exponentially powerful numbers whose prime factorization exponents are all powerful numbers > 1.

The programs for A372405, there is no canonical definition to state claims against.
-/

/-! ## A372405.P16166147710125216854

`∏{e}[A000244(n), A277562(#)]`
-/

namespace A372405.P16166147710125216854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A277562 (Nat.factorization (f1 n).natAbs p)

end

end A372405.P16166147710125216854

/-! ## A372405.P333924371732233342

`record[A057521(A361177(n+1))]`
-/

namespace A372405.P333924371732233342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A361177 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372405.P333924371732233342

/-! ## A372405.P1884748289196880506

`filter[A389500(n+1), A216280(#)]`
-/

namespace A372405.P1884748289196880506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389500 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A216280 (f1 j).toNat = 1) n)

end

end A372405.P1884748289196880506

/-! ## A372405.P9967626816106380435

`filter[A001694(n+1), A392450(#)]`
-/

namespace A372405.P9967626816106380435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A392450 (f1 j).toNat = 1) n)

end

end A372405.P9967626816106380435

/-! ## A372405.P5901763620557352849

`filter[A361177(n+1), A075802(#)]`
-/

namespace A372405.P5901763620557352849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A372405.P5901763620557352849

/-!
# A372406: a(n) is the size of the largest set of positive integers S from 1..prime(n)-1 such that for any subset R of S, Sum {R} + prime(n) is prime.

The programs for A372406, there is no canonical definition to state claims against.
-/

/-! ## A372406.P15852565852894652034

`A055642(n*A085790(3+n)-A337485(n))`
-/

namespace A372406.P15852565852894652034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 ((n : ℤ) * A085790 (3 + n) - A337485 n).toNat

end

end A372406.P15852565852894652034

/-! ## A372406.P7906380679264947539

`A055642(n*A085790(n+3))`
-/

namespace A372406.P7906380679264947539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 ((n : ℤ) * A085790 (n + 3)).toNat

end

end A372406.P7906380679264947539

/-! ## A372406.P262973330992899542

`A081604(n-A128113(3*n+1))`
-/

namespace A372406.P262973330992899542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 ((n : ℤ) - A128113 (3 * n + 1)).toNat

end

end A372406.P262973330992899542

/-! ## A372406.P1933988020098084617

`A043568(A191211(3*n+1)+A174905(n+1))`
-/

namespace A372406.P1933988020098084617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043568 (A191211 (3 * n + 1) + A174905 (n + 1)).toNat

end

end A372406.P1933988020098084617

/-! ## A372406.P1285485331753684188

`floor(A326669(2*(n+1))/A083088(n+4))+1`
-/

namespace A372406.P1285485331753684188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A326669 (2 * (n + 1)) : ℚ) / (A083088 (n + 4) : ℚ)⌋ + 1

end

end A372406.P1285485331753684188

/-!
# A372410: Coefficient of x^n in the expansion of ( (1-x+x^2) / (1-x)^3 )^n.

The programs for A372410, there is no canonical definition to state claims against.
-/

/-! ## A372410.P15311049567435734732

`A124279(A139274(n))`
-/

namespace A372410.P15311049567435734732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124279 (A139274 n).toNat

end

end A372410.P15311049567435734732

/-! ## A372410.P14643616408723645290

`A005185(A278396(n)+A010815(n))`
-/

namespace A372410.P14643616408723645290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (A278396 n + A010815 n).toNat

end

end A372410.P14643616408723645290

/-!
# A372411: Coefficient of x^n in the expansion of ( (1-x+x^2)^2 / (1-x)^3 )^n.

The programs for A372411, there is no canonical definition to state claims against.
-/

/-! ## A372411.P7821672797509085470

`∑{#}[n, (-1)^(n-#)*C(n, #)*A372415(#)]`
-/

namespace A372411.P7821672797509085470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A372415 k : ℚ)

end

end A372411.P7821672797509085470

/-! ## A372411.P8697887311293985347

`A116407(∑[4*n])`
-/

namespace A372411.P8697887311293985347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116407 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A372411.P8697887311293985347

/-!
# A372412: Coefficient of x^n in the expansion of ( (1-x+x^2) / (1-x) )^(3*n).

The programs for A372412, there is no canonical definition to state claims against.
-/

/-! ## A372412.P13042709431291116350

`A097230(A139274(n))`
-/

namespace A372412.P13042709431291116350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097230 (A139274 n).toNat

end

end A372412.P13042709431291116350

/-!
# A372414: Coefficient of x^n in the expansion of ( (1-x+x^3) / (1-x)^2 )^n.

The programs for A372414, there is no canonical definition to state claims against.
-/

/-! ## A372414.P8325659667203852987

`∑{#}[n, C(n, #)*A389324(#)]`
-/

namespace A372414.P8325659667203852987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A389324 k

end

end A372414.P8325659667203852987

/-! ## A372414.P1227890234028016989

`A296045(n)-A185264(A000032(n))`
-/

namespace A372414.P1227890234028016989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296045 n - A185264 (A000032 n).toNat

end

end A372414.P1227890234028016989

/-! ## A372414.P14191064072965517687

`xor(A296045(n), A359896(A075851(n)))`
-/

namespace A372414.P14191064072965517687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A296045 n) (A359896 (A075851 n).toNat)

end

end A372414.P14191064072965517687

/-! ## A372414.P3928066366964783041

`A296045(n)-A326221(A085298(n+1))`
-/

namespace A372414.P3928066366964783041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296045 n - A326221 (A085298 (n + 1)).toNat

end

end A372414.P3928066366964783041

/-!
# A372415: Coefficient of x^n in the expansion of ( (1-x+x^3) / (1-x)^3 )^n.

The programs for A372415, there is no canonical definition to state claims against.
-/

/-! ## A372415.P17409487961298088933

`∑{#}[n, C(n, #)*A372411(#)]`
-/

namespace A372415.P17409487961298088933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A372411 k

end

end A372415.P17409487961298088933

/-!
# A372417: Coefficient of x^n in the expansion of ( (1-x+x^3)^2 / (1-x)^3 )^n.

The programs for A372417, there is no canonical definition to state claims against.
-/

/-! ## A372417.P18345904574505713399

`A008618(A016269(n)-A006452(n))`
-/

namespace A372417.P18345904574505713399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A016269 n - A006452 n).toNat

end

end A372417.P18345904574505713399

/-! ## A372417.P7443258904967312970

`A165125(A002457(n)-A000217(n))`
-/

namespace A372417.P7443258904967312970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165125 (A002457 n - A000217 n).toNat

end

end A372417.P7443258904967312970

/-!
# A372418: Expansion of (1/x) * Series_Reversion( x * (1-x)^2 / (1-x+x^3)^2 ).

The programs for A372418, there is no canonical definition to state claims against.
-/

/-! ## A372418.P9829975432025916986

`A309589(A369011(n))`
-/

namespace A372418.P9829975432025916986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309589 (A369011 n).toNat

end

end A372418.P9829975432025916986

/-!
# A372419: Products of prime triples (p, p+4, p+6) where p = A022005(n).

The programs for A372419, there is no canonical definition to state claims against.
-/

/-! ## A372419.P6278401384826633004

`A022005(n+1)*A073649(n+1)*A098413(n+1)`
-/

namespace A372419.P6278401384826633004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022005 (n + 1) * A073649 (n + 1) * A098413 (n + 1)

end

end A372419.P6278401384826633004

/-! ## A372419.P14216145073504231973

`∩[A195118(n+1), A375008(n+1)]`
-/

namespace A372419.P14216145073504231973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195118 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375008 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372419.P14216145073504231973

/-!
# A372420: Expansion of (1 + x) / ((1 - 2*x)*sqrt(1 - 4*x)).

The programs for A372420, the canonical program `A372420.P2955460865026778528` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372420 has offset 0).

The definition of A372420 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A028270, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372420.P2955460865026778528

`2*a(n-1)+A028270(n)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372420

/-- `2*a(n-1)+A028270(n)` -/
def P2955460865026778528.Spec : Prop :=
  ∀ n, P2955460865026778528.a n = A372420 n

theorem P2955460865026778528.correct : P2955460865026778528.Spec := by
  intro n
  simp only [A372420]

end A372420

/-! ## A372420.P10860498311730400138

`4*A000984(n)-3*A029759(n)`
-/

namespace A372420.P10860498311730400138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000984 n - 3 * A029759 n

end

end A372420.P10860498311730400138

namespace A372420

/-- `4*A000984(n)-3*A029759(n)` -/
def P10860498311730400138.Spec : Prop :=
  ∀ n, P10860498311730400138.a n = A372420 n

end A372420

/-! ## A372420.P16298559982260555211

`(5*A188622(n)-2*A126966(n))/3`
-/

namespace A372420.P16298559982260555211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * A188622 n - 2 * A126966 n : ℚ) / 3

end

end A372420.P16298559982260555211

namespace A372420

/-- `(5*A188622(n)-2*A126966(n))/3` -/
def P16298559982260555211.Spec : Prop :=
  ∀ n, P16298559982260555211.a n = (A372420 n : ℚ)

end A372420

/-! ## A372420.P13205343205099029807

`2*a(n-1)+C(2*n, n)+C(2*n-2, n-1)` with `a(0)=1`
-/

namespace A372420.P13205343205099029807
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + Nat.choose (2 * n) n + Nat.choose ((2 * n : ℤ) - 2).toNat ((n : ℤ) - 1).toNat

end

end A372420.P13205343205099029807

namespace A372420

/-- `2*a(n-1)+C(2*n, n)+C(2*n-2, n-1)` -/
def P13205343205099029807.Spec : Prop :=
  ∀ n, (P13205343205099029807.a n : ℤ) = A372420 n

end A372420

/-! ## A372420.P5348848834909160430

`C(2*n, n)+3*∑{#}[n-1, 2^(n-#-1)*C(2*#, #)]`
-/

namespace A372420.P5348848834909160430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) + 3 * (∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) - 1 : ℤ) * (Nat.choose (2 * k) k : ℚ))

end

end A372420.P5348848834909160430

namespace A372420

/-- `C(2*n, n)+3*∑{#}[n-1, 2^(n-#-1)*C(2*#, #)]` -/
def P5348848834909160430.Spec : Prop :=
  ∀ n, P5348848834909160430.a n = (A372420 n : ℚ)

end A372420

/-! ## A372420.P15708804393075650452

`2*A188622(n)-A029759(n)`
-/

namespace A372420.P15708804393075650452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188622 n - A029759 n

end

end A372420.P15708804393075650452

namespace A372420

/-- `2*A188622(n)-A029759(n)` -/
def P15708804393075650452.Spec : Prop :=
  ∀ n, P15708804393075650452.a n = A372420 n

end A372420

/-! ## A372420.P16286461268584441393

`2*A082590(n)-A188622(n)`
-/

namespace A372420.P16286461268584441393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082590 n - A188622 n

end

end A372420.P16286461268584441393

namespace A372420

/-- `2*A082590(n)-A188622(n)` -/
def P16286461268584441393.Spec : Prop :=
  ∀ n, P16286461268584441393.a n = A372420 n

end A372420

/-! ## A372420.P4742854883072832958

`(A372239(n)+A082590(n))/2`
-/

namespace A372420.P4742854883072832958
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372239 n + A082590 n : ℚ) / 2

end

end A372420.P4742854883072832958

namespace A372420

/-- `(A372239(n)+A082590(n))/2` -/
def P4742854883072832958.Spec : Prop :=
  ∀ n, P4742854883072832958.a n = (A372420 n : ℚ)

end A372420

/-! ## A372420.P17197203874482339790

`(A372611(n)+A188622(n))/2`
-/

namespace A372420.P17197203874482339790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372611 n + A188622 n : ℚ) / 2

end

end A372420.P17197203874482339790

namespace A372420

/-- `(A372611(n)+A188622(n))/2` -/
def P17197203874482339790.Spec : Prop :=
  ∀ n, P17197203874482339790.a n = (A372420 n : ℚ)

end A372420

/-! ## A372420.P6780315267322655282

`2*A372239(n)-A372611(n)`
-/

namespace A372420.P6780315267322655282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A372239 n - A372611 n

end

end A372420.P6780315267322655282

namespace A372420

/-- `2*A372239(n)-A372611(n)` -/
def P6780315267322655282.Spec : Prop :=
  ∀ n, P6780315267322655282.a n = A372420 n

end A372420

/-! ## A372420.P16800381495271955967

`A029759(n)+A082590(n)-A126966(n)`
-/

namespace A372420.P16800381495271955967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029759 n + (A082590 n - A126966 n)

end

end A372420.P16800381495271955967

namespace A372420

/-- `A029759(n)+A082590(n)-A126966(n)` -/
def P16800381495271955967.Spec : Prop :=
  ∀ n, P16800381495271955967.a n = A372420 n

end A372420

/-! ## A372420.P15743392828178046631

`A082590(n)+A188622(n)-A000984(n)`
-/

namespace A372420.P15743392828178046631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082590 n + (A188622 n - A000984 n)

end

end A372420.P15743392828178046631

namespace A372420

/-- `A082590(n)+A188622(n)-A000984(n)` -/
def P15743392828178046631.Spec : Prop :=
  ∀ n, P15743392828178046631.a n = A372420 n

end A372420

/-! ## A372420.P2034242951950016756

`A000984(n)+A188622(n)-A126966(n)`
-/

namespace A372420.P2034242951950016756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A188622 n - A126966 n)

end

end A372420.P2034242951950016756

namespace A372420

/-- `A000984(n)+A188622(n)-A126966(n)` -/
def P2034242951950016756.Spec : Prop :=
  ∀ n, P2034242951950016756.a n = A372420 n

end A372420

/-! ## A372420.P11549829129420485729

`A029759(n)+A372239(n)-A000984(n)`
-/

namespace A372420.P11549829129420485729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029759 n + (A372239 n - A000984 n)

end

end A372420.P11549829129420485729

namespace A372420

/-- `A029759(n)+A372239(n)-A000984(n)` -/
def P11549829129420485729.Spec : Prop :=
  ∀ n, P11549829129420485729.a n = A372420 n

end A372420

/-! ## A372420.P14003168522622947563

`A000984(n)+A372611(n)-A082590(n)`
-/

namespace A372420.P14003168522622947563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A372611 n - A082590 n)

end

end A372420.P14003168522622947563

namespace A372420

/-- `A000984(n)+A372611(n)-A082590(n)` -/
def P14003168522622947563.Spec : Prop :=
  ∀ n, P14003168522622947563.a n = A372420 n

end A372420

/-! ## A372420.P8932222300127728515

`A126966(n)+A372611(n)-A000984(n)`
-/

namespace A372420.P8932222300127728515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126966 n + (A372611 n - A000984 n)

end

end A372420.P8932222300127728515

namespace A372420

/-- `A126966(n)+A372611(n)-A000984(n)` -/
def P8932222300127728515.Spec : Prop :=
  ∀ n, P8932222300127728515.a n = A372420 n

end A372420

/-! ## A372420.P10969844308007275247

`A126966(n)+A372239(n)-A029759(n)`
-/

namespace A372420.P10969844308007275247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126966 n + (A372239 n - A029759 n)

end

end A372420.P10969844308007275247

namespace A372420

/-- `A126966(n)+A372239(n)-A029759(n)` -/
def P10969844308007275247.Spec : Prop :=
  ∀ n, P10969844308007275247.a n = A372420 n

end A372420

/-! ## A372420.P4086775835964838814

`A188622(n)+A372239(n)-A082590(n)`
-/

namespace A372420.P4086775835964838814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188622 n + (A372239 n - A082590 n)

end

end A372420.P4086775835964838814

namespace A372420

/-- `A188622(n)+A372239(n)-A082590(n)` -/
def P4086775835964838814.Spec : Prop :=
  ∀ n, P4086775835964838814.a n = A372420 n

end A372420

/-! ## A372420.P16805393308897581400

`A082590(n)+A372611(n)-A372239(n)`
-/

namespace A372420.P16805393308897581400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082590 n + (A372611 n - A372239 n)

end

end A372420.P16805393308897581400

namespace A372420

/-- `A082590(n)+A372611(n)-A372239(n)` -/
def P16805393308897581400.Spec : Prop :=
  ∀ n, P16805393308897581400.a n = A372420 n

end A372420

/-!
# A372421: Number of steps required to kill the hydra in a version of the hydra game (see comments) where, at each step, the rightmost head is chopped off and new heads grow to the left.

The programs for A372421, the canonical program `A372421.P10170577374281833840` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372421 has offset 0).

The definition of A372421 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372421.P151230186669011896

`a(n-1)*(a(n-1)+1)/2+n` with `a(0)=0, a(1)=1`
-/

namespace A372421.P151230186669011896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) * (a (n - 1) + 1) / 2 + (n : ℚ)

end

end A372421.P151230186669011896

namespace A372421

/-- `a(n-1)*(a(n-1)+1)/2+n` -/
def P151230186669011896.Spec : Prop :=
  ∀ n, P151230186669011896.a n = (A372421 n : ℚ)

end A372421

/-! ## A372421.P10170577374281833840

`A000217(a(n-1))+n` with `a(0)=0`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A372421

/-- `A000217(a(n-1))+n` -/
def P10170577374281833840.Spec : Prop :=
  ∀ n, P10170577374281833840.a n = A372421 n

theorem P10170577374281833840.correct : P10170577374281833840.Spec := by
  intro n
  simp only [A372421]

end A372421

/-! ## A372421.P13908456380774206842

`record[C(1+T(n-1,k-1), 2)+col(n)]` with `a(0)=0`
-/

namespace A372421.P13908456380774206842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.choose (1 + SequenceMachineLib.triUpLeft f1 n) 2 + SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372421.P13908456380774206842

namespace A372421

/-- `record[C(1+T(n-1,k-1), 2)+col(n)]` -/
def P13908456380774206842.Spec : Prop :=
  ∀ n, (P13908456380774206842.a n : ℤ) = A372421 n

end A372421

/-! ## A372421.P16471093234293096864

`C(1+a(n-1), 2)+n` with `a(0)=0`
-/

namespace A372421.P16471093234293096864
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.choose (1 + a (n - 1)) 2 + n

end

end A372421.P16471093234293096864

namespace A372421

/-- `C(1+a(n-1), 2)+n` -/
def P16471093234293096864.Spec : Prop :=
  ∀ n, (P16471093234293096864.a n : ℤ) = A372421 n

end A372421

/-! ## A372421.P13685304620985339282

`(a(n-1)+a(n-1)²)/2+n` with `a(0)=0`
-/

namespace A372421.P13685304620985339282
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) + a (n - 1) ^ 2) / 2 + (n : ℚ)

end

end A372421.P13685304620985339282

namespace A372421

/-- `(a(n-1)+a(n-1)²)/2+n` -/
def P13685304620985339282.Spec : Prop :=
  ∀ n, P13685304620985339282.a n = (A372421 n : ℚ)

end A372421

/-!
# A372422: a(n) is the numerator of the expected depth of the tree representing the process of eliminating from n people a random group by tossing coins, and repeating this process recursively until a single loser is determined.

The programs for A372422, there is no canonical definition to state claims against.
-/

/-! ## A372422.P9839577510016714434

`A364959(a(n-1))` with `a(0)=0, a(1)=2, a(2)=7, a(3)=8`
-/

namespace A372422.P9839577510016714434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 7, 8] fun n a =>
  A364959 (a (n - 1)).toNat

end

end A372422.P9839577510016714434

/-!
# A372425: a(n) are the denominators corresponding to A372424(n).

The programs for A372425, there is no canonical definition to state claims against.
-/

/-! ## A372425.P16161572884052184901

`∑[col(record[A108353(n)])]`
-/

namespace A372425.P16161572884052184901
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108353 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372425.P16161572884052184901

/-!
# A372427: Numbers whose binary indices and prime indices have the same sum.

The programs for A372427, the canonical program `A372427.P14110798045514319618` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372427 has offset 1).

The definition of A372427 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372427.P28600593912978628

`eq[0, A372428(n+1)]+1`
-/

namespace A372427.P28600593912978628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372428 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A372427.P28600593912978628

namespace A372427

/-- `eq[0, A372428(n+1)]+1` -/
def P28600593912978628.Spec : Prop :=
  ∀ n, (P28600593912978628.a n : ℤ) = A372427 (n + 1)

end A372427

/-! ## A372427.P13005042882023168864

`eq[0, A372428(A028310(n))]`
-/

namespace A372427.P13005042882023168864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372428 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372427.P13005042882023168864

namespace A372427

/-- `eq[0, A372428(A028310(n))]` -/
def P13005042882023168864.Spec : Prop :=
  ∀ n, (P13005042882023168864.a n : ℤ) = A372427 (n + 1)

end A372427

/-! ## A372427.P14110798045514319618

`eq[A029931(n+1), A056239(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372427

/-- `eq[A029931(n+1), A056239(n+1)]+1` -/
def P14110798045514319618.Spec : Prop :=
  ∀ n, (P14110798045514319618.a n : ℤ) = A372427 (n + 1)

theorem P14110798045514319618.correct : P14110798045514319618.Spec := by
  intro n
  simp only [A372427, Nat.add_sub_cancel]

end A372427

/-!
# A372428: Sum of binary indices of n minus sum of prime indices of n.

The programs for A372428, the canonical program `A372428.P2818152399425757244` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372428 has offset 1).

The definition of A372428 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A029931, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372428.P2818152399425757244

`A029931(n+1)-A056239(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372428

/-- `A029931(n+1)-A056239(n+1)` -/
def P2818152399425757244.Spec : Prop :=
  ∀ n, P2818152399425757244.a n = A372428 (n + 1)

theorem P2818152399425757244.correct : P2818152399425757244.Spec := by
  intro n
  simp only [A372428, Nat.add_sub_cancel]

end A372428

/-! ## A372428.P4618659592783975587

`∑[1-val(n+1, 2)*(val(n+1, 2)-1)/2]-A056239(n+1)`
-/

namespace A372428.P4618659592783975587
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - ((SequenceMachineLib.valuation (n + 1) 2 : ℤ) * ((SequenceMachineLib.valuation (n + 1) 2 : ℤ) - 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A056239 (n + 1) : ℚ)

end

end A372428.P4618659592783975587

namespace A372428

/-- `∑[1-val(n+1, 2)*(val(n+1, 2)-1)/2]-A056239(n+1)` -/
def P4618659592783975587.Spec : Prop :=
  ∀ n, P4618659592783975587.a n = (A372428 (n + 1) : ℚ)

end A372428

/-! ## A372428.P14951658276025375300

`∑[A087810(1+n)]-A056239(n+1)`
-/

namespace A372428.P14951658276025375300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087810 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A056239 (n + 1)

end

end A372428.P14951658276025375300

namespace A372428

/-- `∑[A087810(1+n)]-A056239(n+1)` -/
def P14951658276025375300.Spec : Prop :=
  ∀ n, P14951658276025375300.a n = A372428 (n + 1)

end A372428

/-! ## A372428.P16772229014081857174

`∑[A087810(n+1)]-(A316436(2*(n+1))-1)`
-/

namespace A372428.P16772229014081857174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A316436 (2 * (n + 1)) - 1)

end

end A372428.P16772229014081857174

namespace A372428

/-- `∑[A087810(n+1)]-(A316436(2*(n+1))-1)` -/
def P16772229014081857174.Spec : Prop :=
  ∀ n, P16772229014081857174.a n = A372428 (n + 1)

end A372428

/-! ## A372428.P14313681930162715764

`A029931(n+1)-(A334201(n+1)+A061395(n+1))`
-/

namespace A372428.P14313681930162715764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (n + 1) - (A334201 (n + 1) + A061395 (n + 1))

end

end A372428.P14313681930162715764

namespace A372428

/-- `A029931(n+1)-(A334201(n+1)+A061395(n+1))` -/
def P14313681930162715764.Spec : Prop :=
  ∀ n, P14313681930162715764.a n = A372428 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14313681930162715764.correct : P14313681930162715764.Spec := by
  sequence_tactic Tactics.unfold_references [A372428] [A372428.P14313681930162715764.a, A372428.P2818152399425757244.a] [A029931, A029931.P9873769426762813119.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A334201, A334201.P4094470148935734367.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A029837, A029837.P1050578713049589.a, A029930, A029930.P11577499233529821410.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a] {features := ["zpow", "choose"]}

end A372428

/-! ## A372428.P886200733011214189

`A359042(A059893(n+1))-A056239(n+1)`
-/

namespace A372428.P886200733011214189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359042 (A059893 (n + 1)).toNat - A056239 (n + 1)

end

end A372428.P886200733011214189

namespace A372428

/-- `A359042(A059893(n+1))-A056239(n+1)` -/
def P886200733011214189.Spec : Prop :=
  ∀ n, P886200733011214189.a n = A372428 (n + 1)

end A372428

/-! ## A372428.P12903504174820561845

`A073642(2*(n+1))-A056239(n+1)`
-/

namespace A372428.P12903504174820561845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (2 * (n + 1)) - A056239 (n + 1)

end

end A372428.P12903504174820561845

namespace A372428

/-- `A073642(2*(n+1))-A056239(n+1)` -/
def P12903504174820561845.Spec : Prop :=
  ∀ n, P12903504174820561845.a n = A372428 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12903504174820561845.correct : P12903504174820561845.Spec := by
  sequence_tactic Tactics.window7_closers_references [A372428] [A372428.P12903504174820561845.a, A372428.P2818152399425757244.a] [A029931, A029931.P9873769426762813119.a, A056239, A056239.P13287054745083951466.a, A073642, A073642.P15123079599203656975.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A029930, A029930.P11577499233529821410.a, A108951, A108951.P1294613322156543690.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a]

end A372428

/-! ## A372428.P764269821760442488

`A055941(A048678(2*(n+1)))-A056239(n+1)`
-/

namespace A372428.P764269821760442488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055941 (A048678 (2 * (n + 1))).toNat - A056239 (n + 1)

end

end A372428.P764269821760442488

namespace A372428

/-- `A055941(A048678(2*(n+1)))-A056239(n+1)` -/
def P764269821760442488.Spec : Prop :=
  ∀ n, P764269821760442488.a n = A372428 (n + 1)

end A372428

/-! ## A372428.P13336803677839958300

`A056239(A019565(n+1))-A056239(n+1)`
-/

namespace A372428.P13336803677839958300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A019565 (n + 1)).toNat - A056239 (n + 1)

end

end A372428.P13336803677839958300

namespace A372428

/-- `A056239(A019565(n+1))-A056239(n+1)` -/
def P13336803677839958300.Spec : Prop :=
  ∀ n, P13336803677839958300.a n = A372428 (n + 1)

end A372428

/-! ## A372428.P7680607425425432125

`A056239(A057335(n+1))-A056239(n+1)`
-/

namespace A372428.P7680607425425432125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A057335 (n + 1)).toNat - A056239 (n + 1)

end

end A372428.P7680607425425432125

namespace A372428

/-- `A056239(A057335(n+1))-A056239(n+1)` -/
def P7680607425425432125.Spec : Prop :=
  ∀ n, P7680607425425432125.a n = A372428 (n + 1)

end A372428

/-!
# A372429: Sum of binary indices of prime(n). Sum of positions of ones in the reversed binary expansion of prime(n).

The programs for A372429, the canonical program `A372429.P2891483980674476118` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372429 has offset 1).

The definition of A372429 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A029931, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372429.P2891483980674476118

`A029931(A000040(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372429

/-- `A029931(A000040(n+1))` -/
def P2891483980674476118.Spec : Prop :=
  ∀ n, P2891483980674476118.a n = A372429 (n + 1)

theorem P2891483980674476118.correct : P2891483980674476118.Spec := by
  intro n
  simp only [A372429, Nat.add_sub_cancel]

end A372429

/-! ## A372429.P11927920671190284530

`A029931(Δ[A007504(n)])`
-/

namespace A372429.P11927920671190284530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (f1 (n + 1) - f1 n).toNat

end

end A372429.P11927920671190284530

namespace A372429

/-- `A029931(Δ[A007504(n)])` -/
def P11927920671190284530.Spec : Prop :=
  ∀ n, P11927920671190284530.a n = A372429 (n + 1)

end A372429

/-! ## A372429.P17746023410303381127

`A227192(A338524(n+1))`
-/

namespace A372429.P17746023410303381127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227192 (A338524 (n + 1)).toNat

end

end A372429.P17746023410303381127

namespace A372429

/-- `A227192(A338524(n+1))` -/
def P17746023410303381127.Spec : Prop :=
  ∀ n, P17746023410303381127.a n = A372429 (n + 1)

end A372429

/-! ## A372429.P606175206091956846

`A073642(A072055(n+1))`
-/

namespace A372429.P606175206091956846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (A072055 (n + 1)).toNat

end

end A372429.P606175206091956846

namespace A372429

/-- `A073642(A072055(n+1))` -/
def P606175206091956846.Spec : Prop :=
  ∀ n, P606175206091956846.a n = A372429 (n + 1)

end A372429

/-! ## A372429.P8749498108881412636

`A066328(A109163(n+1))`
-/

namespace A372429.P8749498108881412636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A109163 (n + 1)).toNat

end

end A372429.P8749498108881412636

namespace A372429

/-- `A066328(A109163(n+1))` -/
def P8749498108881412636.Spec : Prop :=
  ∀ n, P8749498108881412636.a n = A372429 (n + 1)

end A372429

/-!
# A372430: Positive integers k such that the distinct prime indices of k are a subset of the binary indices of k.

The programs for A372430, there is no canonical definition to state claims against.
-/

/-! ## A372430.P6059852969320390231

`eq[A007947(n+1), A351556(n+1)]+1`
-/

namespace A372430.P6059852969320390231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351556 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A372430.P6059852969320390231

/-!
# A372431: Positive integers k such that the prime indices of k are disjoint from the binary indices of k.

The programs for A372431, the canonical program `A372431.P14781567540453313129` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372431 has offset 1).

The definition of A372431 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372431.P14781567540453313129

`lt[n*A351558(n), n]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372431

/-- `lt[n*A351558(n), n]` -/
def P14781567540453313129.Spec : Prop :=
  ∀ n, (P14781567540453313129.a n : ℤ) = A372431 (n + 1)

theorem P14781567540453313129.correct : P14781567540453313129.Spec := by
  intro n
  simp only [A372431, Nat.add_sub_cancel]

end A372431

/-! ## A372431.P16368718127550331352

`eq[0, A351558(1+n)]+1`
-/

namespace A372431.P16368718127550331352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351558 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A372431.P16368718127550331352

namespace A372431

/-- `eq[0, A351558(1+n)]+1` -/
def P16368718127550331352.Spec : Prop :=
  ∀ n, (P16368718127550331352.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P5274062529296675688

`eq[1, A351556(1+n)]+1`
-/

namespace A372431.P5274062529296675688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351556 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A372431.P5274062529296675688

namespace A372431

/-- `eq[1, A351556(1+n)]+1` -/
def P5274062529296675688.Spec : Prop :=
  ∀ n, (P5274062529296675688.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P18421004772707367884

`comp[A372432(n+1)-1]+1`
-/

namespace A372431.P18421004772707367884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372432 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A372431.P18421004772707367884

namespace A372431

/-- `comp[A372432(n+1)-1]+1` -/
def P18421004772707367884.Spec : Prop :=
  ∀ n, (P18421004772707367884.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P17035385039143184339

`eq[A000038(n), A351558(n)]`
-/

namespace A372431.P17035385039143184339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351558 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372431.P17035385039143184339

namespace A372431

/-- `eq[A000038(n), A351558(n)]` -/
def P17035385039143184339.Spec : Prop :=
  ∀ n, (P17035385039143184339.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P15905656931598059655

`comp[lt[1, gcd(n, A019565(n))]-1]+1`
-/

namespace A372431.P15905656931598059655
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A019565 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j < f3 j) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A372431.P15905656931598059655

namespace A372431

/-- `comp[lt[1, gcd(n, A019565(n))]-1]+1` -/
def P15905656931598059655.Spec : Prop :=
  ∀ n, (P15905656931598059655.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P14980495426853134499

`eq[A000007(n), A351558(n)]`
-/

namespace A372431.P14980495426853134499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351558 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372431.P14980495426853134499

namespace A372431

/-- `eq[A000007(n), A351558(n)]` -/
def P14980495426853134499.Spec : Prop :=
  ∀ n, (P14980495426853134499.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P11210283138656560384

`eq[A054977(n), A351556(n)]`
-/

namespace A372431.P11210283138656560384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351556 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372431.P11210283138656560384

namespace A372431

/-- `eq[A054977(n), A351556(n)]` -/
def P11210283138656560384.Spec : Prop :=
  ∀ n, (P11210283138656560384.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P11664234571746438873

`eq[A057427(n), A351556(n)]`
-/

namespace A372431.P11664234571746438873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351556 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372431.P11664234571746438873

namespace A372431

/-- `eq[A057427(n), A351556(n)]` -/
def P11664234571746438873.Spec : Prop :=
  ∀ n, (P11664234571746438873.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P13218438648273267709

`eq[A158388(n), A351556(n)]`
-/

namespace A372431.P13218438648273267709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351556 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372431.P13218438648273267709

namespace A372431

/-- `eq[A158388(n), A351556(n)]` -/
def P13218438648273267709.Spec : Prop :=
  ∀ n, (P13218438648273267709.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P13682485532375694092

`eq[A154281(n+1), A351558(n)]`
-/

namespace A372431.P13682485532375694092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154281 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351558 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372431.P13682485532375694092

namespace A372431

/-- `eq[A154281(n+1), A351558(n)]` -/
def P13682485532375694092.Spec : Prop :=
  ∀ n, (P13682485532375694092.a n : ℤ) = A372431 (n + 1)

end A372431

/-! ## A372431.P15002271072703378589

`eq[A154282(n+1), A351558(n)]`
-/

namespace A372431.P15002271072703378589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154282 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351558 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372431.P15002271072703378589

namespace A372431

/-- `eq[A154282(n+1), A351558(n)]` -/
def P15002271072703378589.Spec : Prop :=
  ∀ n, (P15002271072703378589.a n : ℤ) = A372431 (n + 1)

end A372431

/-!
# A372432: Positive integers k such that the prime indices of k are not disjoint from the binary indices of k.

The programs for A372432, the canonical program `A372432.P532775069842041567` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372432 has offset 1).

The definition of A372432 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372432.P532775069842041567

`lt[0, A351558(n)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372432

/-- `lt[0, A351558(n)]` -/
def P532775069842041567.Spec : Prop :=
  ∀ n, (P532775069842041567.a n : ℤ) = A372432 (n + 1)

theorem P532775069842041567.correct : P532775069842041567.Spec := by
  intro n
  simp only [A372432, Nat.add_sub_cancel]

end A372432

/-! ## A372432.P9191694633009106769

`lt[1, A351556(n)]`
-/

namespace A372432.P9191694633009106769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351556 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A372432.P9191694633009106769

namespace A372432

/-- `lt[1, A351556(n)]` -/
def P9191694633009106769.Spec : Prop :=
  ∀ n, (P9191694633009106769.a n : ℤ) = A372432 (n + 1)

end A372432

/-! ## A372432.P4547522668757136881

`lt[1, gcd(n, A019565(n))]`
-/

namespace A372432.P4547522668757136881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A019565 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372432.P4547522668757136881

namespace A372432

/-- `lt[1, gcd(n, A019565(n))]` -/
def P4547522668757136881.Spec : Prop :=
  ∀ n, (P4547522668757136881.a n : ℤ) = A372432 (n + 1)

end A372432

/-! ## A372432.P12367493339646034936

`lt[1, gcd(n^4, A334110(n))]`
-/

namespace A372432.P12367493339646034936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n ^ 4 : ℤ) (A334110 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372432.P12367493339646034936

namespace A372432

/-- `lt[1, gcd(n^4, A334110(n))]` -/
def P12367493339646034936.Spec : Prop :=
  ∀ n, (P12367493339646034936.a n : ℤ) = A372432 (n + 1)

end A372432

/-! ## A372432.P3422958552601428121

`eq[A000038(n)², A000038(A351558(n))]`
-/

namespace A372432.P3422958552601428121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A351558 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372432.P3422958552601428121

namespace A372432

/-- `eq[A000038(n)², A000038(A351558(n))]` -/
def P3422958552601428121.Spec : Prop :=
  ∀ n, (P3422958552601428121.a n : ℤ) = A372432 (n + 1)

end A372432

/-! ## A372432.P17374342355406997790

`eq[1, A267084(A351556(n)²)]`
-/

namespace A372432.P17374342355406997790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267084 (A351556 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A372432.P17374342355406997790

namespace A372432

/-- `eq[1, A267084(A351556(n)²)]` -/
def P17374342355406997790.Spec : Prop :=
  ∀ n, (P17374342355406997790.a n : ℤ) = A372432 (n + 1)

end A372432

/-!
# A372433: Binary weight (number of ones in binary expansion) of the n-th squarefree number.

The programs for A372433, the canonical program `A372433.P16694252056645757235` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372433 has offset 1).

The definition of A372433 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372433.P16694252056645757235

`A000120(A005117(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372433

/-- `A000120(A005117(n+1))` -/
def P16694252056645757235.Spec : Prop :=
  ∀ n, P16694252056645757235.a n = A372433 (n + 1)

theorem P16694252056645757235.correct : P16694252056645757235.Spec := by
  intro n
  simp only [A372433, Nat.add_sub_cancel]

end A372433

/-! ## A372433.P5119558398631033777

`A372475(n+1)-A372472(n+1)`
-/

namespace A372433.P5119558398631033777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372475 (n + 1) - A372472 (n + 1)

end

end A372433.P5119558398631033777

namespace A372433

/-- `A372475(n+1)-A372472(n+1)` -/
def P5119558398631033777.Spec : Prop :=
  ∀ n, P5119558398631033777.a n = A372433 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5119558398631033777.correct : P5119558398631033777.Spec := by
  sequence_tactic Tactics.unfold_references [A372433] [A372433.P5119558398631033777.a, A372433.P16694252056645757235.a] [A000120, A000120.P2816527436160941581.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A372472, A372472.P1229961914939345524.a, A372475, A372475.P6789191976370700518.a, A005187, A005187.P3874015513960485494.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A023416, A023416.P8124303482289229133.a, A070939, A070939.P14677302147902843740.a] {features := []}

end A372433

/-! ## A372433.P11862367899809105334

`A000120(comp[A105570(n)])`
-/

namespace A372433.P11862367899809105334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A372433.P11862367899809105334

namespace A372433

/-- `A000120(comp[A105570(n)])` -/
def P11862367899809105334.Spec : Prop :=
  ∀ n, P11862367899809105334.a n = A372433 (n + 1)

end A372433

/-! ## A372433.P13227147287647565243

`A048881(A133466(n+1))`
-/

namespace A372433.P13227147287647565243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (A133466 (n + 1)).toNat

end

end A372433.P13227147287647565243

namespace A372433

/-- `A048881(A133466(n+1))` -/
def P13227147287647565243.Spec : Prop :=
  ∀ n, P13227147287647565243.a n = A372433 (n + 1)

end A372433

/-! ## A372433.P5061719143999496145

`A325121(A302491(n+1))`
-/

namespace A372433.P5061719143999496145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325121 (A302491 (n + 1)).toNat

end

end A372433.P5061719143999496145

namespace A372433

/-- `A325121(A302491(n+1))` -/
def P5061719143999496145.Spec : Prop :=
  ∀ n, P5061719143999496145.a n = A372433 (n + 1)

end A372433

/-!
# A372436: Numbers whose binary indices and prime indices have the same maximum.

The programs for A372436, the canonical program `A372436.P15347504831500709735` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372436 has offset 1).

The definition of A372436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 195 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372436.P15347504831500709735

`lt[A372442(n+2)², 1]+2`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372436

/-- `lt[A372442(n+2)², 1]+2` -/
def P15347504831500709735.Spec : Prop :=
  ∀ n, (P15347504831500709735.a n : ℤ) = A372436 (n + 1)

theorem P15347504831500709735.correct : P15347504831500709735.Spec := by
  intro n
  simp only [A372436, Nat.add_sub_cancel]

end A372436

/-! ## A372436.P12593623426269282806

`eq[A061395(C(2, n²)+n), A070939(n)]`
-/

namespace A372436.P12593623426269282806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Nat.choose 2 (n ^ 2) + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372436.P12593623426269282806

namespace A372436

/-- `eq[A061395(C(2, n²)+n), A070939(n)]` -/
def P12593623426269282806.Spec : Prop :=
  ∀ n, (P12593623426269282806.a n : ℤ) = A372436 (n + 1)

end A372436

/-! ## A372436.P4944820001114576070

`eq[A061395(A028310(n)), A070939(n)]`
-/

namespace A372436.P4944820001114576070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A372436.P4944820001114576070

namespace A372436

/-- `eq[A061395(A028310(n)), A070939(n)]` -/
def P4944820001114576070.Spec : Prop :=
  ∀ n, (P4944820001114576070.a n : ℤ) = A372436 (n + 1)

end A372436

/-! ## A372436.P4555289830206958382

`eq[A065770(A109395(n+1)), A070939(n+1)]+1`
-/

namespace A372436.P4555289830206958382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065770 (A109395 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A372436.P4555289830206958382

namespace A372436

/-- `eq[A065770(A109395(n+1)), A070939(n+1)]+1` -/
def P4555289830206958382.Spec : Prop :=
  ∀ n, (P4555289830206958382.a n : ℤ) = A372436 (n + 1)

end A372436

/-! ## A372436.P11958685775594303459

`eq[A000523(2*n+3), A061395(n+1)]+1`
-/

namespace A372436.P11958685775594303459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A372436.P11958685775594303459

namespace A372436

/-- `eq[A000523(2*n+3), A061395(n+1)]+1` -/
def P11958685775594303459.Spec : Prop :=
  ∀ n, (P11958685775594303459.a n : ℤ) = A372436 (n + 1)

end A372436

/-!
# A372437: (Least binary index of n) minus (least prime index of n).

The programs for A372437, the canonical program `A372437.P319362007131086371` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372437 has offset 2).

The definition of A372437 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372437.P319362007131086371

`A001511(n+2)-A055396(n+2)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A372437

/-- `A001511(n+2)-A055396(n+2)` -/
def P319362007131086371.Spec : Prop :=
  ∀ n, P319362007131086371.a n = A372437 (n + 2)

theorem P319362007131086371.correct : P319362007131086371.Spec := by
  intro n
  simp only [A372437, Nat.add_sub_cancel]

end A372437

/-! ## A372437.P9261793516254579868

`A007814(n+2)-A055396(n+2)+1`
-/

namespace A372437.P9261793516254579868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 2) - A055396 (n + 2) + 1

end

end A372437.P9261793516254579868

namespace A372437

/-- `A007814(n+2)-A055396(n+2)+1` -/
def P9261793516254579868.Spec : Prop :=
  ∀ n, P9261793516254579868.a n = A372437 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P9261793516254579868.correct : P9261793516254579868.Spec := by
  sequence_tactic Tactics.unfold_references [A372437] [A372437.P9261793516254579868.a, A372437.P319362007131086371.a] [A001511, A001511.P17146462531039486101.a, A007814, A007814.P13537437864234730737.a, A055396, A055396.P17826085050628259744.a, A006519, A006519.P10435570611646570274.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a] {features := ["choose"]}

end A372437

/-! ## A372437.P10658345393934983907

`A089309(2*n+3)-A055396(n+2)`
-/

namespace A372437.P10658345393934983907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (2 * n + 3) - A055396 (n + 2)

end

end A372437.P10658345393934983907

namespace A372437

/-- `A089309(2*n+3)-A055396(n+2)` -/
def P10658345393934983907.Spec : Prop :=
  ∀ n, P10658345393934983907.a n = A372437 (n + 2)

end A372437

/-! ## A372437.P15257177375016753279

`A007814(2*(n+2))-A000720(A020639(n+2))`
-/

namespace A372437.P15257177375016753279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (2 * (n + 2)) - A000720 (A020639 (n + 2)).toNat

end

end A372437.P15257177375016753279

namespace A372437

/-- `A007814(2*(n+2))-A000720(A020639(n+2))` -/
def P15257177375016753279.Spec : Prop :=
  ∀ n, P15257177375016753279.a n = A372437 (n + 2)

end A372437

/-! ## A372437.P5668597225103801501

`A007814(2*n+4)-A056239(A020639(n+2))`
-/

namespace A372437.P5668597225103801501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (2 * n + 4) - A056239 (A020639 (n + 2)).toNat

end

end A372437.P5668597225103801501

namespace A372437

/-- `A007814(2*n+4)-A056239(A020639(n+2))` -/
def P5668597225103801501.Spec : Prop :=
  ∀ n, P5668597225103801501.a n = A372437 (n + 2)

end A372437

/-! ## A372437.P13542070886911839128

`A055396(A019565(n+2))-A055396(n+2)`
-/

namespace A372437.P13542070886911839128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A019565 (n + 2)).toNat - A055396 (n + 2)

end

end A372437.P13542070886911839128

namespace A372437

/-- `A055396(A019565(n+2))-A055396(n+2)` -/
def P13542070886911839128.Spec : Prop :=
  ∀ n, P13542070886911839128.a n = A372437 (n + 2)

end A372437

/-!
# A372438: Least binary index equals greatest prime index.

The programs for A372438, there is no canonical definition to state claims against.
-/

/-! ## A372438.P11010401745270687253

`∩[A325763(n+1), A372432(n+1)]`
-/

namespace A372438.P11010401745270687253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372432 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372438.P11010401745270687253

/-! ## A372438.P10494118056594447653

`eq[A001511(n+1), A061395(n+1)]+1`
-/

namespace A372438.P10494118056594447653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A372438.P10494118056594447653

/-! ## A372438.P5871896576342093987

`A020725(eq[A001511(n+1), A061395(n+1)])`
-/

namespace A372438.P5871896576342093987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A372438.P5871896576342093987

/-! ## A372438.P9586583346777058484

`A065475(eq[A001511(n+1), A061395(n+1)])`
-/

namespace A372438.P9586583346777058484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A372438.P9586583346777058484

/-! ## A372438.P1856019009262857191

`eq[A061395(n+1), A067029(2*(n+1))]+1`
-/

namespace A372438.P1856019009262857191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A372438.P1856019009262857191

/-!
# A372439: Numbers k such that the least binary index of k plus the least prime index of k is odd.

The programs for A372439, the canonical program `A372439.P7101526658543252662` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372439 has offset 1).

The definition of A372439 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372439.P7101526658543252662

`comp[A372440(1+n)-2]+2`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A372439

/-- `comp[A372440(1+n)-2]+2` -/
def P7101526658543252662.Spec : Prop :=
  ∀ n, (P7101526658543252662.a n : ℤ) = A372439 (n + 1)

theorem P7101526658543252662.correct : P7101526658543252662.Spec := by
  intro n
  simp only [A372439, Nat.add_sub_cancel]

end A372439

/-! ## A372439.P6373821942889637376

`∪[A036554(n+1), A340933(n+1)]`
-/

namespace A372439.P6373821942889637376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340933 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372439.P6373821942889637376

namespace A372439

/-- `∪[A036554(n+1), A340933(n+1)]` -/
def P6373821942889637376.Spec : Prop :=
  ∀ n, (P6373821942889637376.a n : ℤ) = A372439 (n + 1)

end A372439

/-!
# A372440: Numbers k such that the least binary index of k plus the least prime index of k is even.

The programs for A372440, the canonical program `A372440.P14898849104487217397` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372440 has offset 1).

The definition of A372440 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372440.P14898849104487217397

`filter[A340932(n+1), A035263(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A372440

/-- `filter[A340932(n+1), A035263(#)]` -/
def P14898849104487217397.Spec : Prop :=
  ∀ n, P14898849104487217397.a n = A372440 (n + 1)

theorem P14898849104487217397.correct : P14898849104487217397.Spec := by
  intro n
  simp only [A372440, Nat.add_sub_cancel]

end A372440

/-! ## A372440.P15116945187758925246

`∩[A003159(n+1), A340932(n+1)]`
-/

namespace A372440.P15116945187758925246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340932 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372440.P15116945187758925246

namespace A372440

/-- `∩[A003159(n+1), A340932(n+1)]` -/
def P15116945187758925246.Spec : Prop :=
  ∀ n, (P15116945187758925246.a n : ℤ) = A372440 (n + 1)

end A372440

/-!
# A372441: Number of binary indices (binary weight) of n minus number of prime indices (bigomega) of n.

The programs for A372441, the canonical program `A372441.P9103232244176697069` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372441 has offset 1).

The definition of A372441 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372441.P9103232244176697069

`A000120(n+1)-A001222(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372441

/-- `A000120(n+1)-A001222(n+1)` -/
def P9103232244176697069.Spec : Prop :=
  ∀ n, P9103232244176697069.a n = A372441 (n + 1)

theorem P9103232244176697069.correct : P9103232244176697069.Spec := by
  intro n
  simp only [A372441, Nat.add_sub_cancel]

end A372441

/-! ## A372441.P91118231395889521

`1-∑{e}[n+1, #]+n-∑[val(n+1, 2)]`
-/

namespace A372441.P91118231395889521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A372441.P91118231395889521

namespace A372441

/-- `1-∑{e}[n+1, #]+n-∑[val(n+1, 2)]` -/
def P91118231395889521.Spec : Prop :=
  ∀ n, P91118231395889521.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P10979271700092485845

`Δ[A000788(n)]-∑{e}[n+1, #]`
-/

namespace A372441.P10979271700092485845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000788 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ)

end

end A372441.P10979271700092485845

namespace A372441

/-- `Δ[A000788(n)]-∑{e}[n+1, #]` -/
def P10979271700092485845.Spec : Prop :=
  ∀ n, P10979271700092485845.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P7964205895568893658

`A000120(1+n)-∑{e}[n+1, #]`
-/

namespace A372441.P7964205895568893658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (1 + n) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A372441.P7964205895568893658

namespace A372441

/-- `A000120(1+n)-∑{e}[n+1, #]` -/
def P7964205895568893658.Spec : Prop :=
  ∀ n, P7964205895568893658.a n = A372441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7964205895568893658.correct : P7964205895568893658.Spec := by
  sequence_tactic Tactics.unfold_references [A372441] [A372441.P7964205895568893658.f1, A372441.P7964205895568893658.a, A372441.P9103232244176697069.a] [A000120, A000120.P2816527436160941581.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A005187, A005187.P3874015513960485494.a] {features := []}

end A372441

/-! ## A372441.P14885257348420466968

`A048881(n)+1-∑{e}[n+1, #]`
-/

namespace A372441.P14885257348420466968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 n + 1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A372441.P14885257348420466968

namespace A372441

/-- `A048881(n)+1-∑{e}[n+1, #]` -/
def P14885257348420466968.Spec : Prop :=
  ∀ n, P14885257348420466968.a n = A372441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14885257348420466968.correct : P14885257348420466968.Spec := by
  sequence_tactic Tactics.unfold_references [A372441] [A372441.P14885257348420466968.f1, A372441.P14885257348420466968.a, A372441.P9103232244176697069.a] [A000120, A000120.P2816527436160941581.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A048881, A048881.P16567064232951496228.a, A005187, A005187.P3874015513960485494.a] {features := []}

end A372441

/-! ## A372441.P14286372694548530987

`log2(A001316(n+1))-∑{e}[1+n, #]`
-/

namespace A372441.P14286372694548530987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001316 (n + 1) : ℝ) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℝ)

end

end A372441.P14286372694548530987

namespace A372441

/-- `log2(A001316(n+1))-∑{e}[1+n, #]` -/
def P14286372694548530987.Spec : Prop :=
  ∀ n, P14286372694548530987.a n = (A372441 (n + 1) : ℝ)

end A372441

/-! ## A372441.P9299677437811594410

`∑[A088705(n+1)]-∑{e}[n+1, #]`
-/

namespace A372441.P9299677437811594410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088705 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ)

end

end A372441.P9299677437811594410

namespace A372441

/-- `∑[A088705(n+1)]-∑{e}[n+1, #]` -/
def P9299677437811594410.Spec : Prop :=
  ∀ n, P9299677437811594410.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P10179293415035483545

`1-∑{e}[n+1, #]+n-∑[A007814(n+1)]`
-/

namespace A372441.P10179293415035483545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A372441.P10179293415035483545

namespace A372441

/-- `1-∑{e}[n+1, #]+n-∑[A007814(n+1)]` -/
def P10179293415035483545.Spec : Prop :=
  ∀ n, P10179293415035483545.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P9778883842603939018

`Δ[A000788(n)]-A001222(n+1)`
-/

namespace A372441.P9778883842603939018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000788 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001222 (n + 1)

end

end A372441.P9778883842603939018

namespace A372441

/-- `Δ[A000788(n)]-A001222(n+1)` -/
def P9778883842603939018.Spec : Prop :=
  ∀ n, P9778883842603939018.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P9073721160420460167

`A048881(n)+1-A001222(n+1)`
-/

namespace A372441.P9073721160420460167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 n + 1 - A001222 (n + 1)

end

end A372441.P9073721160420460167

namespace A372441

/-- `A048881(n)+1-A001222(n+1)` -/
def P9073721160420460167.Spec : Prop :=
  ∀ n, P9073721160420460167.a n = A372441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9073721160420460167.correct : P9073721160420460167.Spec := by
  sequence_tactic Tactics.unfold_references [A372441] [A372441.P9073721160420460167.a, A372441.P9103232244176697069.a] [A000120, A000120.P2816527436160941581.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A048881, A048881.P16567064232951496228.a, A005187, A005187.P3874015513960485494.a] {features := []}

end A372441

/-! ## A372441.P962375025650682773

`∑[A088705(n+1)]-A001222(n+1)`
-/

namespace A372441.P962375025650682773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001222 (n + 1)

end

end A372441.P962375025650682773

namespace A372441

/-- `∑[A088705(n+1)]-A001222(n+1)` -/
def P962375025650682773.Spec : Prop :=
  ∀ n, P962375025650682773.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P9488002009689932561

`A070939(A048896(n))-A001222(n+1)`
-/

namespace A372441.P9488002009689932561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A048896 n).toNat - A001222 (n + 1)

end

end A372441.P9488002009689932561

namespace A372441

/-- `A070939(A048896(n))-A001222(n+1)` -/
def P9488002009689932561.Spec : Prop :=
  ∀ n, P9488002009689932561.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P8826956591757385374

`A001222(A001316(n+1))-A001222(n+1)`
-/

namespace A372441.P8826956591757385374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001316 (n + 1)).toNat - A001222 (n + 1)

end

end A372441.P8826956591757385374

namespace A372441

/-- `A001222(A001316(n+1))-A001222(n+1)` -/
def P8826956591757385374.Spec : Prop :=
  ∀ n, P8826956591757385374.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P10318630727078127207

`A317946(n+1)+A000120(n+1)-A046645(n+1)`
-/

namespace A372441.P10318630727078127207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317946 (n + 1) + A000120 (n + 1) - A046645 (n + 1)

end

end A372441.P10318630727078127207

namespace A372441

/-- `A317946(n+1)+A000120(n+1)-A046645(n+1)` -/
def P10318630727078127207.Spec : Prop :=
  ∀ n, P10318630727078127207.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P13129353259668526238

`A000120(n+1)-(A336123(n+1)+A336121(n+1))`
-/

namespace A372441.P13129353259668526238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) - (A336123 (n + 1) + A336121 (n + 1))

end

end A372441.P13129353259668526238

namespace A372441

/-- `A000120(n+1)-(A336123(n+1)+A336121(n+1))` -/
def P13129353259668526238.Spec : Prop :=
  ∀ n, P13129353259668526238.a n = A372441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13129353259668526238.correct : P13129353259668526238.Spec := by
  sequence_tactic Tactics.unfold_references [A372441] [A372441.P13129353259668526238.a, A372441.P9103232244176697069.a] [A000120, A000120.P2816527436160941581.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A336121, A336121.P10210548207679135804.a, A336123, A336123.P8408293980022195735.a, A005187, A005187.P3874015513960485494.a, A122111, A122111.P18124015185857335041.a, A292377, A292377.P15330279681253691914.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A252463, A252463.P9404790189412916411.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A152271, A152271.P6659965972248271911.a, A243502, A243502.P11791647281875328885.a] {features := ["choose"]}

end A372441

/-! ## A372441.P504555958500926320

`A000120(n+1)-(A372503(n+1)+A349258(n+1))`
-/

namespace A372441.P504555958500926320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) - (A372503 (n + 1) + A349258 (n + 1))

end

end A372441.P504555958500926320

namespace A372441

/-- `A000120(n+1)-(A372503(n+1)+A349258(n+1))` -/
def P504555958500926320.Spec : Prop :=
  ∀ n, P504555958500926320.a n = A372441 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P504555958500926320.correct : P504555958500926320.Spec := by
  sequence_tactic Tactics.unfold_references [A372441] [A372441.P504555958500926320.a, A372441.P9103232244176697069.a] [A000120, A000120.P2816527436160941581.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A349258, A349258.P3621422876160068224.f1, A349258.P3621422876160068224.a, A372503, A372503.P833081788414773444.a, A005187, A005187.P3874015513960485494.a, A038573, A038573.P5232786536822274358.a] {features := ["zpow"]}

end A372441

/-! ## A372441.P11205508076751470315

`A063787(n+2)-A001222(2*(n+1))`
-/

namespace A372441.P11205508076751470315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063787 (n + 2) - A001222 (2 * (n + 1))

end

end A372441.P11205508076751470315

namespace A372441

/-- `A063787(n+2)-A001222(2*(n+1))` -/
def P11205508076751470315.Spec : Prop :=
  ∀ n, P11205508076751470315.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P7465419211184494662

`A070939(n+1)-(A080791(n+1)+A001222(n+1))`
-/

namespace A372441.P7465419211184494662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - (A080791 (n + 1) + A001222 (n + 1))

end

end A372441.P7465419211184494662

namespace A372441

/-- `A070939(n+1)-(A080791(n+1)+A001222(n+1))` -/
def P7465419211184494662.Spec : Prop :=
  ∀ n, P7465419211184494662.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P2598310479864906976

`A001222(A278222(n+1))-A001222(n+1)`
-/

namespace A372441.P2598310479864906976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A278222 (n + 1)).toNat - A001222 (n + 1)

end

end A372441.P2598310479864906976

namespace A372441

/-- `A001222(A278222(n+1))-A001222(n+1)` -/
def P2598310479864906976.Spec : Prop :=
  ∀ n, P2598310479864906976.a n = A372441 (n + 1)

end A372441

/-! ## A372441.P10830172550085840580

`A000120(2*(n+1))-val(∏{e}[n+1, 2^#], 2)`
-/

namespace A372441.P10830172550085840580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (2 * (n + 1)) - (SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p) 2 : ℤ)

end

end A372441.P10830172550085840580

namespace A372441

/-- `A000120(2*(n+1))-val(∏{e}[n+1, 2^#], 2)` -/
def P10830172550085840580.Spec : Prop :=
  ∀ n, P10830172550085840580.a n = A372441 (n + 1)

end A372441

/-!
# A372442: (Greatest binary index of n) minus (greatest prime index of n).

The programs for A372442, the canonical program `A372442.P7915193120500991903` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372442 has offset 2).

The definition of A372442 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372442.P7915193120500991903

`A070939(n+2)-A061395(n+2)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A372442

/-- `A070939(n+2)-A061395(n+2)` -/
def P7915193120500991903.Spec : Prop :=
  ∀ n, P7915193120500991903.a n = A372442 (n + 2)

theorem P7915193120500991903.correct : P7915193120500991903.Spec := by
  intro n
  simp only [A372442, Nat.add_sub_cancel]

end A372442

/-! ## A372442.P9540284151788832355

`A000523(n+2)+A001222(n+2)-A252464(n+2)`
-/

namespace A372442.P9540284151788832355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 2) + (A001222 (n + 2) - A252464 (n + 2))

end

end A372442.P9540284151788832355

namespace A372442

/-- `A000523(n+2)+A001222(n+2)-A252464(n+2)` -/
def P9540284151788832355.Spec : Prop :=
  ∀ n, P9540284151788832355.a n = A372442 (n + 2)

end A372442

/-! ## A372442.P12672560285292713817

`A029837(3+n)-A061395(n+2)`
-/

namespace A372442.P12672560285292713817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (3 + n) - A061395 (n + 2)

end

end A372442.P12672560285292713817

namespace A372442

/-- `A029837(3+n)-A061395(n+2)` -/
def P12672560285292713817.Spec : Prop :=
  ∀ n, P12672560285292713817.a n = A372442 (n + 2)

end A372442

/-! ## A372442.P10767091167589658692

`A070939(n+2)-A000720(A006530(2*(n+2)))`
-/

namespace A372442.P10767091167589658692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 2) - A000720 (A006530 (2 * (n + 2))).toNat

end

end A372442.P10767091167589658692

namespace A372442

/-- `A070939(n+2)-A000720(A006530(2*(n+2)))` -/
def P10767091167589658692.Spec : Prop :=
  ∀ n, P10767091167589658692.a n = A372442 (n + 2)

end A372442

/-! ## A372442.P2088215142798983241

`A070939(n+2)-A333352(2*(n+2))`
-/

namespace A372442.P2088215142798983241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 2) - A333352 (2 * (n + 2))

end

end A372442.P2088215142798983241

namespace A372442

/-- `A070939(n+2)-A333352(2*(n+2))` -/
def P2088215142798983241.Spec : Prop :=
  ∀ n, P2088215142798983241.a n = A372442 (n + 2)

end A372442

/-! ## A372442.P7719738641548167723

`A000523(2*(n+2))-A326567(A006530(2*(n+2)))`
-/

namespace A372442.P7719738641548167723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * (n + 2)) - A326567 (A006530 (2 * (n + 2))).toNat

end

end A372442.P7719738641548167723

namespace A372442

/-- `A000523(2*(n+2))-A326567(A006530(2*(n+2)))` -/
def P7719738641548167723.Spec : Prop :=
  ∀ n, P7719738641548167723.a n = A372442 (n + 2)

end A372442

/-! ## A372442.P17975774545736939055

`A000523(2*n+5)-A061395(n+2)`
-/

namespace A372442.P17975774545736939055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * n + 5) - A061395 (n + 2)

end

end A372442.P17975774545736939055

namespace A372442

/-- `A000523(2*n+5)-A061395(n+2)` -/
def P17975774545736939055.Spec : Prop :=
  ∀ n, P17975774545736939055.a n = A372442 (n + 2)

end A372442

/-! ## A372442.P12853192927517398430

`A000523(2*n+5)-(A243055(2*(n+2))+1)`
-/

namespace A372442.P12853192927517398430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * n + 5) - (A243055 (2 * (n + 2)) + 1)

end

end A372442.P12853192927517398430

namespace A372442

/-- `A000523(2*n+5)-(A243055(2*(n+2))+1)` -/
def P12853192927517398430.Spec : Prop :=
  ∀ n, P12853192927517398430.a n = A372442 (n + 2)

end A372442

/-! ## A372442.P7422803206516520724

`A061395(A019565(n+2))-A061395(n+2)`
-/

namespace A372442.P7422803206516520724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A019565 (n + 2)).toNat - A061395 (n + 2)

end

end A372442.P7422803206516520724

namespace A372442

/-- `A061395(A019565(n+2))-A061395(n+2)` -/
def P7422803206516520724.Spec : Prop :=
  ∀ n, P7422803206516520724.a n = A372442 (n + 2)

end A372442

/-!
# A372443: The n-th iterate of 27 with Reduced Collatz-function R, which gives the odd part of 3n+1.

The programs for A372443, the canonical program `A372443.P8305898696088906689` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372443 has offset 0).

The definition of A372443 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372443.P8305898696088906689

`A067745(a(n-1)+1)` with `a(0)=27`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A372443

/-- `A067745(a(n-1)+1)` -/
def P8305898696088906689.Spec : Prop :=
  ∀ n, P8305898696088906689.a n = A372443 n

theorem P8305898696088906689.correct : P8305898696088906689.Spec := by
  intro n
  simp only [A372443]

end A372443

/-!
# A372444: The n-th iterate of 27 with A371094.

The programs for A372444, there is no canonical definition to state claims against.
-/

/-! ## A372444.P5028034848469716260

`A372560(∑[n]+1)`
-/

namespace A372444.P5028034848469716260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372560 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A372444.P5028034848469716260

/-! ## A372444.P5768897070999478306

`record[A372560(n+1)]`
-/

namespace A372444.P5768897070999478306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372560 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372444.P5768897070999478306

/-!
# A372445: a(n) = A371092(A372443(n)).

The programs for A372445, the canonical program `A372445.P5428321018835489791` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372445 has offset 0).

The definition of A372445 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372443, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372445.P5428321018835489791

`A371092(A372443(n))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A372445

/-- `A371092(A372443(n))` -/
def P5428321018835489791.Spec : Prop :=
  ∀ n, P5428321018835489791.a n = A372445 n

theorem P5428321018835489791.correct : P5428321018835489791.Spec := by
  intro n
  simp only [A372445]

end A372445

/-!
# A372446: a(n) = A372358(A372443(n)).

The programs for A372446, the canonical program `A372446.P10658016682151805430` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372446 has offset 0).

The definition of A372446 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372443, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372446.P10658016682151805430

`A372358(A372443(n))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A372446

/-- `A372358(A372443(n))` -/
def P10658016682151805430.Spec : Prop :=
  ∀ n, P10658016682151805430.a n = A372446 n

theorem P10658016682151805430.correct : P10658016682151805430.Spec := by
  intro n
  simp only [A372446]

end A372446

/-!
# A372447: a(n) = A000523(A372443(n)); One less than the binary length of the n-th iterate of 27 with Reduced Collatz-function R.

The programs for A372447, the canonical program `A372447.P2127084944650818303` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372447 has offset 0).

The definition of A372447 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372443, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372447.P2127084944650818303

`A000523(A372443(n))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A372447

/-- `A000523(A372443(n))` -/
def P2127084944650818303.Spec : Prop :=
  ∀ n, P2127084944650818303.a n = A372447 n

theorem P2127084944650818303.correct : P2127084944650818303.Spec := by
  intro n
  simp only [A372447]

end A372447

/-!
# A372448: a(n) is the 2-adic valuation of 1 + 3*{the n-th iterate of 27 with A371094}.

The programs for A372448, the canonical program `A372448.P7817687662679876254` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372448 has offset 0).

The definition of A372448 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372443, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372448.P7817687662679876254

`2*a(n-1)+A371093(A372443(n))` with `a(0)=1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372448

/-- `2*a(n-1)+A371093(A372443(n))` -/
def P7817687662679876254.Spec : Prop :=
  ∀ n, P7817687662679876254.a n = A372448 n

theorem P7817687662679876254.correct : P7817687662679876254.Spec := by
  intro n
  simp only [A372448]

end A372448

/-! ## A372448.P790435196499488455

`A372362(n)+A372449(n)-A372447(n)`
-/

namespace A372448.P790435196499488455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372362 n + (A372449 n - A372447 n)

end

end A372448.P790435196499488455

namespace A372448

/-- `A372362(n)+A372449(n)-A372447(n)` -/
def P790435196499488455.Spec : Prop :=
  ∀ n, P790435196499488455.a n = A372448 n

/-- Found by the tactic `unfold_references`. -/
theorem P790435196499488455.correct : P790435196499488455.Spec := by
  sequence_tactic Tactics.unfold_references [A372448] [A372448.P790435196499488455.a, A372448.P7817687662679876254.a] [A371093, A371093.P8625920196172340784.a, A372362, A372362.P13680712141190482996.a, A372443, A372443.P8305898696088906689.a, A372447, A372447.P2127084944650818303.a, A372449, A372449.P3055596943118114146.a, A000523, A000523.P3314682526375882520.a, A007814, A007814.P13537437864234730737.a, A016777, A016777.P9931792138852554157.a, A067745, A067745.P11467522278281817014.a, A000265, A000265.P16482698636471710744.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a] {features := []}

end A372448

/-! ## A372448.P16844157985494076839

`∑[A008619(A372452(n))-1]`
-/

namespace A372448.P16844157985494076839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A372452 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372448.P16844157985494076839

namespace A372448

/-- `∑[A008619(A372452(n))-1]` -/
def P16844157985494076839.Spec : Prop :=
  ∀ n, P16844157985494076839.a n = A372448 n

end A372448

/-! ## A372448.P17388742310798562390

`A059995(15*A267581(n))`
-/

namespace A372448.P17388742310798562390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (15 * A267581 n).toNat

end

end A372448.P17388742310798562390

namespace A372448

/-- `A059995(15*A267581(n))` -/
def P17388742310798562390.Spec : Prop :=
  ∀ n, P17388742310798562390.a n = A372448 n

end A372448

/-!
# A372449: a(n) = A000523(A372444(n)); One less than the length of binary expansion of the n-th iterate of 27 with A371094.

The programs for A372449, the canonical program `A372449.P3055596943118114146` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372449 has offset 0).

The definition of A372449 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372449.P3055596943118114146

`A372447(n)+A372448(n)-A372362(n)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A372449

/-- `A372447(n)+A372448(n)-A372362(n)` -/
def P3055596943118114146.Spec : Prop :=
  ∀ n, P3055596943118114146.a n = A372449 n

theorem P3055596943118114146.correct : P3055596943118114146.Spec := by
  intro n
  simp only [A372449]

end A372449

/-! ## A372449.P7039743220400011155

`A046693(A198633(n))+∑[A282956(n)]`
-/

namespace A372449.P7039743220400011155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046693 (A198633 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372449.P7039743220400011155

namespace A372449

/-- `A046693(A198633(n))+∑[A282956(n)]` -/
def P7039743220400011155.Spec : Prop :=
  ∀ n, P7039743220400011155.a n = A372449 n

end A372449

/-! ## A372449.P10610662288032885625

`A304867(n)+A172471(A000984(n+2))`
-/

namespace A372449.P10610662288032885625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304867 n + A172471 (A000984 (n + 2)).toNat

end

end A372449.P10610662288032885625

namespace A372449

/-- `A304867(n)+A172471(A000984(n+2))` -/
def P10610662288032885625.Spec : Prop :=
  ∀ n, P10610662288032885625.a n = A372449 n

end A372449

/-!
# A372451: a(n) = A372449(1+n) - A372449(n).

The programs for A372451, the canonical program `A372451.P1461296155390139768` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372451 has offset 0).

The definition of A372451 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372449, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372451.P1461296155390139768

`A372449(1+n)-A372449(n)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A372451

/-- `A372449(1+n)-A372449(n)` -/
def P1461296155390139768.Spec : Prop :=
  ∀ n, P1461296155390139768.a n = A372451 n

theorem P1461296155390139768.correct : P1461296155390139768.Spec := by
  intro n
  simp only [A372451]

end A372451

/-! ## A372451.P8077420742924117069

`Δ[A372449(n)]`
-/

namespace A372451.P8077420742924117069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A372451.P8077420742924117069

namespace A372451

/-- `Δ[A372449(n)]` -/
def P8077420742924117069.Spec : Prop :=
  ∀ n, P8077420742924117069.a n = A372451 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8077420742924117069.correct : P8077420742924117069.Spec := by
  sequence_tactic Tactics.unfold_ring [A372451] [A372451.P8077420742924117069.f1, A372451.P8077420742924117069.a, A372451.P1461296155390139768.a] []

end A372451

/-! ## A372451.P5464204281661379004

`Δ[A372447(n)+A372448(n)-A372362(n)]`
-/

namespace A372451.P5464204281661379004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372447 n + (A372448 n - A372362 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A372451.P5464204281661379004

namespace A372451

/-- `Δ[A372447(n)+A372448(n)-A372362(n)]` -/
def P5464204281661379004.Spec : Prop :=
  ∀ n, P5464204281661379004.a n = A372451 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5464204281661379004.correct : P5464204281661379004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A372451] [A372451.P5464204281661379004.f1, A372451.P5464204281661379004.a, A372451.P1461296155390139768.a] [A372362, A372362.P13680712141190482996.a, A372447, A372447.P2127084944650818303.a, A372448, A372448.P7817687662679876254.a, A372449, A372449.P3055596943118114146.a, A000523, A000523.P3314682526375882520.a, A371093, A371093.P8625920196172340784.a, A372443, A372443.P8305898696088906689.a, A007814, A007814.P13537437864234730737.a, A016777, A016777.P9931792138852554157.a, A067745, A067745.P11467522278281817014.a, A000265, A000265.P16482698636471710744.a, A001511, A001511.P17146462531039486101.a]

end A372451

/-! ## A372451.P7672246420943948768

`A372448(n)+A000002(A001787(n+3))`
-/

namespace A372451.P7672246420943948768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372448 n + A000002 (A001787 (n + 3)).toNat

end

end A372451.P7672246420943948768

namespace A372451

/-- `A372448(n)+A000002(A001787(n+3))` -/
def P7672246420943948768.Spec : Prop :=
  ∀ n, P7672246420943948768.a n = A372451 n

end A372451

/-!
# A372452: Number of terms of A086893 in the interval [A372444(n), A372444(1+n)].

The programs for A372452, there is no canonical definition to state claims against.
-/

/-! ## A372452.P9150208293405741427

`A017981(3*n+4)-A019590(A255860(2*n))`
-/

namespace A372452.P9150208293405741427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017981 (3 * n + 4) - A019590 (A255860 (2 * n)).toNat

end

end A372452.P9150208293405741427

/-!
# A372453: a(n) = A372443(n) - A086893(1+A372447(n)).

The programs for A372453, the canonical program `A372453.P1121584833581095992` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372453 has offset 0).

The definition of A372453 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372443, A372447, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372453.P1121584833581095992

`A372443(n)-A086893(1+A372447(n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A372453

/-- `A372443(n)-A086893(1+A372447(n))` -/
def P1121584833581095992.Spec : Prop :=
  ∀ n, P1121584833581095992.a n = A372453 n

theorem P1121584833581095992.correct : P1121584833581095992.Spec := by
  intro n
  simp only [A372453]

end A372453

/-!
# A372454: a(n) = A372444(n) - A086893(1+A372449(n)).

The programs for A372454, there is no canonical definition to state claims against.
-/

/-! ## A372454.P9482085385995364001

`A372444(n)-A086893(1+A372449(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A372454.P9482085385995364001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372444 n - A086893 (1 + A372449 n).toNat

end

end A372454.P9482085385995364001

/-!
# A372456: a(n) = 1 if abs(tan(n)) > 1, 0 otherwise.

The programs for A372456, the canonical program `A372456.P12260804191006505000` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372456 has offset 1).

The definition of A372456 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A372456.P12260804191006505000

`round(sin(n+1)²)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A372456

/-- `round(sin(n+1)²)` -/
def P12260804191006505000.Spec : Prop :=
  ∀ n, P12260804191006505000.a n = A372456 (n + 1)

theorem P12260804191006505000.correct : P12260804191006505000.Spec := by
  intro n
  simp only [A372456, Nat.add_sub_cancel]

end A372456

/-!
# A372458: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x-x^2)^2 )^n.

The programs for A372458, there is no canonical definition to state claims against.
-/

/-! ## A372458.P6494934456701811751

`A009195(A290853(n))+A002002(n)`
-/

namespace A372458.P6494934456701811751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009195 (A290853 n).toNat + A002002 n

end

end A372458.P6494934456701811751

/-!
# A372459: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x-x^3)^2 )^n.

The programs for A372459, there is no canonical definition to state claims against.
-/

/-! ## A372459.P13043862328562648608

`A065306(A063017(n))-A000332(n)`
-/

namespace A372459.P13043862328562648608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065306 (A063017 n).toNat - A000332 n

end

end A372459.P13043862328562648608

/-!
# A372460: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x-x^2) )^(2*n).

The programs for A372460, there is no canonical definition to state claims against.
-/

/-! ## A372460.P5015150924270711061

`A008330(A325570(n+1)+A005258(n))`
-/

namespace A372460.P5015150924270711061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008330 (A325570 (n + 1) + A005258 n).toNat

end

end A372460.P5015150924270711061

/-!
# A372461: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x-x^3) )^(2*n).

The programs for A372461, there is no canonical definition to state claims against.
-/

/-! ## A372461.P7541486039740523730

`A379022(n)-A185255(A055999(n))`
-/

namespace A372461.P7541486039740523730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379022 n - A185255 (A055999 n).toNat

end

end A372461.P7541486039740523730

/-! ## A372461.P12130138158746301420

`A379022(n)-A157361(A000108(n+4))`
-/

namespace A372461.P12130138158746301420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379022 n - A157361 (A000108 (n + 4)).toNat

end

end A372461.P12130138158746301420

/-!
# A372462: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x+x^2)^2 )^n.

The programs for A372462, there is no canonical definition to state claims against.
-/

/-! ## A372462.P2557281235616337678

`A088462(A079500(3*n+2)-n)`
-/

namespace A372462.P2557281235616337678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088462 (A079500 (3 * n + 2) - (n : ℤ)).toNat

end

end A372462.P2557281235616337678

/-!
# A372463: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x+x^3)^2 )^n.

The programs for A372463, there is no canonical definition to state claims against.
-/

/-! ## A372463.P16262564774332874549

`ceil(A089213(2*n+1)/2)`
-/

namespace A372463.P16262564774332874549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A089213 (2 * n + 1) : ℚ) / 2⌉

end

end A372463.P16262564774332874549

/-!
# A372465: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x+x^3) )^(2*n).

The programs for A372465, there is no canonical definition to state claims against.
-/

/-! ## A372465.P12148423933709834982

`A168595(n)-A120043(A000108(n))`
-/

namespace A372465.P12148423933709834982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168595 n - A120043 (A000108 n).toNat

end

end A372465.P12148423933709834982

/-!
# A372466: The maximum exponent in the prime factorization of the numbers whose number of divisors is a power of 2 (A036537).

The programs for A372466, the canonical program `A372466.P16049166336239421302` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372466 has offset 1).

The definition of A372466 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036537, A051903, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372466.P2858289348081862832

`2^A372467(n+1)-1`
-/

namespace A372466.P2858289348081862832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A372467 (n + 1) : ℤ) - 1

end

end A372466.P2858289348081862832

namespace A372466

/-- `2^A372467(n+1)-1` -/
def P2858289348081862832.Spec : Prop :=
  ∀ n, P2858289348081862832.a n = (A372466 (n + 1) : ℚ)

end A372466

/-! ## A372466.P16049166336239421302

`A051903(A036537(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A372466

/-- `A051903(A036537(n+1))` -/
def P16049166336239421302.Spec : Prop :=
  ∀ n, P16049166336239421302.a n = A372466 (n + 1)

theorem P16049166336239421302.correct : P16049166336239421302.Spec := by
  intro n
  simp only [A372466, Nat.add_sub_cancel]

end A372466

/-! ## A372466.P10749133475837105531

`filter[A368711(n+1), A011750(#)]`
-/

namespace A372466.P10749133475837105531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011750 (f1 j).toNat = 1) n)

end

end A372466.P10749133475837105531

namespace A372466

/-- `filter[A368711(n+1), A011750(#)]` -/
def P10749133475837105531.Spec : Prop :=
  ∀ n, P10749133475837105531.a n = A372466 (n + 1)

end A372466

/-! ## A372466.P18028658063360047674

`filter[A368711(n+1), A036987(#)]`
-/

namespace A372466.P18028658063360047674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A036987 (f1 j).toNat = 1) n)

end

end A372466.P18028658063360047674

namespace A372466

/-- `filter[A368711(n+1), A036987(#)]` -/
def P18028658063360047674.Spec : Prop :=
  ∀ n, P18028658063360047674.a n = A372466 (n + 1)

end A372466

/-! ## A372466.P11898132144053904584

`filter[A368711(n+1), A041004(#)]`
-/

namespace A372466.P11898132144053904584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368711 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A041004 (f1 j).toNat = 1) n)

end

end A372466.P11898132144053904584

namespace A372466

/-- `filter[A368711(n+1), A041004(#)]` -/
def P11898132144053904584.Spec : Prop :=
  ∀ n, P11898132144053904584.a n = A372466 (n + 1)

end A372466

/-! ## A372466.P397728605291551237

`A372604(A036537(n+1)+char[1])`
-/

namespace A372466.P397728605291551237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372604 (A036537 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A372466.P397728605291551237

namespace A372466

/-- `A372604(A036537(n+1)+char[1])` -/
def P397728605291551237.Spec : Prop :=
  ∀ n, P397728605291551237.a n = A372466 (n + 1)

end A372466

/-! ## A372466.P17674492560759348044

`A267116(A036537(2*n+1-n))`
-/

namespace A372466.P17674492560759348044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267116 (A036537 (2 * n + 1 - n)).toNat

end

end A372466.P17674492560759348044

namespace A372466

/-- `A267116(A036537(2*n+1-n))` -/
def P17674492560759348044.Spec : Prop :=
  ∀ n, P17674492560759348044.a n = A372466 (n + 1)

end A372466

/-! ## A372466.P4026036831987980439

`A067132(eq[1, A359473(n+1)]+1)-1`
-/

namespace A372466.P4026036831987980439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) - 1

end

end A372466.P4026036831987980439

namespace A372466

/-- `A067132(eq[1, A359473(n+1)]+1)-1` -/
def P4026036831987980439.Spec : Prop :=
  ∀ n, P4026036831987980439.a n = A372466 (n + 1)

end A372466

/-! ## A372466.P5156249458949895063

`A000688(A036537(n+1))%A333667(n+2)`
-/

namespace A372466.P5156249458949895063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000688 (A036537 (n + 1)).toNat) (A333667 (n + 2))

end

end A372466.P5156249458949895063

namespace A372466

/-- `A000688(A036537(n+1))%A333667(n+2)` -/
def P5156249458949895063.Spec : Prop :=
  ∀ n, P5156249458949895063.a n = A372466 (n + 1)

end A372466

/-!
# A372467: a(n) = log_2(A372466(n) + 1).

The programs for A372467, the canonical program `A372467.P9198545942954414521` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372467 has offset 1).

The definition of A372467 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372466, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372467.P9198545942954414521

`log2(A372466(n+1)+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372467

/-- `log2(A372466(n+1)+1)` -/
def P9198545942954414521.Spec : Prop :=
  ∀ n, P9198545942954414521.a n = (A372467 (n + 1) : ℝ)

end A372467

/-! ## A372467.P12088133085154284704

`log2(A051903(A036537(n+1))+1)`
-/

namespace A372467.P12088133085154284704
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A051903 (A036537 (n + 1)).toNat + 1 : ℝ)

end

end A372467.P12088133085154284704

namespace A372467

/-- `log2(A051903(A036537(n+1))+1)` -/
def P12088133085154284704.Spec : Prop :=
  ∀ n, P12088133085154284704.a n = (A372467 (n + 1) : ℝ)

end A372467

/-! ## A372467.P7602337159631378523

`ceil(sqrt(A372466(1+n)))`
-/

namespace A372467.P7602337159631378523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A372466 (1 + n) : ℝ)⌉

end

end A372467.P7602337159631378523

namespace A372467

/-- `ceil(sqrt(A372466(1+n)))` -/
def P7602337159631378523.Spec : Prop :=
  ∀ n, P7602337159631378523.a n = A372467 (n + 1)

end A372467

/-! ## A372467.P12528383491509174913

`A331591(A036537(n+1))`
-/

namespace A372467.P12528383491509174913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331591 (A036537 (n + 1)).toNat

end

end A372467.P12528383491509174913

namespace A372467

/-- `A331591(A036537(n+1))` -/
def P12528383491509174913.Spec : Prop :=
  ∀ n, P12528383491509174913.a n = A372467 (n + 1)

end A372467

/-! ## A372467.P10892291283750996284

`A046951(A036537(n+1))%A298195(3*n+1)`
-/

namespace A372467.P10892291283750996284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046951 (A036537 (n + 1)).toNat) (A298195 (3 * n + 1))

end

end A372467.P10892291283750996284

namespace A372467

/-- `A046951(A036537(n+1))%A298195(3*n+1)` -/
def P10892291283750996284.Spec : Prop :=
  ∀ n, P10892291283750996284.a n = A372467 (n + 1)

end A372467

/-!
# A372468: The number of divisors of the numbers whose number of divisors is a power of 2 (A036537).

The programs for A372468, the canonical program `A372468.P1330154070991715833` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372468 has offset 1).

The definition of A372468 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036537, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372468.P5920524036280238726

`2^A372469(n+1)`
-/

namespace A372468.P5920524036280238726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A372469 (n + 1) : ℤ)

end

end A372468.P5920524036280238726

namespace A372468

/-- `2^A372469(n+1)` -/
def P5920524036280238726.Spec : Prop :=
  ∀ n, P5920524036280238726.a n = (A372468 (n + 1) : ℚ)

end A372468

/-! ## A372468.P1330154070991715833

`A000005(A036537(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A372468

/-- `A000005(A036537(n+1))` -/
def P1330154070991715833.Spec : Prop :=
  ∀ n, P1330154070991715833.a n = A372468 (n + 1)

theorem P1330154070991715833.correct : P1330154070991715833.Spec := by
  intro n
  simp only [A372468, Nat.add_sub_cancel]

end A372468

/-! ## A372468.P1548722580541606406

`A037445(A036537(n+1))`
-/

namespace A372468.P1548722580541606406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (A036537 (n + 1)).toNat

end

end A372468.P1548722580541606406

namespace A372468

/-- `A037445(A036537(n+1))` -/
def P1548722580541606406.Spec : Prop :=
  ∀ n, P1548722580541606406.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P6443965235800175258

`A372470(A036537(n+1))`
-/

namespace A372468.P6443965235800175258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372470 (A036537 (n + 1)).toNat

end

end A372468.P6443965235800175258

namespace A372468

/-- `A372470(A036537(n+1))` -/
def P6443965235800175258.Spec : Prop :=
  ∀ n, P6443965235800175258.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P15789292230525129788

`∏{e}[A036537(1+n), #+1]`
-/

namespace A372468.P15789292230525129788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036537 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A372468.P15789292230525129788

namespace A372468

/-- `∏{e}[A036537(1+n), #+1]` -/
def P15789292230525129788.Spec : Prop :=
  ∀ n, (P15789292230525129788.a n : ℤ) = A372468 (n + 1)

end A372468

/-! ## A372468.P9808544512662745928

`2^∑{e}[A036537(n+1), row(#)]`
-/

namespace A372468.P9808544512662745928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036537 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f1 n).natAbs, SequenceMachineLib.triRow (Nat.factorization (f1 n).natAbs p))

end

end A372468.P9808544512662745928

namespace A372468

/-- `2^∑{e}[A036537(n+1), row(#)]` -/
def P9808544512662745928.Spec : Prop :=
  ∀ n, (P9808544512662745928.a n : ℤ) = A372468 (n + 1)

end A372468

/-! ## A372468.P8567050966391805957

`filter[A000005(n+1), A000120(#)]`
-/

namespace A372468.P8567050966391805957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000120 (f1 j).toNat = 1) n)

end

end A372468.P8567050966391805957

namespace A372468

/-- `filter[A000005(n+1), A000120(#)]` -/
def P8567050966391805957.Spec : Prop :=
  ∀ n, P8567050966391805957.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P2175440267031078803

`filter[A000005(n+1), A000265(#)]`
-/

namespace A372468.P2175440267031078803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000265 (f1 j).toNat = 1) n)

end

end A372468.P2175440267031078803

namespace A372468

/-- `filter[A000005(n+1), A000265(#)]` -/
def P2175440267031078803.Spec : Prop :=
  ∀ n, P2175440267031078803.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P9224139741318086867

`filter[A000005(n+1), A000593(#)]`
-/

namespace A372468.P9224139741318086867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000593 (f1 j).toNat = 1) n)

end

end A372468.P9224139741318086867

namespace A372468

/-- `filter[A000005(n+1), A000593(#)]` -/
def P9224139741318086867.Spec : Prop :=
  ∀ n, P9224139741318086867.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P17632309201700554307

`filter[A000005(n+1), A001227(#)]`
-/

namespace A372468.P17632309201700554307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001227 (f1 j).toNat = 1) n)

end

end A372468.P17632309201700554307

namespace A372468

/-- `filter[A000005(n+1), A001227(#)]` -/
def P17632309201700554307.Spec : Prop :=
  ∀ n, P17632309201700554307.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P14026049327386121269

`filter[A000005(n+1), A002487(#)]`
-/

namespace A372468.P14026049327386121269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A002487 (f1 j).toNat = 1) n)

end

end A372468.P14026049327386121269

namespace A372468

/-- `filter[A000005(n+1), A002487(#)]` -/
def P14026049327386121269.Spec : Prop :=
  ∀ n, P14026049327386121269.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P311930392328177970

`filter[A000005(n+1), A003963(#)]`
-/

namespace A372468.P311930392328177970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003963 (f1 j).toNat = 1) n)

end

end A372468.P311930392328177970

namespace A372468

/-- `filter[A000005(n+1), A003963(#)]` -/
def P311930392328177970.Spec : Prop :=
  ∀ n, P311930392328177970.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P7938317339552165794

`filter[A000005(n+1), A006257(#)]`
-/

namespace A372468.P7938317339552165794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A006257 (f1 j).toNat = 1) n)

end

end A372468.P7938317339552165794

namespace A372468

/-- `filter[A000005(n+1), A006257(#)]` -/
def P7938317339552165794.Spec : Prop :=
  ∀ n, P7938317339552165794.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P10515668327082106992

`filter[A000005(n+1), A033879(#)]`
-/

namespace A372468.P10515668327082106992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A033879 (f1 j).toNat = 1) n)

end

end A372468.P10515668327082106992

namespace A372468

/-- `filter[A000005(n+1), A033879(#)]` -/
def P10515668327082106992.Spec : Prop :=
  ∀ n, P10515668327082106992.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P6588823995323897939

`filter[A000005(n+1), A064989(#)]`
-/

namespace A372468.P6588823995323897939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064989 (f1 j).toNat = 1) n)

end

end A372468.P6588823995323897939

namespace A372468

/-- `filter[A000005(n+1), A064989(#)]` -/
def P6588823995323897939.Spec : Prop :=
  ∀ n, P6588823995323897939.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P14762185288492601292

`filter[A000005(n+1), A209229(#)]`
-/

namespace A372468.P14762185288492601292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A209229 (f1 j).toNat = 1) n)

end

end A372468.P14762185288492601292

namespace A372468

/-- `filter[A000005(n+1), A209229(#)]` -/
def P14762185288492601292.Spec : Prop :=
  ∀ n, P14762185288492601292.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P6450285876399632341

`filter[A366438(n+1), A010055(#)]`
-/

namespace A372468.P6450285876399632341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A372468.P6450285876399632341

namespace A372468

/-- `filter[A366438(n+1), A010055(#)]` -/
def P6450285876399632341.Spec : Prop :=
  ∀ n, P6450285876399632341.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P7990377871201151191

`filter[A366438(n+1), A011751(#)]`
-/

namespace A372468.P7990377871201151191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011751 (f1 j).toNat = 1) n)

end

end A372468.P7990377871201151191

namespace A372468

/-- `filter[A366438(n+1), A011751(#)]` -/
def P7990377871201151191.Spec : Prop :=
  ∀ n, P7990377871201151191.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P4654882851088447133

`filter[A366438(n+1), A076141(#)]`
-/

namespace A372468.P4654882851088447133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A076141 (f1 j).toNat = 1) n)

end

end A372468.P4654882851088447133

namespace A372468

/-- `filter[A366438(n+1), A076141(#)]` -/
def P4654882851088447133.Spec : Prop :=
  ∀ n, P4654882851088447133.a n = A372468 (n + 1)

end A372468

/-! ## A372468.P10395135519385484402

`A320111(2*A036537(n+1))`
-/

namespace A372468.P10395135519385484402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * A036537 (n + 1)).toNat

end

end A372468.P10395135519385484402

namespace A372468

/-- `A320111(2*A036537(n+1))` -/
def P10395135519385484402.Spec : Prop :=
  ∀ n, P10395135519385484402.a n = A372468 (n + 1)

end A372468

/-!
# A372469: a(n) = log_2(A372468(n)).

The programs for A372469, the canonical program `A372469.P15367913402660155872` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372469 has offset 1).

The definition of A372469 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372468, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A372469.P15367913402660155872

`log2(A372468(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A372469

/-- `log2(A372468(n+1))` -/
def P15367913402660155872.Spec : Prop :=
  ∀ n, P15367913402660155872.a n = (A372469 (n + 1) : ℝ)

end A372469

/-! ## A372469.P16858120813838692791

`∑{e}[A036537(1+n), row(#)]`
-/

namespace A372469.P16858120813838692791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036537 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, SequenceMachineLib.triRow (Nat.factorization (f1 n).natAbs p)

end

end A372469.P16858120813838692791

namespace A372469

/-- `∑{e}[A036537(1+n), row(#)]` -/
def P16858120813838692791.Spec : Prop :=
  ∀ n, (P16858120813838692791.a n : ℤ) = A372469 (n + 1)

end A372469

/-! ## A372469.P6608265870733367322

`A064547(A036537(1+n))`
-/

namespace A372469.P6608265870733367322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (A036537 (1 + n)).toNat

end

end A372469.P6608265870733367322

namespace A372469

/-- `A064547(A036537(1+n))` -/
def P6608265870733367322.Spec : Prop :=
  ∀ n, P6608265870733367322.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P10380899223185619165

`A001222(A372468(1+n))`
-/

namespace A372469.P10380899223185619165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A372468 (1 + n)).toNat

end

end A372469.P10380899223185619165

namespace A372469

/-- `A001222(A372468(1+n))` -/
def P10380899223185619165.Spec : Prop :=
  ∀ n, P10380899223185619165.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P6754756600634199007

`A000120(A372468(n+1)-1)`
-/

namespace A372469.P6754756600634199007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A372468 (n + 1) - 1).toNat

end

end A372469.P6754756600634199007

namespace A372469

/-- `A000120(A372468(n+1)-1)` -/
def P6754756600634199007.Spec : Prop :=
  ∀ n, P6754756600634199007.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P17592760374612002607

`A159780(A372468(n+1)-1)`
-/

namespace A372469.P17592760374612002607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159780 (A372468 (n + 1) - 1).toNat

end

end A372469.P17592760374612002607

namespace A372469

/-- `A159780(A372468(n+1)-1)` -/
def P17592760374612002607.Spec : Prop :=
  ∀ n, P17592760374612002607.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P11357940499441544452

`A324120(2*A372468(n+1))`
-/

namespace A372469.P11357940499441544452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324120 (2 * A372468 (n + 1)).toNat

end

end A372469.P11357940499441544452

namespace A372469

/-- `A324120(2*A372468(n+1))` -/
def P11357940499441544452.Spec : Prop :=
  ∀ n, P11357940499441544452.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P11337054019927367745

`A337345(2*A372468(n+1))`
-/

namespace A372469.P11337054019927367745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337345 (2 * A372468 (n + 1)).toNat

end

end A372469.P11337054019927367745

namespace A372469

/-- `A337345(2*A372468(n+1))` -/
def P11337054019927367745.Spec : Prop :=
  ∀ n, P11337054019927367745.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P17852392571188972473

`A372442(3*A372468(n+1))`
-/

namespace A372469.P17852392571188972473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372442 (3 * A372468 (n + 1)).toNat

end

end A372469.P17852392571188972473

namespace A372469

/-- `A372442(3*A372468(n+1))` -/
def P17852392571188972473.Spec : Prop :=
  ∀ n, P17852392571188972473.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P15819184337457583824

`∑{e}[A036537(n+1), A000120(#)]`
-/

namespace A372469.P15819184337457583824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000120 (Nat.factorization (f1 n).natAbs p)

end

end A372469.P15819184337457583824

namespace A372469

/-- `∑{e}[A036537(n+1), A000120(#)]` -/
def P15819184337457583824.Spec : Prop :=
  ∀ n, P15819184337457583824.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P13490374652792309007

`∑{e}[A036537(n+1), A307300(#)]`
-/

namespace A372469.P13490374652792309007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A307300 (Nat.factorization (f1 n).natAbs p)

end

end A372469.P13490374652792309007

namespace A372469

/-- `∑{e}[A036537(n+1), A307300(#)]` -/
def P13490374652792309007.Spec : Prop :=
  ∀ n, P13490374652792309007.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P1341233277483615187

`∑{e}[A036537(n+1), A368147(#)]`
-/

namespace A372469.P1341233277483615187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A368147 (Nat.factorization (f1 n).natAbs p)

end

end A372469.P1341233277483615187

namespace A372469

/-- `∑{e}[A036537(n+1), A368147(#)]` -/
def P1341233277483615187.Spec : Prop :=
  ∀ n, P1341233277483615187.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P11924515868659738191

`A109129(and(-1, A372468(n+1)))`
-/

namespace A372469.P11924515868659738191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (Int.land (-1) (A372468 (n + 1))).toNat

end

end A372469.P11924515868659738191

namespace A372469

/-- `A109129(and(-1, A372468(n+1)))` -/
def P11924515868659738191.Spec : Prop :=
  ∀ n, P11924515868659738191.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P1850733955138666255

`A109129(A372468(n+1)²)/2`
-/

namespace A372469.P1850733955138666255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109129 (A372468 (n + 1) ^ 2).toNat : ℚ) / 2

end

end A372469.P1850733955138666255

namespace A372469

/-- `A109129(A372468(n+1)²)/2` -/
def P1850733955138666255.Spec : Prop :=
  ∀ n, P1850733955138666255.a n = (A372469 (n + 1) : ℚ)

end A372469

/-! ## A372469.P13681208609635667221

`A295664(A036537(2*n+1-n))`
-/

namespace A372469.P13681208609635667221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295664 (A036537 (2 * n + 1 - n)).toNat

end

end A372469.P13681208609635667221

namespace A372469

/-- `A295664(A036537(2*n+1-n))` -/
def P13681208609635667221.Spec : Prop :=
  ∀ n, P13681208609635667221.a n = A372469 (n + 1)

end A372469

/-! ## A372469.P17750519022716915439

`A058061(A036537(n+1))`
-/

namespace A372469.P17750519022716915439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058061 (A036537 (n + 1)).toNat

end

end A372469.P17750519022716915439

namespace A372469

/-- `A058061(A036537(n+1))` -/
def P17750519022716915439.Spec : Prop :=
  ∀ n, P17750519022716915439.a n = A372469 (n + 1)

end A372469

/-!
# A372470: Multiplicative with a(p^e) = e+1 if e+1 is a power of 2, and 0 otherwise.

The programs for A372470, the canonical program `A372470.P1016400995932517880` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372470 has offset 1).

The definition of A372470 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372470.P1016400995932517880

`A359473(n+1)*A000005(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A372470

/-- `A359473(n+1)*A000005(n+1)` -/
def P1016400995932517880.Spec : Prop :=
  ∀ n, P1016400995932517880.a n = A372470 (n + 1)

theorem P1016400995932517880.correct : P1016400995932517880.Spec := by
  intro n
  simp only [A372470, Nat.add_sub_cancel]

end A372470

/-! ## A372470.P14944067805291790759

`∏{e}[n+1, A099894(#)]`
-/

namespace A372470.P14944067805291790759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A099894 (Nat.factorization (f1 n) p)

end

end A372470.P14944067805291790759

namespace A372470

/-- `∏{e}[n+1, A099894(#)]` -/
def P14944067805291790759.Spec : Prop :=
  ∀ n, P14944067805291790759.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P15383984433934373510

`A048298(∏{e}[n+1, #+1])`
-/

namespace A372470.P15383984433934373510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048298 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A372470.P15383984433934373510

namespace A372470

/-- `A048298(∏{e}[n+1, #+1])` -/
def P15383984433934373510.Spec : Prop :=
  ∀ n, P15383984433934373510.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P11026094446880082410

`A099890(∑{d}[n+1, gcd(n, #)])/2`
-/

namespace A372470.P11026094446880082410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099890 (∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d) : ℚ) / 2

end

end A372470.P11026094446880082410

namespace A372470

/-- `A099890(∑{d}[n+1, gcd(n, #)])/2` -/
def P11026094446880082410.Spec : Prop :=
  ∀ n, P11026094446880082410.a n = (A372470 (n + 1) : ℚ)

end A372470

/-! ## A372470.P11734533361550564825

`A069739(n+1)%2*∏{e}[1+n, #+1]`
-/

namespace A372470.P11734533361550564825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069739 (n + 1)) 2 * ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)

end

end A372470.P11734533361550564825

namespace A372470

/-- `A069739(n+1)%2*∏{e}[1+n, #+1]` -/
def P11734533361550564825.Spec : Prop :=
  ∀ n, P11734533361550564825.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P17725773221792297382

`∏{e}[n+1, #+1]*A209229(∏{e}[n+1, #+1])`
-/

namespace A372470.P17725773221792297382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) * A209229 (∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))

end

end A372470.P17725773221792297382

namespace A372470

/-- `∏{e}[n+1, #+1]*A209229(∏{e}[n+1, #+1])` -/
def P17725773221792297382.Spec : Prop :=
  ∀ n, P17725773221792297382.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P8525750137257729040

`A099894(A032741(n+1))`
-/

namespace A372470.P8525750137257729040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099894 (A032741 (n + 1)).toNat

end

end A372470.P8525750137257729040

namespace A372470

/-- `A099894(A032741(n+1))` -/
def P8525750137257729040.Spec : Prop :=
  ∀ n, P8525750137257729040.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P6766022746026773397

`A349394(A062011(n+1))`
-/

namespace A372470.P6766022746026773397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349394 (A062011 (n + 1)).toNat

end

end A372470.P6766022746026773397

namespace A372470

/-- `A349394(A062011(n+1))` -/
def P6766022746026773397.Spec : Prop :=
  ∀ n, P6766022746026773397.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P4713877886441698752

`A346612(2*A000005(n+1)²)`
-/

namespace A372470.P4713877886441698752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346612 (2 * A000005 (n + 1) ^ 2).toNat

end

end A372470.P4713877886441698752

namespace A372470

/-- `A346612(2*A000005(n+1)²)` -/
def P4713877886441698752.Spec : Prop :=
  ∀ n, P4713877886441698752.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P15719413090332691245

`A037445(n+1)*A359473(n+1)`
-/

namespace A372470.P15719413090332691245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (n + 1) * A359473 (n + 1)

end

end A372470.P15719413090332691245

namespace A372470

/-- `A037445(n+1)*A359473(n+1)` -/
def P15719413090332691245.Spec : Prop :=
  ∀ n, P15719413090332691245.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P4671900043882193335

`A074848(n+1)*A359473(n+1)`
-/

namespace A372470.P4671900043882193335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074848 (n + 1) * A359473 (n + 1)

end

end A372470.P4671900043882193335

namespace A372470

/-- `A074848(n+1)*A359473(n+1)` -/
def P4671900043882193335.Spec : Prop :=
  ∀ n, P4671900043882193335.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P18086573771027449717

`A286324(n+1)*A359473(n+1)`
-/

namespace A372470.P18086573771027449717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286324 (n + 1) * A359473 (n + 1)

end

end A372470.P18086573771027449717

namespace A372470

/-- `A286324(n+1)*A359473(n+1)` -/
def P18086573771027449717.Spec : Prop :=
  ∀ n, P18086573771027449717.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P9238811964550905822

`A318307(n+1)*A359473(n+1)`
-/

namespace A372470.P9238811964550905822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318307 (n + 1) * A359473 (n + 1)

end

end A372470.P9238811964550905822

namespace A372470

/-- `A318307(n+1)*A359473(n+1)` -/
def P9238811964550905822.Spec : Prop :=
  ∀ n, P9238811964550905822.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P7029448179083507970

`A331308(n+1)*A359473(n+1)`
-/

namespace A372470.P7029448179083507970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331308 (n + 1) * A359473 (n + 1)

end

end A372470.P7029448179083507970

namespace A372470

/-- `A331308(n+1)*A359473(n+1)` -/
def P7029448179083507970.Spec : Prop :=
  ∀ n, P7029448179083507970.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P12450419589013452460

`A336856(n+1)*A359473(n+1)`
-/

namespace A372470.P12450419589013452460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336856 (n + 1) * A359473 (n + 1)

end

end A372470.P12450419589013452460

namespace A372470

/-- `A336856(n+1)*A359473(n+1)` -/
def P12450419589013452460.Spec : Prop :=
  ∀ n, P12450419589013452460.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P17480022043066695114

`A359473(n+1)*A372381(n+1)`
-/

namespace A372470.P17480022043066695114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359473 (n + 1) * A372381 (n + 1)

end

end A372470.P17480022043066695114

namespace A372470

/-- `A359473(n+1)*A372381(n+1)` -/
def P17480022043066695114.Spec : Prop :=
  ∀ n, P17480022043066695114.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P8486659585276380151

`A253139(n+1)%A062011(n+1)`
-/

namespace A372470.P8486659585276380151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253139 (n + 1)) (A062011 (n + 1))

end

end A372470.P8486659585276380151

namespace A372470

/-- `A253139(n+1)%A062011(n+1)` -/
def P8486659585276380151.Spec : Prop :=
  ∀ n, P8486659585276380151.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P4949841614142902157

`A317848(n+1)%A062011(n+1)`
-/

namespace A372470.P4949841614142902157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A317848 (n + 1)) (A062011 (n + 1))

end

end A372470.P4949841614142902157

namespace A372470

/-- `A317848(n+1)%A062011(n+1)` -/
def P4949841614142902157.Spec : Prop :=
  ∀ n, P4949841614142902157.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P8834869793400794241

`and(A000005(n+1), A372330(n+1))`
-/

namespace A372470.P8834869793400794241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (n + 1)) (A372330 (n + 1))

end

end A372470.P8834869793400794241

namespace A372470

/-- `and(A000005(n+1), A372330(n+1))` -/
def P8834869793400794241.Spec : Prop :=
  ∀ n, P8834869793400794241.a n = A372470 (n + 1)

end A372470

/-! ## A372470.P15857544064562486646

`and(A037445(n+1), A372330(n+1))`
-/

namespace A372470.P15857544064562486646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A037445 (n + 1)) (A372330 (n + 1))

end

end A372470.P15857544064562486646

namespace A372470

/-- `and(A037445(n+1), A372330(n+1))` -/
def P15857544064562486646.Spec : Prop :=
  ∀ n, P15857544064562486646.a n = A372470 (n + 1)

end A372470

/-!
# A372471: Irregular triangle read by rows where row n lists the binary indices of the n-th prime number.

The programs for A372471, there is no canonical definition to state claims against.
-/

/-! ## A372471.P17554506137982161547

`A255809(n+1)+A113277(A350116(n))`
-/

namespace A372471.P17554506137982161547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255809 (n + 1) + A113277 (A350116 n).toNat

end

end A372471.P17554506137982161547

/-! ## A372471.P17559905822638416810

`A255849(A255834(n))+A255809(n+1)`
-/

namespace A372471.P17559905822638416810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255849 (A255834 n).toNat + A255809 (n + 1)

end

end A372471.P17559905822638416810

/-! ## A372471.P10245682967019645915

`xor(A175070(A094793(n)), A255809(n+1))`
-/

namespace A372471.P10245682967019645915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A175070 (A094793 n).toNat) (A255809 (n + 1))

end

end A372471.P10245682967019645915

/-! ## A372471.P15967953816870161655

`A255809(n+1)+A113277(A115005(n+1))`
-/

namespace A372471.P15967953816870161655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255809 (n + 1) + A113277 (A115005 (n + 1)).toNat

end

end A372471.P15967953816870161655

/-! ## A372471.P15208840393739222620

`A255809(n+1)+A010054(A319422(n+1))`
-/

namespace A372471.P15208840393739222620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255809 (n + 1) + A010054 (A319422 (n + 1)).toNat

end

end A372471.P15208840393739222620

/-!
# A372472: Number of zeros in the binary expansion of the n-th squarefree number.

The programs for A372472, the canonical program `A372472.P1229961914939345524` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372472 has offset 1).

The definition of A372472 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372472.P1229961914939345524

`A023416(A005117(n+1))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A372472

/-- `A023416(A005117(n+1))` -/
def P1229961914939345524.Spec : Prop :=
  ∀ n, P1229961914939345524.a n = A372472 (n + 1)

theorem P1229961914939345524.correct : P1229961914939345524.Spec := by
  intro n
  simp only [A372472, Nat.add_sub_cancel]

end A372472

/-! ## A372472.P1243302419311602942

`A372475(n+1)-A372433(n+1)`
-/

namespace A372472.P1243302419311602942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372475 (n + 1) - A372433 (n + 1)

end

end A372472.P1243302419311602942

namespace A372472

/-- `A372475(n+1)-A372433(n+1)` -/
def P1243302419311602942.Spec : Prop :=
  ∀ n, P1243302419311602942.a n = A372472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1243302419311602942.correct : P1243302419311602942.Spec := by
  sequence_tactic Tactics.unfold_references [A372472] [A372472.P1243302419311602942.a, A372472.P1229961914939345524.a] [A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A023416, A023416.P8124303482289229133.a, A372433, A372433.P16694252056645757235.a, A372475, A372475.P6789191976370700518.a, A000120, A000120.P2816527436160941581.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A070939, A070939.P14677302147902843740.a, A005187, A005187.P3874015513960485494.a] {features := []}

end A372472

/-! ## A372472.P16497696271613399290

`A023416(record[∏{p}[n, #]])`
-/

namespace A372472.P16497696271613399290
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A372472.P16497696271613399290

namespace A372472

/-- `A023416(record[∏{p}[n, #]])` -/
def P16497696271613399290.Spec : Prop :=
  ∀ n, P16497696271613399290.a n = A372472 (n + 1)

end A372472

/-! ## A372472.P7093169968605786691

`A080791(comp[A105570(n)])`
-/

namespace A372472.P7093169968605786691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A372472.P7093169968605786691

namespace A372472

/-- `A080791(comp[A105570(n)])` -/
def P7093169968605786691.Spec : Prop :=
  ∀ n, P7093169968605786691.a n = A372472 (n + 1)

end A372472

/-! ## A372472.P5967816422001023465

`A206479(A301554(n+1))`
-/

namespace A372472.P5967816422001023465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206479 (A301554 (n + 1)).toNat

end

end A372472.P5967816422001023465

namespace A372472

/-- `A206479(A301554(n+1))` -/
def P5967816422001023465.Spec : Prop :=
  ∀ n, P5967816422001023465.a n = A372472 (n + 1)

end A372472

/-!
# A372473: Least k such that the k-th squarefree number has exactly n zeros in its binary expansion.

The programs for A372473, there is no canonical definition to state claims against.
-/

/-! ## A372473.P15637105449416748925

`∪[A372540(n+3), A372540(A055792(n))]`
-/

namespace A372473.P15637105449416748925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 (A055792 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A372473.P15637105449416748925

/-! ## A372473.P15538439377917209935

`A372540(n+1)-A103516(A015530(n))`
-/

namespace A372473.P15538439377917209935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 (n + 1) - A103516 (A015530 n).toNat

end

end A372473.P15538439377917209935

/-! ## A372473.P18287107870262263657

`A298118(n+4)+A015560(A222032(3*n+1))`
-/

namespace A372473.P18287107870262263657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298118 (n + 4) + A015560 (A222032 (3 * n + 1)).toNat

end

end A372473.P18287107870262263657

/-!
# A372474: Least k such that the k-th prime number has exactly n zeros in its binary expansion.

The programs for A372474, there is no canonical definition to state claims against.
-/

/-! ## A372474.P4655515506690142823

`A000720(A066195(n))`
-/

namespace A372474.P4655515506690142823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A066195 n).toNat

end

end A372474.P4655515506690142823

/-! ## A372474.P15009138849577632021

`A061395(lcm((-1)^n, A066195(n)))`
-/

namespace A372474.P15009138849577632021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lcm ((-1) ^ n) (A066195 n))

end

end A372474.P15009138849577632021

/-! ## A372474.P4391830391071357696

`A344616(A358261(n+1)+A066195(n))`
-/

namespace A372474.P4391830391071357696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A358261 (n + 1) + A066195 n).toNat

end

end A372474.P4391830391071357696

/-!
# A372475: Length of binary expansion (or number of bits) of the n-th squarefree number.

The programs for A372475, the canonical program `A372475.P6789191976370700518` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A372475 has offset 1).

The definition of A372475 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A372475.P6789191976370700518

`A372472(n+1)+A372433(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A372475

/-- `A372472(n+1)+A372433(n+1)` -/
def P6789191976370700518.Spec : Prop :=
  ∀ n, P6789191976370700518.a n = A372475 (n + 1)

theorem P6789191976370700518.correct : P6789191976370700518.Spec := by
  intro n
  simp only [A372475, Nat.add_sub_cancel]

end A372475

/-! ## A372475.P16615505684793078542

`A070939(A005117(n+1))`
-/

namespace A372475.P16615505684793078542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A005117 (n + 1)).toNat

end

end A372475.P16615505684793078542

namespace A372475

/-- `A070939(A005117(n+1))` -/
def P16615505684793078542.Spec : Prop :=
  ∀ n, P16615505684793078542.a n = A372475 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16615505684793078542.correct : P16615505684793078542.Spec := by
  sequence_tactic Tactics.unfold_references [A372475] [A372475.P16615505684793078542.a, A372475.P6789191976370700518.a] [A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A070939, A070939.P14677302147902843740.a, A372433, A372433.P16694252056645757235.a, A372472, A372472.P1229961914939345524.a, A000120, A000120.P2816527436160941581.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A023416, A023416.P8124303482289229133.a, A005187, A005187.P3874015513960485494.a] {features := []}

end A372475

/-! ## A372475.P16378561083712271326

`fp[A372540(n)-1]`
-/

namespace A372475.P16378561083712271326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A372475.P16378561083712271326

namespace A372475

/-- `fp[A372540(n)-1]` -/
def P16378561083712271326.Spec : Prop :=
  ∀ n, (P16378561083712271326.a n : ℤ) = A372475 (n + 1)

end A372475

/-! ## A372475.P18073969040128465274

`floor(log2(A005117(n+1)))+1`
-/

namespace A372475.P18073969040128465274
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A005117 (n + 1)).toNat + 1

end

end A372475.P18073969040128465274

namespace A372475

/-- `floor(log2(A005117(n+1)))+1` -/
def P18073969040128465274.Spec : Prop :=
  ∀ n, (P18073969040128465274.a n : ℤ) = A372475 (n + 1)

end A372475

/-! ## A372475.P14746044993684474078

`∑[char[A013928(A001316(n))]]`
-/

namespace A372475.P14746044993684474078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (A001316 n).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372475.P14746044993684474078

namespace A372475

/-- `∑[char[A013928(A001316(n))]]` -/
def P14746044993684474078.Spec : Prop :=
  ∀ n, (P14746044993684474078.a n : ℤ) = A372475 (n + 1)

end A372475

/-! ## A372475.P18433536645991731913

`A113473(A156899(n+1))`
-/

namespace A372475.P18433536645991731913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113473 (A156899 (n + 1)).toNat

end

end A372475.P18433536645991731913

namespace A372475

/-- `A113473(A156899(n+1))` -/
def P18433536645991731913.Spec : Prop :=
  ∀ n, P18433536645991731913.a n = A372475 (n + 1)

end A372475

/-! ## A372475.P17277735414145484226

`floor(log2(record[A073353(n+1)]))`
-/

namespace A372475.P17277735414145484226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073353 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A372475.P17277735414145484226

namespace A372475

/-- `floor(log2(record[A073353(n+1)]))` -/
def P17277735414145484226.Spec : Prop :=
  ∀ n, (P17277735414145484226.a n : ℤ) = A372475 (n + 1)

end A372475

/-! ## A372475.P12532840945731867960

`A029837(A005117(n+1)+1)`
-/

namespace A372475.P12532840945731867960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A005117 (n + 1) + 1).toNat

end

end A372475.P12532840945731867960

namespace A372475

/-- `A029837(A005117(n+1)+1)` -/
def P12532840945731867960.Spec : Prop :=
  ∀ n, P12532840945731867960.a n = A372475 (n + 1)

end A372475

/-! ## A372475.P15669175967131757978

`floor(log2(record[A015049(n+1)]))`
-/

namespace A372475.P15669175967131757978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015049 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A372475.P15669175967131757978

namespace A372475

/-- `floor(log2(record[A015049(n+1)]))` -/
def P15669175967131757978.Spec : Prop :=
  ∀ n, (P15669175967131757978.a n : ℤ) = A372475 (n + 1)

end A372475

/-! ## A372475.P16428673028552081126

`A059939(A133466(n+1))`
-/

namespace A372475.P16428673028552081126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059939 (A133466 (n + 1)).toNat

end

end A372475.P16428673028552081126

namespace A372475

/-- `A059939(A133466(n+1))` -/
def P16428673028552081126.Spec : Prop :=
  ∀ n, P16428673028552081126.a n = A372475 (n + 1)

end A372475

/-!
# A372476: Coefficient of x^n in the expansion of 1 / ( (1-x) * (1-x-x^3) )^n.

The programs for A372476, there is no canonical definition to state claims against.
-/

/-! ## A372476.P11528886294670996263

`or(A127788(A259839(n)), A372415(n))`
-/

namespace A372476.P11528886294670996263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A127788 (A259839 n).toNat) (A372415 n)

end

end A372476.P11528886294670996263

/-!
# A372477: Areas of alternating equilateral and non-equilateral triangles that make up a three-leaf tiling over a regular triangular grid.

The programs for A372477, there is no canonical definition to state claims against.
-/

/-! ## A372477.P12973654031613944880

`eq[char[A372498(n+1)], A000007(n)]`
-/

namespace A372477.P12973654031613944880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372498 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A372477.P12973654031613944880

/-! ## A372477.P923979179269075067

`lt[A199704(A050140(n+1)), A079906(n+1)]`
-/

namespace A372477.P923979179269075067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199704 (A050140 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079906 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372477.P923979179269075067

/-! ## A372477.P11470154948011609052

`lt[A299762(3*(n+1)), A145342(A349787(3*n+2))]`
-/

namespace A372477.P11470154948011609052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299762 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145342 (A349787 (3 * n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372477.P11470154948011609052

/-! ## A372477.P3948726801029931978

`lt[A104149(A171852(n)), A014137(n)]`
-/

namespace A372477.P3948726801029931978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104149 (A171852 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A372477.P3948726801029931978

/-!
# A372480: Positions of local maxima of the probability that there will be a survivor in "group Russian roulette" as a function of initial group size.

The programs for A372480, there is no canonical definition to state claims against.
-/

/-! ## A372480.P5193925837597952300

`∑[∑[A188569(A086331(n))]]`
-/

namespace A372480.P5193925837597952300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188569 (A086331 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372480.P5193925837597952300

/-!
# A372481: Positions of local minima of the probability that there will be a survivor in "group Russian roulette" as a function of initial group size.

The programs for A372481, there is no canonical definition to state claims against.
-/

/-! ## A372481.P4083305158567185671

`A298339(2*n)+A029931(A000079(n)²)`
-/

namespace A372481.P4083305158567185671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298339 (2 * n) + A029931 (A000079 n ^ 2).toNat

end

end A372481.P4083305158567185671

/-! ## A372481.P5932736472680234145

`A298339(2*n)+A029931(A000079(2*n))`
-/

namespace A372481.P5932736472680234145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298339 (2 * n) + A029931 (A000079 (2 * n)).toNat

end

end A372481.P5932736472680234145

/-!
# A372482: a(n) is the numerator of the probability that the procedure described in A372422 successfully ends with the selection of a single person, starting with n persons.

The programs for A372482, there is no canonical definition to state claims against.
-/

/-! ## A372482.P6211643447501424992

`A121274(A041133(n+1))`
-/

namespace A372482.P6211643447501424992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121274 (A041133 (n + 1)).toNat

end

end A372482.P6211643447501424992

/-!
# A372483: a(n) are the denominators corresponding to A372482.

The programs for A372483, there is no canonical definition to state claims against.
-/

/-! ## A372483.P4576099198480908978

`record[A099378(A244324(n+1))]`
-/

namespace A372483.P4576099198480908978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099378 (A244324 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A372483.P4576099198480908978

/-!
# A372484: Positions of local maxima of the probability that the procedure described in A372422 successfully ends with the selection of a single person.

The programs for A372484, there is no canonical definition to state claims against.
-/

/-! ## A372484.P13156858067003925836

`ogf((1+x+3x^2-3x^3-x^4)/(1-3x+2x^2))`
-/

namespace A372484.P13156858067003925836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, -3, -1] [1, -3, 2] n

end

end A372484.P13156858067003925836

/-! ## A372484.P11333561416850373495

`1+2*a(n-1)` with `a(0)=1, a(1)=4, a(2)=13, a(3)=28`
-/

namespace A372484.P11333561416850373495
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 13, 28] fun n a =>
  1 + 2 * a (n - 1)

end

end A372484.P11333561416850373495

/-! ## A372484.P5420583764399717260

`A005843(a(n-1))+1` with `a(0)=1, a(1)=4, a(2)=13, a(3)=28`
-/

namespace A372484.P5420583764399717260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 13, 28] fun n a =>
  A005843 (a (n - 1)).toNat + 1

end

end A372484.P5420583764399717260

/-!
# A372485: Positions of local minima of the probability that the procedure described in A372422 successfully ends with the selection of a single person.

The programs for A372485, there is no canonical definition to state claims against.
-/

/-! ## A372485.P6343509725627188535

`ogf((2+4x+3x^2+2x^3+x^4+x^5+2x^6)/(1-2x))`
-/

namespace A372485.P6343509725627188535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 4, 3, 2, 1, 1, 2] [1, -2] n

end

end A372485.P6343509725627188535

/-! ## A372485.P9081498462585246734

`∑[∑[∑[A000975(n)]+2]]+n`
-/

namespace A372485.P9081498462585246734
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A372485.P9081498462585246734

/-! ## A372485.P2824426052213010178

`∑[1+∑[n+A126764(n)]+n]+n`
-/

namespace A372485.P2824426052213010178
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A126764 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A372485.P2824426052213010178

/-!
# A372489: Number of defective (binary) heaps on 2n elements from the set {0,1} with exactly n defects.

The programs for A372489, there is no canonical definition to state claims against.
-/

/-! ## A372489.P5595832582448637568

`A063725(A098746(n))+A057151(n+1)`
-/

namespace A372489.P5595832582448637568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 (A098746 n).toNat + A057151 (n + 1)

end

end A372489.P5595832582448637568

/-! ## A372489.P5382762237255440431

`A194295(A000142(n))+A194243(n+1)`
-/

namespace A372489.P5382762237255440431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194295 (A000142 n).toNat + A194243 (n + 1)

end

end A372489.P5382762237255440431

/-! ## A372489.P13802782928334259283

`A060953(A162434(n+1))+A057151(n+1)`
-/

namespace A372489.P13802782928334259283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060953 (A162434 (n + 1)).toNat + A057151 (n + 1)

end

end A372489.P13802782928334259283

/-!
# A372491: Indices k such that A002533(k) is prime.

The programs for A372491, there is no canonical definition to state claims against.
-/

/-! ## A372491.P1788482728156111952

`A365541(n+2)+A000196(A079146(n+1))`
-/

namespace A372491.P1788482728156111952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365541 (n + 2) + A000196 (A079146 (n + 1)).toNat

end

end A372491.P1788482728156111952

/-!
# A372495: Number of inequivalent unate functions of n or fewer variables.

The programs for A372495, there is no canonical definition to state claims against.
-/

/-! ## A372495.P11265811279777181365

`∑[A374399(n)]`
-/

namespace A372495.P11265811279777181365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374399 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372495.P11265811279777181365

/-! ## A372495.P10141140777533431705

`∑[A304996(A007662(n))]`
-/

namespace A372495.P10141140777533431705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304996 (A007662 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A372495.P10141140777533431705

/-!
# A372496: Integers of the form k^2 + 1, where k >= 1, that are the product of two other integers of the form k^2 + 1, where k >= 1.

The programs for A372496, there is no canonical definition to state claims against.
-/

/-! ## A372496.P2883618069395854173

`∩[n²+1, A135280(n+1)]`
-/

namespace A372496.P2883618069395854173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372496.P2883618069395854173

/-! ## A372496.P8867919927560701577

`∩[A135280(n+1), A002522(n)]`
-/

namespace A372496.P8867919927560701577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372496.P8867919927560701577

/-!
# A372497: Positive integers of the form k^2 - 1 that are the product of two other distinct positive integers of the form k^2 - 1.

The programs for A372497, there is no canonical definition to state claims against.
-/

/-! ## A372497.P5466325455688122991

`∩[A063066(n+1), A005563(n)]`
-/

namespace A372497.P5466325455688122991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P5466325455688122991

/-! ## A372497.P663867147369048532

`∩[A063066(n+1), A033996(n)]`
-/

namespace A372497.P663867147369048532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033996 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P663867147369048532

/-! ## A372497.P11349478831391271394

`∩[A063066(n+1), A082562(n)]`
-/

namespace A372497.P11349478831391271394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082562 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P11349478831391271394

/-! ## A372497.P16969016525172846162

`∩[A063066(n+1), A132411(n)]`
-/

namespace A372497.P16969016525172846162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132411 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P16969016525172846162

/-! ## A372497.P8988050050119629994

`∩[A024206(n+1), A063066(n+1)]`
-/

namespace A372497.P8988050050119629994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P8988050050119629994

/-! ## A372497.P4711451423807690629

`∩[A045542(n+1), A063066(n+1)]`
-/

namespace A372497.P4711451423807690629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P4711451423807690629

/-! ## A372497.P1701099378133870084

`∩[A057780(n+1), A063066(n+1)]`
-/

namespace A372497.P1701099378133870084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057780 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P1701099378133870084

/-! ## A372497.P10682593052780190861

`∩[A063066(n+1), A087279(n+1)]`
-/

namespace A372497.P10682593052780190861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087279 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P10682593052780190861

/-! ## A372497.P1685220648534723009

`∩[A063066(n+1), A120413(n+1)]`
-/

namespace A372497.P1685220648534723009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120413 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P1685220648534723009

/-! ## A372497.P8675134055098931446

`∩[A063066(n+1), A155946(n+1)]`
-/

namespace A372497.P8675134055098931446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A372497.P8675134055098931446

/-!
# A372498: Complement of A372477.

The programs for A372498, there is no canonical definition to state claims against.
-/

/-! ## A372498.P12969148679700480211

`comp[A372477(n+1)-1]+1`
-/

namespace A372498.P12969148679700480211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372477 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A372498.P12969148679700480211

/-! ## A372498.P8567254956313662669

`eq[char[A372477(n+1)], A000007(n)]`
-/

namespace A372498.P8567254956313662669
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372477 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A372498.P8567254956313662669

