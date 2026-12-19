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
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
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
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A179700: Numbers of the form p^3*q^2*r*s where p, q, r, and s are distinct primes.

The programs for A179700, there is no canonical definition to state claims against.
-/

/-! ## A179700.P10418162424655839125

`∩[A175754(n+1), A375075(n+1)]`
-/

namespace A179700.P10418162424655839125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P10418162424655839125

/-! ## A179700.P4391275754220383375

`∩[A175754(n+1), A350375(n+1)]`
-/

namespace A179700.P4391275754220383375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P4391275754220383375

/-! ## A179700.P3011953524999449476

`∩[A350375(n+1), A375074(n+1)]`
-/

namespace A179700.P3011953524999449476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375074 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P3011953524999449476

/-! ## A179700.P10398500012621530528

`∩[A350375(n+1), A375075(n+1)]`
-/

namespace A179700.P10398500012621530528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P10398500012621530528

/-! ## A179700.P2137379488644046944

`∩[A046308(n+1), A072414(n+1)]`
-/

namespace A179700.P2137379488644046944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072414 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P2137379488644046944

/-! ## A179700.P8555188265197223939

`∩[A046308(n+1), A175754(n+1)]`
-/

namespace A179700.P8555188265197223939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P8555188265197223939

/-! ## A179700.P14143021248754702995

`∩[A046308(n+1), A350375(n+1)]`
-/

namespace A179700.P14143021248754702995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P14143021248754702995

/-! ## A179700.P2645419506552251220

`∩[A046308(n+1), A375075(n+1)]`
-/

namespace A179700.P2645419506552251220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P2645419506552251220

/-! ## A179700.P4569625146708308107

`∩[A175754(n+1), A195087(n+1)]`
-/

namespace A179700.P4569625146708308107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179700.P4569625146708308107

/-! ## A179700.P12041393552330507930

`filter[A175754(n+1), A358753(#)]`
-/

namespace A179700.P12041393552330507930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A179700.P12041393552330507930

/-! ## A179700.P9938809606110364611

`filter[A175754(n+1), A374130(#)]`
-/

namespace A179700.P9938809606110364611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374130 (f1 j).toNat = 1) n)

end

end A179700.P9938809606110364611

/-! ## A179700.P12800373517829819842

`filter[A375075(n+1), A358753(#)]`
-/

namespace A179700.P12800373517829819842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375075 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358753 (f1 j).toNat = 1) n)

end

end A179700.P12800373517829819842

/-! ## A179700.P17983385715886693130

`filter[A375075(n+1), A374130(#)]`
-/

namespace A179700.P17983385715886693130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375075 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374130 (f1 j).toNat = 1) n)

end

end A179700.P17983385715886693130

/-! ## A179700.P9512183621533067279

`filter[A375075(n+1), A374466(#)]`
-/

namespace A179700.P9512183621533067279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375075 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374466 (f1 j).toNat = 1) n)

end

end A179700.P9512183621533067279

/-! ## A179700.P847556829656281968

`filter[A033993(n+1), A374130(#)]`
-/

namespace A179700.P847556829656281968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033993 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374130 (f1 j).toNat = 1) n)

end

end A179700.P847556829656281968

/-!
# A179702: Numbers of the form p^4*q^5 where p and q are two distinct primes.

The programs for A179702, there is no canonical definition to state claims against.
-/

/-! ## A179702.P9635706098429638961

`∩[A195091(n+1), A372841(n+1)]`
-/

namespace A179702.P9635706098429638961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179702.P9635706098429638961

/-! ## A179702.P10751384273736959328

`A179666(n+1)*A295657(A179666(n+1))`
-/

namespace A179702.P10751384273736959328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179666 (n + 1) * A295657 (A179666 (n + 1)).toNat

end

end A179702.P10751384273736959328

/-!
# A179703: Numbers of the form p^6*q^2*r where p, q, and r are distinct primes.

The programs for A179703, there is no canonical definition to state claims against.
-/

/-! ## A179703.P18187169970607006754

`∩[A175750(n+1), A195090(n+1)]`
-/

namespace A179703.P18187169970607006754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175750 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179703.P18187169970607006754

/-! ## A179703.P7801061087824616509

`∩[A079712(n+1), A175750(n+1)]`
-/

namespace A179703.P7801061087824616509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079712 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179703.P7801061087824616509

/-! ## A179703.P12681033018305934457

`∩[A046312(n+1), A175750(n+1)]`
-/

namespace A179703.P12681033018305934457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179703.P12681033018305934457

/-! ## A179703.P18272165408879024603

`filter[A175750(n+1), A358751(#)]`
-/

namespace A179703.P18272165408879024603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A179703.P18272165408879024603

/-! ## A179703.P905982780768462803

`filter[A175750(n+1), A353674(#)]`
-/

namespace A179703.P905982780768462803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353674 (f1 j).toNat = 1) n)

end

end A179703.P905982780768462803

/-! ## A179703.P7315570449336397392

`filter[A175750(n+1), A354807(#)]`
-/

namespace A179703.P7315570449336397392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354807 (f1 j).toNat = 1) n)

end

end A179703.P7315570449336397392

/-! ## A179703.P17241475086291444884

`filter[A175750(n+1), A389905(#)]`
-/

namespace A179703.P17241475086291444884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A179703.P17241475086291444884

/-!
# A179704: Numbers of the form p^5*q*r*s where p, q, r, and s are distinct primes.

The programs for A179704, there is no canonical definition to state claims against.
-/

/-! ## A179704.P8320869825360586929

`∩[A175754(n+1), A195088(n+1)]`
-/

namespace A179704.P8320869825360586929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179704.P8320869825360586929

/-! ## A179704.P13159309593816356522

`filter[A175754(1+n), A353519(#)]`
-/

namespace A179704.P13159309593816356522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353519 (f1 j).toNat = 1) n)

end

end A179704.P13159309593816356522

/-! ## A179704.P14827977462705517874

`filter[A175754(n+1), A369255(#)]`
-/

namespace A179704.P14827977462705517874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369255 (f1 j).toNat = 1) n)

end

end A179704.P14827977462705517874

/-! ## A179704.P14969005836450545937

`filter[A350374(n+1), A378215(#)]`
-/

namespace A179704.P14969005836450545937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350374 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378215 (f1 j).toNat = 1) n)

end

end A179704.P14969005836450545937

/-! ## A179704.P14235770292017503628

`∏{p}[A190377(n+1), 2*#]`
-/

namespace A179704.P14235770292017503628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190377 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, 2 * p

end

end A179704.P14235770292017503628

/-!
# A179705: Numbers of the form p^7*q^3 where p and q are distinct primes.

The programs for A179705, there is no canonical definition to state claims against.
-/

/-! ## A179705.P14653865888758843396

`∩[A114128(n+1), A401482(n+1)]`
-/

namespace A179705.P14653865888758843396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179705.P14653865888758843396

/-!
# A179707: Semiprimes p*q such that 2^p mod q == 2^q mod p.

The programs for A179707, there is no canonical definition to state claims against.
-/

/-! ## A179707.P909953593727713978

`∪[A001248(n+1), A179839(n+1)]`
-/

namespace A179707.P909953593727713978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179839 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A179707.P909953593727713978

/-! ## A179707.P14211554352115637006

`∪[A000040(n+1)², A179839(n+1)]`
-/

namespace A179707.P14211554352115637006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179839 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A179707.P14211554352115637006

/-! ## A179707.P2701839954792667196

`∪[(comp[n-A061397(n+1)]+1)², A179839(n+1)]`
-/

namespace A179707.P2701839954792667196
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A061397 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179839 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A179707.P2701839954792667196

/-! ## A179707.P3252943356155349846

`A247078(n+1)-A279415(A192464(n+1))`
-/

namespace A179707.P3252943356155349846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247078 (n + 1) - A279415 (A192464 (n + 1)).toNat

end

end A179707.P3252943356155349846

/-! ## A179707.P1775929231791253676

`filter[A368812(n+1), A064911(#)]`
-/

namespace A179707.P1775929231791253676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368812 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A179707.P1775929231791253676

/-!
# A179711: Number of permutations of 1..n with the sequence of sums of 2 adjacent elements having exactly 2 maxima.

The programs for A179711, there is no canonical definition to state claims against.
-/

/-! ## A179711.P17273973476647899571

`A003415(record[A350752(n)²])`
-/

namespace A179711.P17273973476647899571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350752 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A179711.P17273973476647899571

/-!
# A179716: Number of permutations of 1..n with the sequence of sums of 3 adjacent elements having exactly 1 maximum.

The programs for A179716, there is no canonical definition to state claims against.
-/

/-! ## A179716.P8338559952529907743

`2*n*A058151(∑[n+2])`
-/

namespace A179716.P8338559952529907743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A058151 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A179716.P8338559952529907743

/-! ## A179716.P7486908668332725996

`∑{p}[n+1, gcd(n, #)]*A246277(A004394(3*n+2))`
-/

namespace A179716.P7486908668332725996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p : ℕ) : ℤ) * A246277 (A004394 (3 * n + 2)).toNat

end

end A179716.P7486908668332725996

/-!
# A179717: Number of permutations of 1..n with the sequence of sums of 3 adjacent elements having exactly 2 maxima.

The programs for A179717, there is no canonical definition to state claims against.
-/

/-! ## A179717.P4883583654661656243

`comp[2*(n+1)]*A315969(A000142(n+2))`
-/

namespace A179717.P4883583654661656243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) * A315969 (A000142 (n + 2)).toNat

end

end A179717.P4883583654661656243

/-!
# A179720: Number of permutations of 1..n with the sequence of sums of 4 adjacent elements having exactly 1 maximum.

The programs for A179720, there is no canonical definition to state claims against.
-/

/-! ## A179720.P4655108314858770837

`A005843(n/2^n*(n+3)!)`
-/

namespace A179720.P4655108314858770837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (SequenceMachineLib.roundAway ((n : ℚ) / (2 ^ n : ℚ) * (Nat.factorial (n + 3) : ℚ))).toNat

end

end A179720.P4655108314858770837

/-! ## A179720.P2760763508977307028

`n*A004526(A019505(2*n+5))`
-/

namespace A179720.P2760763508977307028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A004526 (A019505 (2 * n + 5)).toNat

end

end A179720.P2760763508977307028

/-!
# A179724: Number of permutations of 1..n with the sequence of sums of 5 adjacent elements having exactly 1 maximum.

The programs for A179724, there is no canonical definition to state claims against.
-/

/-! ## A179724.P1370691303032397954

`A005496(A120588(n))*A293615(n)`
-/

namespace A179724.P1370691303032397954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (A120588 n).toNat * A293615 n

end

end A179724.P1370691303032397954

/-! ## A179724.P8011412993436744901

`A293615(n)*A327938(A000165(n))`
-/

namespace A179724.P8011412993436744901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293615 n * A327938 (A000165 n).toNat

end

end A179724.P8011412993436744901

/-!
# A179728: Number of permutations of 1..n with the sequence of sums of 6 adjacent elements having exactly 1 maximum.

The programs for A179728, there is no canonical definition to state claims against.
-/

/-! ## A179728.P2848243560705963492

`A293615(n)*A327938(A000165(n))*A255938(n+9)`
-/

namespace A179728.P2848243560705963492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293615 n * A327938 (A000165 n).toNat * A255938 (n + 9)

end

end A179728.P2848243560705963492

/-!
# A179731: Number of permutations of 1..n with the sequence of sums of 7 adjacent elements having exactly 1 maximum.

The programs for A179731, there is no canonical definition to state claims against.
-/

/-! ## A179731.P3965160895171095892

`A179734(n+7)/(n+7)`
-/

namespace A179731.P3965160895171095892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179734 (n + 7) : ℚ) / (n + 7 : ℚ)

end

end A179731.P3965160895171095892

/-!
# A179732: Number of permutations of 1..n with the sequence of sums of 7 adjacent elements having exactly 2 maxima.

The programs for A179732, there is no canonical definition to state claims against.
-/

/-! ## A179732.P9300988117241695480

`A179735(n+9)/(n+9)`
-/

namespace A179732.P9300988117241695480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179735 (n + 9) : ℚ) / (n + 9 : ℚ)

end

end A179732.P9300988117241695480

/-!
# A179734: Number of permutations of 1..n with the sequence of sums of 8 adjacent elements having exactly 1 maximum.

The programs for A179734, there is no canonical definition to state claims against.
-/

/-! ## A179734.P656546392753085748

`(n+7)*A179731(n+6)`
-/

namespace A179734.P656546392753085748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 7 : ℤ) * A179731 (n + 6)

end

end A179734.P656546392753085748

/-! ## A179734.P7068939624722638522

`n*A248686(A167487(n+5)+1)`
-/

namespace A179734.P7068939624722638522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A248686 (A167487 (n + 5) + 1).toNat

end

end A179734.P7068939624722638522

/-! ## A179734.P2071859149567808462

`2*n*A000142(n+7)/A000079(n)`
-/

namespace A179734.P2071859149567808462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) * ((A000142 (n + 7) : ℚ) / (A000079 n : ℚ))

end

end A179734.P2071859149567808462

/-! ## A179734.P6965221861172527196

`A179736(n+8)/(n+8)`
-/

namespace A179734.P6965221861172527196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179736 (n + 8) : ℚ) / (n + 8 : ℚ)

end

end A179734.P6965221861172527196

/-!
# A179735: Number of permutations of 1..n with the sequence of sums of 8 adjacent elements having exactly 2 maxima.

The programs for A179735, there is no canonical definition to state claims against.
-/

/-! ## A179735.P12703095642457220873

`(n+9)*A179732(n+8)`
-/

namespace A179735.P12703095642457220873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 9 : ℤ) * A179732 (n + 8)

end

end A179735.P12703095642457220873

/-! ## A179735.P9452828639029397562

`A179737(n)/(n+10)`
-/

namespace A179735.P9452828639029397562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179737 (n + 10) : ℚ) / (n + 10 : ℚ)

end

end A179735.P9452828639029397562

/-!
# A179736: Number of permutations of 1..n with the sequence of sums of 9 adjacent elements having exactly 1 maximum.

The programs for A179736, there is no canonical definition to state claims against.
-/

/-! ## A179736.P13727912165786085492

`(n+8)*A179734(n+7)`
-/

namespace A179736.P13727912165786085492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 8 : ℤ) * A179734 (n + 7)

end

end A179736.P13727912165786085492

/-! ## A179736.P9748146935007339510

`(n+7)*(n+8)*A179731(n+6)`
-/

namespace A179736.P9748146935007339510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 7 : ℤ) * ((n + 8 : ℤ) * A179731 (n + 6))

end

end A179736.P9748146935007339510

/-! ## A179736.P3190674588366637020

`(n+8)*n*A248686(A167487(n+5)+1)`
-/

namespace A179736.P3190674588366637020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 8 : ℤ) * ((n : ℤ) * A248686 (A167487 (n + 5) + 1).toNat)

end

end A179736.P3190674588366637020

/-! ## A179736.P12986730522694871289

`(n+8)*2*n*A000142(n+7)/A000079(n)`
-/

namespace A179736.P12986730522694871289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 8 : ℚ) * ((2 * n : ℚ) * ((A000142 (n + 7) : ℚ) / (A000079 n : ℚ)))

end

end A179736.P12986730522694871289

/-!
# A179737: Number of permutations of 1..n with the sequence of sums of 9 adjacent elements having exactly 2 maxima.

The programs for A179737, there is no canonical definition to state claims against.
-/

/-! ## A179737.P7898740839998054190

`(n+10)*A179735(n+9)`
-/

namespace A179737.P7898740839998054190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 10 : ℤ) * A179735 (n + 9)

end

end A179737.P7898740839998054190

/-!
# A179740: Primes of the form prime(2*k) - 2*prime(k).

The programs for A179740, there is no canonical definition to state claims against.
-/

/-! ## A179740.P232688151046254524

`p?[lcm(A080741(n), A110234(n+1))]`
-/

namespace A179740.P232688151046254524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A080741 n) (A110234 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A179740.P232688151046254524

/-! ## A179740.P5213966405027852761

`p?[lt[3, A302972(n+5)]]`
-/

namespace A179740.P5213966405027852761
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302972 (n + 5)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A179740.P5213966405027852761

/-! ## A179740.P17452567732595892729

`A101174(A245063(n+1))`
-/

namespace A179740.P17452567732595892729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101174 (A245063 (n + 1)).toNat

end

end A179740.P17452567732595892729

/-! ## A179740.P4411727473153615733

`A158611(lt[6, A346063(3*n+4)])`
-/

namespace A179740.P4411727473153615733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346063 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A179740.P4411727473153615733

/-! ## A179740.P802937277826234346

`∩[A059645(n+1), A114886(n+1)]`
-/

namespace A179740.P802937277826234346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114886 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179740.P802937277826234346

/-!
# A179741: a(n) = (2*n+1)*(6*n-1).

The programs for A179741, the canonical program `A179741.P3894650603299352832` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179741 has offset 0).

The definition of A179741 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*(6*n-1)` (program `A179741.P3894650603299352832`, by `A179741.P3894650603299352832.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179741.P4283893142891988915

`ogf((-1+18x+7x^2)/(1-3x+3x^2-x^3))`
-/

namespace A179741.P4283893142891988915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 18, 7] [1, -3, 3, -1] n

end

end A179741.P4283893142891988915

namespace A179741

/-- `ogf((-1+18x+7x^2)/(1-3x+3x^2-x^3))` -/
def P4283893142891988915.Spec : Prop :=
  ∀ n, P4283893142891988915.a n = A179741 n

/-- Found by the tactic `generating_function`. -/
theorem P4283893142891988915.correct : P4283893142891988915.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179741, Nat.add_sub_cancel, A179741.P4283893142891988915.a, A179741.P3894650603299352832.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A179741

/-! ## A179741.P3606808599561386577

`12*n²+4*n-1`
-/

namespace A179741.P3606808599561386577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n ^ 2 + 4 * n : ℤ) - 1

end

end A179741.P3606808599561386577

namespace A179741

/-- `12*n²+4*n-1` -/
def P3606808599561386577.Spec : Prop :=
  ∀ n, P3606808599561386577.a n = A179741 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3606808599561386577.correct : P3606808599561386577.Spec := by
  intro n
  simp only [A179741, Nat.add_sub_cancel, A179741.P3606808599561386577.a, A179741.P3894650603299352832.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A179741

/-! ## A179741.P3894650603299352832

`(2*n+1)*(6*n-1)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179741

/-- `(2*n+1)*(6*n-1)` -/
def P3894650603299352832.Spec : Prop :=
  ∀ n, P3894650603299352832.a n = A179741 n

theorem P3894650603299352832.correct : P3894650603299352832.Spec := by
  intro n
  simp only [A179741]

end A179741

/-! ## A179741.P997240330109382338

`∑[a(n-1)+24]` with `a(0)=-1, a(1)=16`
-/

namespace A179741.P997240330109382338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 16] fun n f1 =>
  f1 (n - 1) + 24

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179741.P997240330109382338

namespace A179741

/-- `∑[a(n-1)+24]` -/
def P997240330109382338.Spec : Prop :=
  ∀ n, P997240330109382338.a n = A179741 n

/-- Found by the tactic `keepers_merged`. -/
theorem P997240330109382338.correct : P997240330109382338.Spec := by
  sequence_tactic Tactics.keepers_merged [A179741] [A179741.P997240330109382338.f1, A179741.P997240330109382338.a, A179741.P3894650603299352832.a] []

end A179741

/-! ## A179741.P5438371731859818143

`record[xor(1, n)]*(6*n-1)`
-/

namespace A179741.P5438371731859818143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) * ((6 * n : ℤ) - 1)

end

end A179741.P5438371731859818143

namespace A179741

/-- `record[xor(1, n)]*(6*n-1)` -/
def P5438371731859818143.Spec : Prop :=
  ∀ n, P5438371731859818143.a n = A179741 n

end A179741

/-! ## A179741.P17120112414472251632

`floor((or(1, 6*n)²-3)/3)`
-/

namespace A179741.P17120112414472251632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.lor 1 (6 * n) ^ 2 : ℤ) - 3 : ℚ) / 3⌋

end

end A179741.P17120112414472251632

namespace A179741

/-- `floor((or(1, 6*n)²-3)/3)` -/
def P17120112414472251632.Spec : Prop :=
  ∀ n, P17120112414472251632.a n = A179741 n

end A179741

/-! ## A179741.P14717127947777400067

`7-8*∑[a(n-1)-3]` with `a(0)=1`
-/

namespace A179741.P14717127947777400067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - 8 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A179741.P14717127947777400067

namespace A179741

/-- `7-8*∑[a(n-1)-3]` -/
def P14717127947777400067.Spec : Prop :=
  ∀ n, P14717127947777400067.a n = A179741 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14717127947777400067.correct : P14717127947777400067.Spec := by
  sequence_tactic Tactics.keepers_merged [A179741] [A179741.P14717127947777400067.f1, A179741.P14717127947777400067.a, A179741.P3894650603299352832.a] []

end A179741

/-! ## A179741.P10211781775455824379

`Δ[((2*n)²-gcd(n, n-1))*(n-1)]`
-/

namespace A179741.P10211781775455824379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 * n) ^ 2 : ℤ) - (Int.gcd (n : ℤ) ((n : ℤ) - 1) : ℤ)) * ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179741.P10211781775455824379

namespace A179741

/-- `Δ[((2*n)²-gcd(n, n-1))*(n-1)]` -/
def P10211781775455824379.Spec : Prop :=
  ∀ n, P10211781775455824379.a n = A179741 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P10211781775455824379.correct : P10211781775455824379.Spec := by
  intro n
  simp only [A179741, Nat.add_sub_cancel, A179741.P10211781775455824379.f1, A179741.P10211781775455824379.a, A179741.P3894650603299352832.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A179741

/-! ## A179741.P6776605785302122988

`(A016922(n)-4)/3`
-/

namespace A179741.P6776605785302122988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016922 n - 4 : ℚ) / 3

end

end A179741.P6776605785302122988

namespace A179741

/-- `(A016922(n)-4)/3` -/
def P6776605785302122988.Spec : Prop :=
  ∀ n, P6776605785302122988.a n = (A179741 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6776605785302122988.correct : P6776605785302122988.Spec := by
  intro n
  simp only [A179741, Nat.add_sub_cancel, A179741.P6776605785302122988.a, A179741.P3894650603299352832.a, A016922, A016922.P12735287873668454303.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A179741

/-! ## A179741.P5029144936257801388

`A270710(2*n)`
-/

namespace A179741.P5029144936257801388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270710 (2 * n)

end

end A179741.P5029144936257801388

namespace A179741

/-- `A270710(2*n)` -/
def P5029144936257801388.Spec : Prop :=
  ∀ n, P5029144936257801388.a n = A179741 n

/-- Found by the tactic `unfold_references`. -/
theorem P5029144936257801388.correct : P5029144936257801388.Spec := by
  intro n
  simp only [A179741, Nat.add_sub_cancel, A179741.P5029144936257801388.a, A179741.P3894650603299352832.a, A270710, A270710.P7193795266762276404.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A179741

/-! ## A179741.P14579830141125737481

`A174325(Δ[n²])/3`
-/

namespace A179741.P14579830141125737481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174325 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 3

end

end A179741.P14579830141125737481

namespace A179741

/-- `A174325(Δ[n²])/3` -/
def P14579830141125737481.Spec : Prop :=
  ∀ n, P14579830141125737481.a n = (A179741 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14579830141125737481.correct : P14579830141125737481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179741] [A179741.P14579830141125737481.f1, A179741.P14579830141125737481.a, A179741.P3894650603299352832.a] [A174325, A174325.P13294489136803051695.a]

end A179741

/-! ## A179741.P1726486604628279609

`∑[A063290(2*(n+1))]`
-/

namespace A179741.P1726486604628279609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063290 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179741.P1726486604628279609

namespace A179741

/-- `∑[A063290(2*(n+1))]` -/
def P1726486604628279609.Spec : Prop :=
  ∀ n, P1726486604628279609.a n = A179741 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1726486604628279609.correct : P1726486604628279609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179741] [A179741.P1726486604628279609.f1, A179741.P1726486604628279609.a, A179741.P3894650603299352832.a] [A063290, A063290.P14374076764548880513.a]

end A179741

/-!
# A179743: Triangle read by rows: antidiagonals of an array formed by sequences of the form a(0)=1, a(1) = (n+1); a(n+1), n>1 = 2*a(n).

The programs for A179743, there is no canonical definition to state claims against.
-/

/-! ## A179743.P7403837000736242331

`gcd(A103452(n), A357213(n+1))`
-/

namespace A179743.P7403837000736242331
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A103452 n) (A357213 (n + 1))

end

end A179743.P7403837000736242331

/-! ## A179743.P1287273584299161976

`A166444(A128227(n))*A193592(n)`
-/

namespace A179743.P1287273584299161976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 (A128227 n).toNat * A193592 n

end

end A179743.P1287273584299161976

/-! ## A179743.P1448509065007292843

`A193592(n)*A232089(A083920(n))`
-/

namespace A179743.P1448509065007292843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n * A232089 (A083920 n).toNat

end

end A179743.P1448509065007292843

/-! ## A179743.P16784299087862276084

`A062760(A276618(n))*A193592(n)`
-/

namespace A179743.P16784299087862276084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062760 (A276618 n).toNat * A193592 n

end

end A179743.P16784299087862276084

/-! ## A179743.P4075101056793473274

`A193592(n)*A232089(A271439(n))`
-/

namespace A179743.P4075101056793473274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n * A232089 (A271439 n).toNat

end

end A179743.P4075101056793473274

/-! ## A179743.P3127258746198081754

`A296612(A061579(n%A109001(n)))`
-/

namespace A179743.P3127258746198081754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296612 (A061579 (Int.tmod (n : ℤ) (A109001 n)).toNat).toNat

end

end A179743.P3127258746198081754

/-! ## A179743.P14807597903963292787

`gcd(A103452(n), A296612(A061579(n)))`
-/

namespace A179743.P14807597903963292787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A103452 n) (A296612 (A061579 n).toNat)

end

end A179743.P14807597903963292787

/-! ## A179743.P2763963509857425904

`A000010(Δ[A099627(n)])*A193592(n)`
-/

namespace A179743.P2763963509857425904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099627 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (f1 (n + 1) - f1 n).toNat * A193592 n

end

end A179743.P2763963509857425904

/-! ## A179743.P15968717821108375612

`A065033(A130128(n+1)%A109001(n))`
-/

namespace A179743.P15968717821108375612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (Int.tmod (A130128 (n + 1)) (A109001 n)).toNat

end

end A179743.P15968717821108375612

/-!
# A179744: a(0) = 1, a(n) = 3*2^(n-1) - n for n>0.

The programs for A179744, the canonical program `A179744.P10369720739337931706` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179744 has offset 0).

The definition of A179744 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179744.P10369720739337931706

`2*a(n-1)+n-2` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179744

/-- `2*a(n-1)+n-2` -/
def P10369720739337931706.Spec : Prop :=
  ∀ n, P10369720739337931706.a n = A179744 n

theorem P10369720739337931706.correct : P10369720739337931706.Spec := by
  intro n
  simp only [A179744]

end A179744

/-! ## A179744.P9862905051491492196

`floor(2^(n-1)*3)-n`
-/

namespace A179744.P9862905051491492196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * 3⌋ - (n : ℤ)

end

end A179744.P9862905051491492196

namespace A179744

/-- `floor(2^(n-1)*3)-n` -/
def P9862905051491492196.Spec : Prop :=
  ∀ n, P9862905051491492196.a n = A179744 n

end A179744

/-! ## A179744.P317481490208469633

`∑[ogf((1-2x+x^2+x^3)/(1-3x+2x^2))]`
-/

namespace A179744.P317481490208469633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, 1] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179744.P317481490208469633

namespace A179744

/-- `∑[ogf((1-2x+x^2+x^3)/(1-3x+2x^2))]` -/
def P317481490208469633.Spec : Prop :=
  ∀ n, P317481490208469633.a n = A179744 n

/-- Found by the tactic `keepers_merged`. -/
theorem P317481490208469633.correct : P317481490208469633.Spec := by
  sequence_tactic Tactics.keepers_merged [A179744] [A179744.P317481490208469633.f1, A179744.P317481490208469633.a, A179744.P10369720739337931706.a] []

end A179744

/-! ## A179744.P5351091012497212440

`ogf((1-2x+x^2+x^3)/(1-4x+5x^2-2x^3))`
-/

namespace A179744.P5351091012497212440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, 1] [1, -4, 5, -2] n

end

end A179744.P5351091012497212440

namespace A179744

/-- `ogf((1-2x+x^2+x^3)/(1-4x+5x^2-2x^3))` -/
def P5351091012497212440.Spec : Prop :=
  ∀ n, P5351091012497212440.a n = A179744 n

/-- Found by the tactic `generating_function`. -/
theorem P5351091012497212440.correct : P5351091012497212440.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179744, Nat.add_sub_cancel, A179744.P5351091012497212440.a, A179744.P10369720739337931706.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179744

/-! ## A179744.P16971351920542649741

`record[2*a(n-2)]-n` with `a(0)=1, a(1)=3`
-/

namespace A179744.P16971351920542649741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (n : ℤ)

end

end A179744.P16971351920542649741

namespace A179744

/-- `record[2*a(n-2)]-n` -/
def P16971351920542649741.Spec : Prop :=
  ∀ n, P16971351920542649741.a n = A179744 n

end A179744

/-! ## A179744.P16360228431225251425

`∑[1+2*a(n-1)]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A179744.P16360228431225251425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  1 + 2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179744.P16360228431225251425

namespace A179744

/-- `∑[1+2*a(n-1)]` -/
def P16360228431225251425.Spec : Prop :=
  ∀ n, (P16360228431225251425.a n : ℤ) = A179744 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16360228431225251425.correct : P16360228431225251425.Spec := by
  sequence_tactic Tactics.keepers_merged [A179744] [A179744.P16360228431225251425.f1, A179744.P16360228431225251425.a, A179744.P10369720739337931706.a] []

end A179744

/-! ## A179744.P7773103603227680443

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=3`
-/

namespace A179744.P7773103603227680443
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 3] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179744.P7773103603227680443

namespace A179744

/-- `∑[∑[2*a(n-1)]]` -/
def P7773103603227680443.Spec : Prop :=
  ∀ n, (P7773103603227680443.a n : ℤ) = A179744 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7773103603227680443.correct : P7773103603227680443.Spec := by
  sequence_tactic Tactics.keepers_merged [A179744] [A179744.P7773103603227680443.f2, A179744.P7773103603227680443.f1, A179744.P7773103603227680443.a, A179744.P10369720739337931706.a] []

end A179744

/-! ## A179744.P15730740218422861224

`2*(a(n-1)-1)+n` with `a(0)=1, a(1)=2`
-/

namespace A179744.P15730740218422861224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (a (n - 1) - 1) + (n : ℤ)

end

end A179744.P15730740218422861224

namespace A179744

/-- `2*(a(n-1)-1)+n` -/
def P15730740218422861224.Spec : Prop :=
  ∀ n, P15730740218422861224.a n = A179744 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15730740218422861224.correct : P15730740218422861224.Spec := by
  intro n
  simp only [A179744, Nat.add_sub_cancel, A179744.P15730740218422861224.a, A179744.P10369720739337931706.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A179744

/-! ## A179744.P3262834010889134578

`n-2*(1-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A179744.P3262834010889134578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℤ) - 2 * (1 - a (n - 1))

end

end A179744.P3262834010889134578

namespace A179744

/-- `n-2*(1-a(n-1))` -/
def P3262834010889134578.Spec : Prop :=
  ∀ n, P3262834010889134578.a n = A179744 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3262834010889134578.correct : P3262834010889134578.Spec := by
  sequence_tactic Tactics.keepers_merged [A179744] [A179744.P3262834010889134578.a, A179744.P10369720739337931706.a] []

end A179744

/-! ## A179744.P1462027885917891244

`∑[a(n-1)+a(n-1)+1]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A179744.P1462027885917891244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179744.P1462027885917891244

namespace A179744

/-- `∑[a(n-1)+a(n-1)+1]` -/
def P1462027885917891244.Spec : Prop :=
  ∀ n, (P1462027885917891244.a n : ℤ) = A179744 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1462027885917891244.correct : P1462027885917891244.Spec := by
  sequence_tactic Tactics.keepers_merged [A179744] [A179744.P1462027885917891244.f1, A179744.P1462027885917891244.a, A179744.P10369720739337931706.a] []

end A179744

/-! ## A179744.P996003112302205831

`a(n-1)+a(n-1)+n-2` with `a(0)=1, a(1)=2`
-/

namespace A179744.P996003112302205831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (a (n - 1) + (n : ℤ)) - 2

end

end A179744.P996003112302205831

namespace A179744

/-- `a(n-1)+a(n-1)+n-2` -/
def P996003112302205831.Spec : Prop :=
  ∀ n, P996003112302205831.a n = A179744 n

/-- Found by the tactic `unfold_ring`. -/
theorem P996003112302205831.correct : P996003112302205831.Spec := by
  intro n
  simp only [A179744, Nat.add_sub_cancel, A179744.P996003112302205831.a, A179744.P10369720739337931706.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A179744

/-! ## A179744.P3692268574994408022

`n-(1-a(n-1))/(1-1/2)` with `a(0)=1, a(1)=2`
-/

namespace A179744.P3692268574994408022
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℚ) - (1 - a (n - 1)) / (1 - (1 : ℚ) / 2)

end

end A179744.P3692268574994408022

namespace A179744

/-- `n-(1-a(n-1))/(1-1/2)` -/
def P3692268574994408022.Spec : Prop :=
  ∀ n, P3692268574994408022.a n = (A179744 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3692268574994408022.correct : P3692268574994408022.Spec := by
  sequence_tactic Tactics.offset_window_closers [A179744] [A179744.P3692268574994408022.a, A179744.P10369720739337931706.a] []

end A179744

/-! ## A179744.P4528187079180188496

`a(n-1)-((2-n)%n-a(n-1))` with `a(0)=1`
-/

namespace A179744.P4528187079180188496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - (Int.tmod (2 - (n : ℤ)) (n : ℤ) - a (n - 1))

end

end A179744.P4528187079180188496

namespace A179744

/-- `a(n-1)-((2-n)%n-a(n-1))` -/
def P4528187079180188496.Spec : Prop :=
  ∀ n, P4528187079180188496.a n = A179744 n

end A179744

/-! ## A179744.P4798413108441238801

`∑[A266550(n+1)]`
-/

namespace A179744.P4798413108441238801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179744.P4798413108441238801

namespace A179744

/-- `∑[A266550(n+1)]` -/
def P4798413108441238801.Spec : Prop :=
  ∀ n, P4798413108441238801.a n = A179744 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4798413108441238801.correct : P4798413108441238801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179744] [A179744.P4798413108441238801.f1, A179744.P4798413108441238801.a, A179744.P10369720739337931706.a] [A266550, A266550.P14581450661997540046.a]

end A179744

/-! ## A179744.P13332468876390597012

`∪[A123720(n+1), A133095(n+1)]`
-/

namespace A179744.P13332468876390597012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A179744.P13332468876390597012

namespace A179744

/-- `∪[A123720(n+1), A133095(n+1)]` -/
def P13332468876390597012.Spec : Prop :=
  ∀ n, (P13332468876390597012.a n : ℤ) = A179744 n

end A179744

/-! ## A179744.P3811898393215875999

`Δ[2*a(n-1)]-n` with `a(0)=2, a(1)=3`
-/

namespace A179744.P3811898393215875999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)

end

end A179744.P3811898393215875999

namespace A179744

/-- `Δ[2*a(n-1)]-n` -/
def P3811898393215875999.Spec : Prop :=
  ∀ n, P3811898393215875999.a n = A179744 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3811898393215875999.correct : P3811898393215875999.Spec := by
  sequence_tactic Tactics.offset_window_closers [A179744] [A179744.P3811898393215875999.f1, A179744.P3811898393215875999.a, A179744.P10369720739337931706.a] []

end A179744

/-! ## A179744.P15220375038080900727

`A095768(n+1)%A054135(n+1)`
-/

namespace A179744.P15220375038080900727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A095768 (n + 1)) (A054135 (n + 1))

end

end A179744.P15220375038080900727

namespace A179744

/-- `A095768(n+1)%A054135(n+1)` -/
def P15220375038080900727.Spec : Prop :=
  ∀ n, P15220375038080900727.a n = A179744 n

end A179744

/-! ## A179744.P7139984012065732259

`A128543(n+1)%A103204(n+1)`
-/

namespace A179744.P7139984012065732259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128543 (n + 1)) (A103204 (n + 1))

end

end A179744.P7139984012065732259

namespace A179744

/-- `A128543(n+1)%A103204(n+1)` -/
def P7139984012065732259.Spec : Prop :=
  ∀ n, P7139984012065732259.a n = A179744 n

end A179744

/-!
# A179745: Triangle read by rows, derived from iterates of operations in which a current eigensequence becomes the left border of a new triangle; with triangles of the form: all 1's except the left border for triangles >1.

The programs for A179745, there is no canonical definition to state claims against.
-/

/-! ## A179745.P10144572876455401938

`A055807(comp[∑[n-1]])`
-/

namespace A179745.P10144572876455401938
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A179745.P10144572876455401938

/-!
# A179746: Numbers of the form p^4*q^2*r^2 where p, q, and r are distinct primes.

The programs for A179746, the canonical program `A179746.P1162274242722090488` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179746 has offset 1).

The definition of A179746 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A085987, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A179746.P1162274242722090488

`A085987(n+1)²`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A179746

/-- `A085987(n+1)²` -/
def P1162274242722090488.Spec : Prop :=
  ∀ n, P1162274242722090488.a n = A179746 (n + 1)

theorem P1162274242722090488.correct : P1162274242722090488.Spec := by
  intro n
  simp only [A179746, Nat.add_sub_cancel]

end A179746

/-! ## A179746.P13294405831420402694

`(eq[9, A292587(n+1)]+1)²`
-/

namespace A179746.P13294405831420402694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292587 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A179746.P13294405831420402694

namespace A179746

/-- `(eq[9, A292587(n+1)]+1)²` -/
def P13294405831420402694.Spec : Prop :=
  ∀ n, (P13294405831420402694.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P18329969238854599344

`A085987(A000027(n+1))^2`
-/

namespace A179746.P18329969238854599344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085987 (A000027 (n + 1)).toNat ^ 2

end

end A179746.P18329969238854599344

namespace A179746

/-- `A085987(A000027(n+1))^2` -/
def P18329969238854599344.Spec : Prop :=
  ∀ n, P18329969238854599344.a n = A179746 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18329969238854599344.correct : P18329969238854599344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179746] [A179746.P18329969238854599344.a, A179746.P1162274242722090488.a] [A000027, A000027.P10331202704469894836.a, A085987, A085987.P14852946335688851702.f1, A085987.P14852946335688851702.a, A030630, A030630.P18236272023832021536.f1, A030630.P18236272023832021536.f2, A030630.P18236272023832021536.a, A212793, A212793.P4153428830166235404.a, A000005, A000005.P16091521709108585461.a, A053864, A053864.P11161676286158153460.f1, A053864.P11161676286158153460.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A189021, A189021.P10636691944896460985.f1, A189021.P10636691944896460985.a]

end A179746

/-! ## A179746.P15818506093868420141

`record[A085987(A354606(n+1))^2]`
-/

namespace A179746.P15818506093868420141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085987 (A354606 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179746.P15818506093868420141

namespace A179746

/-- `record[A085987(A354606(n+1))^2]` -/
def P15818506093868420141.Spec : Prop :=
  ∀ n, P15818506093868420141.a n = A179746 (n + 1)

end A179746

/-! ## A179746.P15715050262823740416

`filter[A030630(n+1), A101637(#)]²`
-/

namespace A179746.P15715050262823740416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101637 (f1 j).toNat = 1) n) ^ 2

end

end A179746.P15715050262823740416

namespace A179746

/-- `filter[A030630(n+1), A101637(#)]²` -/
def P15715050262823740416.Spec : Prop :=
  ∀ n, P15715050262823740416.a n = A179746 (n + 1)

end A179746

/-! ## A179746.P12763714381084777730

`filter[A030630(n+1), A359429(#)]²`
-/

namespace A179746.P12763714381084777730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n) ^ 2

end

end A179746.P12763714381084777730

namespace A179746

/-- `filter[A030630(n+1), A359429(#)]²` -/
def P12763714381084777730.Spec : Prop :=
  ∀ n, P12763714381084777730.a n = A179746 (n + 1)

end A179746

/-! ## A179746.P16121632448832659545

`filter[A030630(n+1), A359474(#)]²`
-/

namespace A179746.P16121632448832659545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n) ^ 2

end

end A179746.P16121632448832659545

namespace A179746

/-- `filter[A030630(n+1), A359474(#)]²` -/
def P16121632448832659545.Spec : Prop :=
  ∀ n, P16121632448832659545.a n = A179746 (n + 1)

end A179746

/-! ## A179746.P18146749129024183764

`filter[A350371(n+1), A359429(#)]²`
-/

namespace A179746.P18146749129024183764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350371 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n) ^ 2

end

end A179746.P18146749129024183764

namespace A179746

/-- `filter[A350371(n+1), A359429(#)]²` -/
def P18146749129024183764.Spec : Prop :=
  ∀ n, P18146749129024183764.a n = A179746 (n + 1)

end A179746

/-! ## A179746.P16443994146040570288

`A085987(A246277(2*(n+1)))^2`
-/

namespace A179746.P16443994146040570288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085987 (A246277 (2 * (n + 1))).toNat ^ 2

end

end A179746.P16443994146040570288

namespace A179746

/-- `A085987(A246277(2*(n+1)))^2` -/
def P16443994146040570288.Spec : Prop :=
  ∀ n, P16443994146040570288.a n = A179746 (n + 1)

end A179746

/-! ## A179746.P17695806250697035240

`∩[A000977(n+1), A030630(n+1)]²`
-/

namespace A179746.P17695806250697035240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P17695806250697035240

namespace A179746

/-- `∩[A000977(n+1), A030630(n+1)]²` -/
def P17695806250697035240.Spec : Prop :=
  ∀ n, (P17695806250697035240.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P14973823146838570172

`∩[A004709(n+1), A030630(n+1)]²`
-/

namespace A179746.P14973823146838570172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P14973823146838570172

namespace A179746

/-- `∩[A004709(n+1), A030630(n+1)]²` -/
def P14973823146838570172.Spec : Prop :=
  ∀ n, (P14973823146838570172.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P1300019796931749975

`∩[A014613(n+1), A030630(n+1)]²`
-/

namespace A179746.P1300019796931749975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P1300019796931749975

namespace A179746

/-- `∩[A014613(n+1), A030630(n+1)]²` -/
def P1300019796931749975.Spec : Prop :=
  ∀ n, (P1300019796931749975.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P13621135748033888289

`∩[A014613(n+1), A033992(n+1)]²`
-/

namespace A179746.P13621135748033888289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033992 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P13621135748033888289

namespace A179746

/-- `∩[A014613(n+1), A033992(n+1)]²` -/
def P13621135748033888289.Spec : Prop :=
  ∀ n, (P13621135748033888289.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P7841647285292534985

`∩[A014613(n+1), A036457(n+1)]²`
-/

namespace A179746.P7841647285292534985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036457 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P7841647285292534985

namespace A179746

/-- `∩[A014613(n+1), A036457(n+1)]²` -/
def P7841647285292534985.Spec : Prop :=
  ∀ n, (P7841647285292534985.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P18030623845295045407

`∩[A030630(n+1), A033992(n+1)]²`
-/

namespace A179746.P18030623845295045407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033992 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P18030623845295045407

namespace A179746

/-- `∩[A030630(n+1), A033992(n+1)]²` -/
def P18030623845295045407.Spec : Prop :=
  ∀ n, (P18030623845295045407.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P925353826860777115

`∩[A014613(n+1), A060687(n+1)]²`
-/

namespace A179746.P925353826860777115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P925353826860777115

namespace A179746

/-- `∩[A014613(n+1), A060687(n+1)]²` -/
def P925353826860777115.Spec : Prop :=
  ∀ n, (P925353826860777115.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P11916463055011499160

`∩[A030630(n+1), A048107(n+1)]²`
-/

namespace A179746.P11916463055011499160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048107 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P11916463055011499160

namespace A179746

/-- `∩[A030630(n+1), A048107(n+1)]²` -/
def P11916463055011499160.Spec : Prop :=
  ∀ n, (P11916463055011499160.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P15828092410392622213

`∩[A014613(n+1), A070011(n+1)]²`
-/

namespace A179746.P15828092410392622213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070011 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P15828092410392622213

namespace A179746

/-- `∩[A014613(n+1), A070011(n+1)]²` -/
def P15828092410392622213.Spec : Prop :=
  ∀ n, (P15828092410392622213.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P7004964963899092979

`∩[A014613(n+1), A072357(n+1)]²`
-/

namespace A179746.P7004964963899092979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P7004964963899092979

namespace A179746

/-- `∩[A014613(n+1), A072357(n+1)]²` -/
def P7004964963899092979.Spec : Prop :=
  ∀ n, (P7004964963899092979.a n : ℤ) = A179746 (n + 1)

end A179746

/-! ## A179746.P3424051905945751289

`∩[A014613(n+1), A072588(n+1)]²`
-/

namespace A179746.P3424051905945751289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A179746.P3424051905945751289

namespace A179746

/-- `∩[A014613(n+1), A072588(n+1)]²` -/
def P3424051905945751289.Spec : Prop :=
  ∀ n, (P3424051905945751289.a n : ℤ) = A179746 (n + 1)

end A179746

/-!
# A179747: Numbers of the form p^8*q*r where p, q, and r are distinct primes.

The programs for A179747, there is no canonical definition to state claims against.
-/

/-! ## A179747.P17629374377057210194

`∩[A175746(n+1), A195091(n+1)]`
-/

namespace A179747.P17629374377057210194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175746 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179747.P17629374377057210194

/-! ## A179747.P8138794296472479489

`filter[A175746(n+1), A359466(#)]`
-/

namespace A179747.P8138794296472479489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A179747.P8138794296472479489

/-! ## A179747.P16426804494531037046

`filter[A046314(n+1), A340370(#)]`
-/

namespace A179747.P16426804494531037046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046314 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340370 (f1 j).toNat = 1) n)

end

end A179747.P16426804494531037046

/-! ## A179747.P3093800977936094378

`filter[A046314(n+1), A359606(#)]`
-/

namespace A179747.P3093800977936094378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046314 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359606 (f1 j).toNat = 1) n)

end

end A179747.P3093800977936094378

/-! ## A179747.P6609721793608943722

`filter[A175746(n+1), A340370(#)]`
-/

namespace A179747.P6609721793608943722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340370 (f1 j).toNat = 1) n)

end

end A179747.P6609721793608943722

/-!
# A179748: Triangle T(n,k) read by rows. T(n,1)=1, k > 1: T(n,k) = Sum_{i=1..k-1} T(n-i,k-1).

The programs for A179748, there is no canonical definition to state claims against.
-/

/-! ## A179748.P12208335508862667284

`A177517(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A179748.P12208335508862667284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A177517 (n + 1) + SequenceMachineLib.triUp a n

end

end A179748.P12208335508862667284

/-! ## A179748.P15316954362572294300

`∏{e}[A025227(A360333(n+1)), #]`
-/

namespace A179748.P15316954362572294300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025227 (A360333 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A179748.P15316954362572294300

/-! ## A179748.P10687550900059850604

`A110592(A084558(n)^A306209(n))`
-/

namespace A179748.P10687550900059850604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110592 (SequenceMachineLib.roundAway ((A084558 n : ℚ) ^ (A306209 n : ℤ))).toNat

end

end A179748.P10687550900059850604

/-! ## A179748.P571774695431220398

`A002266(A119605(A209563(n+1)+3))`
-/

namespace A179748.P571774695431220398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A119605 (A209563 (n + 1) + 3).toNat).toNat

end

end A179748.P571774695431220398

/-! ## A179748.P10703469669239529958

`A000120(A329738((1+col(n))*T(n-1,k)+T(n-1,k-1)))` with `a(0)=1`
-/

namespace A179748.P10703469669239529958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000120 (A329738 ((1 + SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n).toNat).toNat

end

end A179748.P10703469669239529958

/-!
# A179749: Subsequence of A179748. Equals A179748 beginning at the second column.

The programs for A179749, there is no canonical definition to state claims against.
-/

/-! ## A179749.P2649301384974054525

`A179748(comp[∑[n]]+1)`
-/

namespace A179749.P2649301384974054525
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179748 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A179749.P2649301384974054525

/-! ## A179749.P14140826530385916861

`A224698(n+1)+A178798(A118350(n))`
-/

namespace A179749.P14140826530385916861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224698 (n + 1) + A178798 (A118350 n).toNat

end

end A179749.P14140826530385916861

/-! ## A179749.P13727396693194008199

`A340988(A333901(n))+A224698(n+1)`
-/

namespace A179749.P13727396693194008199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340988 ((A333901 n).toNat + 91) + A224698 (n + 1)

end

end A179749.P13727396693194008199

/-! ## A179749.P17070086677840379320

`A224698(A328617(n+1))`
-/

namespace A179749.P17070086677840379320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224698 (A328617 (n + 1)).toNat

end

end A179749.P17070086677840379320

/-! ## A179749.P7533297214183443258

`A224698(A055644(n+1))`
-/

namespace A179749.P7533297214183443258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224698 (A055644 (n + 1)).toNat

end

end A179749.P7533297214183443258

/-!
# A179750: Triangle T(n,k) read by rows. Matrix inverse of A179749.

The programs for A179750, there is no canonical definition to state claims against.
-/

/-! ## A179750.P3997970605752148352

`A097807(n)*A163352(abs(A126126(n)))`
-/

namespace A179750.P3997970605752148352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A163352 |A126126 n|.toNat

end

end A179750.P3997970605752148352

/-! ## A179750.P5589350729197035197

`A163352(A097807(n)*A126126(n))/A097807(n)`
-/

namespace A179750.P5589350729197035197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163352 (A097807 n * A126126 n).toNat : ℚ) / (A097807 n : ℚ)

end

end A179750.P5589350729197035197

/-!
# A179751: Maximum depth/height of binary trees encoded by A014486.

The programs for A179751, there is no canonical definition to state claims against.
-/

/-! ## A179751.P14800540195554947847

`A126303(A153835(n))`
-/

namespace A179751.P14800540195554947847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126303 (A153835 n).toNat

end

end A179751.P14800540195554947847

/-! ## A179751.P8501903459335826199

`A324923(A127302(n))`
-/

namespace A179751.P8501903459335826199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324923 (A127302 n).toNat

end

end A179751.P8501903459335826199

/-! ## A179751.P2761585770350891434

`A037810(A127302(n))`
-/

namespace A179751.P2761585770350891434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037810 (A127302 n).toNat

end

end A179751.P2761585770350891434

/-! ## A179751.P16009519288637173476

`A179752(A057123(n))`
-/

namespace A179751.P16009519288637173476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179752 (A057123 n).toNat

end

end A179751.P16009519288637173476

/-! ## A179751.P10647207753906423870

`A109082(∏{p}[A127302(n), #])`
-/

namespace A179751.P10647207753906423870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127302 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109082 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A179751.P10647207753906423870

/-!
# A179752: Maximum depth of parenthesizations encoded by A014486, or correspondingly, maximum height for the equivalent general trees.

The programs for A179752, there is no canonical definition to state claims against.
-/

/-! ## A179752.P16475927533606465062

`A358552(A127301(n))-1`
-/

namespace A179752.P16475927533606465062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358552 (A127301 n).toNat - 1

end

end A179752.P16475927533606465062

/-! ## A179752.P8722457423109068915

`A109082(A127301(n))`
-/

namespace A179752.P8722457423109068915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109082 (A127301 n).toNat

end

end A179752.P8722457423109068915

/-! ## A179752.P16960715803522683170

`A272604(A057520(n))`
-/

namespace A179752.P16960715803522683170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272604 (A057520 n).toNat

end

end A179752.P16960715803522683170

/-! ## A179752.P119247251875384893

`A319416(A014486(n))-A000007(n)`
-/

namespace A179752.P119247251875384893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319416 (A014486 n).toNat - A000007 n

end

end A179752.P119247251875384893

/-! ## A179752.P13409536712674539561

`A057427(n)*A319416(A014486(n))`
-/

namespace A179752.P13409536712674539561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A319416 (A014486 n).toNat

end

end A179752.P13409536712674539561

/-! ## A179752.P12436755910232642536

`A319416(A014486(n))%A053439(n)`
-/

namespace A179752.P12436755910232642536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319416 (A014486 n).toNat) (A053439 n)

end

end A179752.P12436755910232642536

/-! ## A179752.P6756677265638183812

`A319416(A014486(n))-A035327(A038573(n))`
-/

namespace A179752.P6756677265638183812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319416 (A014486 n).toNat - A035327 (A038573 n).toNat

end

end A179752.P6756677265638183812

/-! ## A179752.P17342157832081069211

`A246359(A071156(n))`
-/

namespace A179752.P17342157832081069211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246359 (A071156 n).toNat

end

end A179752.P17342157832081069211

/-! ## A179752.P7148093074550020864

`A246359(A071155(n))`
-/

namespace A179752.P7148093074550020864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246359 (A071155 n).toNat

end

end A179752.P7148093074550020864

/-! ## A179752.P894498982082792035

`A272604(A014486(n))`
-/

namespace A179752.P894498982082792035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272604 (A014486 n).toNat

end

end A179752.P894498982082792035

/-! ## A179752.P13403839453975898732

`A319416(2*A014486(n))-1`
-/

namespace A179752.P13403839453975898732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319416 (2 * A014486 n).toNat - 1

end

end A179752.P13403839453975898732

/-! ## A179752.P3864618282507723234

`a(A126309(n))+1` with `a(0)=0`
-/

namespace A179752.P3864618282507723234
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A126309 n).toNat + 1

end

end A179752.P3864618282507723234

/-! ## A179752.P15535681701991675664

`A033307(a(A126309(n)))` with `a(0)=0`
-/

namespace A179752.P15535681701991675664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A033307 (a (A126309 n).toNat).toNat

end

end A179752.P15535681701991675664

/-! ## A179752.P13407249683797697556

`A153246(n)+A057427(n)`
-/

namespace A179752.P13407249683797697556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153246 n + A057427 n

end

end A179752.P13407249683797697556

/-! ## A179752.P8791363373375154230

`A178334(n)+A153246(n)`
-/

namespace A179752.P8791363373375154230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n + A153246 n

end

end A179752.P8791363373375154230

/-! ## A179752.P6527560535728017874

`A153246(n)-A057428(n)`
-/

namespace A179752.P6527560535728017874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153246 n - A057428 n

end

end A179752.P6527560535728017874

/-! ## A179752.P9952989267461281602

`A040000(n)+A153246(n)-1`
-/

namespace A179752.P9952989267461281602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + (A153246 n - 1)

end

end A179752.P9952989267461281602

/-!
# A179753: Integers (2k)-1..0 followed by integers (2k)+1..0 and so on.

The programs for A179753, the canonical program `A179753.P14864369555432723012` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179753 has offset 1).

The definition of A179753 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179753.P14864369555432723012

`2*A000194(n+1)-A074294(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A179753

/-- `2*A000194(n+1)-A074294(n+1)` -/
def P14864369555432723012.Spec : Prop :=
  ∀ n, P14864369555432723012.a n = A179753 (n + 1)

theorem P14864369555432723012.correct : P14864369555432723012.Spec := by
  intro n
  simp only [A179753, Nat.add_sub_cancel]

end A179753

/-! ## A179753.P6338335984454354685

`abs(1-n²%comp[n²])`
-/

namespace A179753.P6338335984454354685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ((n ^ 2 % SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℕ) : ℤ)|

end

end A179753.P6338335984454354685

namespace A179753

/-- `abs(1-n²%comp[n²])` -/
def P6338335984454354685.Spec : Prop :=
  ∀ n, P6338335984454354685.a n = A179753 (n + 1)

end A179753

/-! ## A179753.P11691640624006648115

`(n+1)²%(comp[n²]+1)`
-/

namespace A179753.P11691640624006648115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 % (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A179753.P11691640624006648115

namespace A179753

/-- `(n+1)²%(comp[n²]+1)` -/
def P11691640624006648115.Spec : Prop :=
  ∀ n, (P11691640624006648115.a n : ℤ) = A179753 (n + 1)

end A179753

/-! ## A179753.P8182481231444535641

`(n-comp[n²])²-(comp[n²]+1)`
-/

namespace A179753.P8182481231444535641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)) ^ 2 - (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1 : ℤ)

end

end A179753.P8182481231444535641

namespace A179753

/-- `(n-comp[n²])²-(comp[n²]+1)` -/
def P8182481231444535641.Spec : Prop :=
  ∀ n, P8182481231444535641.a n = A179753 (n + 1)

end A179753

/-! ## A179753.P18287257418538090926

`abs(1-A080883(A000037(n+1)))`
-/

namespace A179753.P18287257418538090926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A080883 (A000037 (n + 1)).toNat|

end

end A179753.P18287257418538090926

namespace A179753

/-- `abs(1-A080883(A000037(n+1)))` -/
def P18287257418538090926.Spec : Prop :=
  ∀ n, P18287257418538090926.a n = A179753 (n + 1)

end A179753

/-! ## A179753.P631217113577598617

`A068527(comp[n²]+1)`
-/

namespace A179753.P631217113577598617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A179753.P631217113577598617

namespace A179753

/-- `A068527(comp[n²]+1)` -/
def P631217113577598617.Spec : Prop :=
  ∀ n, P631217113577598617.a n = A179753 (n + 1)

end A179753

/-! ## A179753.P11558077183225370897

`A025581(round(sqrt(n+1))²+n)`
-/

namespace A179753.P11558077183225370897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)) ^ 2 + (n : ℤ)).toNat

end

end A179753.P11558077183225370897

namespace A179753

/-- `A025581(round(sqrt(n+1))²+n)` -/
def P11558077183225370897.Spec : Prop :=
  ∀ n, P11558077183225370897.a n = A179753 (n + 1)

end A179753

/-! ## A179753.P2041355215661932879

`A028391(A253515(n+1)²)/A253515(n+1)`
-/

namespace A179753.P2041355215661932879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028391 (A253515 (n + 1) ^ 2).toNat : ℚ) / (A253515 (n + 1) : ℚ)

end

end A179753.P2041355215661932879

namespace A179753

/-- `A028391(A253515(n+1)²)/A253515(n+1)` -/
def P2041355215661932879.Spec : Prop :=
  ∀ n, P2041355215661932879.a n = (A179753 (n + 1) : ℚ)

end A179753

/-! ## A179753.P10536523616416176836

`val(A192113(n+2), 2)`
-/

namespace A179753.P10536523616416176836
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A192113 (n + 2)).toNat 2

end

end A179753.P10536523616416176836

namespace A179753

/-- `val(A192113(n+2), 2)` -/
def P10536523616416176836.Spec : Prop :=
  ∀ n, (P10536523616416176836.a n : ℤ) = A179753 (n + 1)

end A179753

/-! ## A179753.P4776530132440380842

`val(A192158(n+2), 3)`
-/

namespace A179753.P4776530132440380842
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A192158 (n + 2)).toNat 3

end

end A179753.P4776530132440380842

namespace A179753

/-- `val(A192158(n+2), 3)` -/
def P4776530132440380842.Spec : Prop :=
  ∀ n, (P4776530132440380842.a n : ℤ) = A179753 (n + 1)

end A179753

/-!
# A179754: Iterates of A122237 starting from the initial value 6.

The programs for A179754, there is no canonical definition to state claims against.
-/

/-! ## A179754.P589393124976499789

`A057548(A082358(a(n-1)))` with `a(0)=6`
-/

namespace A179754.P589393124976499789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A057548 (A082358 (a (n - 1)).toNat).toNat

end

end A179754.P589393124976499789

/-!
# A179755: a(n) = A014486(A179754(n)).

The programs for A179755, there is no canonical definition to state claims against.
-/

/-! ## A179755.P124743776513012322

`A014486(A179754(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A179755.P124743776513012322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014486 (A179754 (n + 1)).toNat

end

end A179755.P124743776513012322

/-! ## A179755.P3637087535270868890

`A057520(A179754(n+1))*A079416(n+1)`
-/

namespace A179755.P3637087535270868890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057520 (A179754 (n + 1)).toNat * A079416 (n + 1)

end

end A179755.P3637087535270868890

/-! ## A179755.P14179336715260667762

`A057520(A179754(n+1))*A058263(A179847(n+1))`
-/

namespace A179755.P14179336715260667762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057520 (A179754 (n + 1)).toNat * A058263 (A179847 (n + 1)).toNat

end

end A179755.P14179336715260667762

/-!
# A179756: Iterates of A122237 starting from the initial value 8.

The programs for A179756, there is no canonical definition to state claims against.
-/

/-! ## A179756.P2459209277776514999

`A258025(A125654(n+3)+A125654(n))`
-/

namespace A179756.P2459209277776514999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258025 (A125654 (n + 3) + A125654 n).toNat

end

end A179756.P2459209277776514999

/-!
# A179757: a(n) = A014486(A179756(n)).

The programs for A179757, there is no canonical definition to state claims against.
-/

/-! ## A179757.P1551062632967026493

`A014486(A179756(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A179757.P1551062632967026493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014486 (A179756 (n + 1)).toNat

end

end A179757.P1551062632967026493

/-! ## A179757.P16002420530157550888

`A057520(A179756(n+1))*A079416(n+1)`
-/

namespace A179757.P16002420530157550888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057520 (A179756 (n + 1)).toNat * A079416 (n + 1)

end

end A179757.P16002420530157550888

/-! ## A179757.P4585071689620361221

`A000010(A179846(n+3))*A057520(A179756(n+1))`
-/

namespace A179757.P4585071689620361221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A179846 (n + 3)).toNat * A057520 (A179756 (n + 1)).toNat

end

end A179757.P4585071689620361221

/-!
# A179758: Binary expansions of A080069 (A080070) concatenated together to a single binary sequence, so that from each term of A080069, the most significant bits come before the least significant bits.

The programs for A179758, there is no canonical definition to state claims against.
-/

/-! ## A179758.P924580155317562816

`A267053(A224498(n+2)+A059841(n))`
-/

namespace A179758.P924580155317562816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267053 (A224498 (n + 2) + A059841 n).toNat

end

end A179758.P924580155317562816

/-! ## A179758.P16585736418523885657

`A010060(A124574(n+1)-A088722(n+1))`
-/

namespace A179758.P16585736418523885657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A124574 (n + 1) - A088722 (n + 1)).toNat

end

end A179758.P16585736418523885657

/-! ## A179758.P14531849309386580872

`A269027(A211868(n+1))`
-/

namespace A179758.P14531849309386580872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269027 (A211868 (n + 1)).toNat

end

end A179758.P14531849309386580872

/-! ## A179758.P1281383135986527991

`A276793(A193362(n+2))`
-/

namespace A179758.P1281383135986527991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276793 (A193362 (n + 2)).toNat

end

end A179758.P1281383135986527991

/-! ## A179758.P13316268543127707803

`A106665(A160536(n))`
-/

namespace A179758.P13316268543127707803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106665 (A160536 n).toNat

end

end A179758.P13316268543127707803

/-!
# A179759: Partial sums of -(A033999(A179758(n))).

The programs for A179759, there is no canonical definition to state claims against.
-/

/-! ## A179759.P17127240326371008635

`∑[2*A179758(1+n)-1]`
-/

namespace A179759.P17127240326371008635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179758 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179759.P17127240326371008635

/-! ## A179759.P2119771981967322140

`A004273(∑[A179758(1+n)])-n`
-/

namespace A179759.P2119771981967322140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179758 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179759.P2119771981967322140

/-! ## A179759.P18319369846185274368

`A317107(∑[A179758(1+n)])-n`
-/

namespace A179759.P18319369846185274368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179758 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317107 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179759.P18319369846185274368

/-! ## A179759.P13415913665066650935

`A005843(∑[A179758(n+1)])-(n+1)`
-/

namespace A179759.P13415913665066650935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179758 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n + 1 : ℤ)

end

end A179759.P13415913665066650935

/-! ## A179759.P6613956445517078527

`A005408(∑[A179758(n+1)])-(n+2)`
-/

namespace A179759.P6613956445517078527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179758 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n + 2 : ℤ)

end

end A179759.P6613956445517078527

/-! ## A179759.P9534390034388279882

`∑[A158388((n+1)*A179758(n+1))]`
-/

namespace A179759.P9534390034388279882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 ((n + 1 : ℤ) * A179758 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179759.P9534390034388279882

/-!
# A179761: Binary expansions of A122242 (A122243) concatenated together to a single binary sequence, so that from each term of A122242, the most significant bits come before the least significant bits.

The programs for A179761, there is no canonical definition to state claims against.
-/

/-! ## A179761.P13107107192722225764

`xor(A179762(n+1), A179827(n+1))`
-/

namespace A179761.P13107107192722225764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A179762 (n + 1)) (A179827 (n + 1))

end

end A179761.P13107107192722225764

/-! ## A179761.P10751955686797951071

`xor(A179763(n+1), A179828(n+1))`
-/

namespace A179761.P10751955686797951071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A179763 (n + 1)) (A179828 (n + 1))

end

end A179761.P10751955686797951071

/-! ## A179761.P7881968391176755411

`(A179762(n+1-char[7])-A179827(n+1))²`
-/

namespace A179761.P7881968391176755411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A179762 (n + 1 - (if ∃ j, f1 j = n then 1 else 0)) - A179827 (n + 1)) ^ 2

end

end A179761.P7881968391176755411

/-! ## A179761.P14904113290216806416

`(A179762(n+1)-A179827(n+1))^A002378(n)`
-/

namespace A179761.P14904113290216806416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179762 (n + 1) - A179827 (n + 1) : ℚ) ^ (A002378 n : ℤ)

end

end A179761.P14904113290216806416

/-! ## A179761.P17321399254103390828

`(A179763(n+1)-A179828(n+1))^A002378(n)`
-/

namespace A179761.P17321399254103390828
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179763 (n + 1) - A179828 (n + 1) : ℚ) ^ (A002378 n : ℤ)

end

end A179761.P17321399254103390828

/-! ## A179761.P1821626259579071952

`(A179762(n+1)-A179827(n+1))^A014486(n)`
-/

namespace A179761.P1821626259579071952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179762 (n + 1) - A179827 (n + 1) : ℚ) ^ (A014486 n : ℤ)

end

end A179761.P1821626259579071952

/-! ## A179761.P15765838496632190157

`(A179763(n+1)-A179828(n+1))^A014486(n)`
-/

namespace A179761.P15765838496632190157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179763 (n + 1) - A179828 (n + 1) : ℚ) ^ (A014486 n : ℤ)

end

end A179761.P15765838496632190157

/-! ## A179761.P643825934044688586

`lcm(A179762(n+1)-A179827(n+1), A033999(n))`
-/

namespace A179761.P643825934044688586
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A179762 (n + 1) - A179827 (n + 1)) (A033999 n)

end

end A179761.P643825934044688586

/-!
# A179762: Binary expansions of A122245 (A122246) concatenated together to a single binary sequence, so that from each term of A122245, the most significant bits come before the least significant bits.

The programs for A179762, there is no canonical definition to state claims against.
-/

/-! ## A179762.P9325168040323701448

`xor(A179761(n+1), A179827(n+1))`
-/

namespace A179762.P9325168040323701448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A179761 (n + 1)) (A179827 (n + 1))

end

end A179762.P9325168040323701448

/-! ## A179762.P9878999852553135863

`xor(A179763(1+n), A179829(n+1))`
-/

namespace A179762.P9878999852553135863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A179763 (1 + n)) (A179829 (n + 1))

end

end A179762.P9878999852553135863

/-! ## A179762.P9730186026077097048

`(A179763(n+1)-A179829(n+1))^4`
-/

namespace A179762.P9730186026077097048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A179763 (n + 1) - A179829 (n + 1)) ^ 4

end

end A179762.P9730186026077097048

/-! ## A179762.P14335219132479542277

`(A179761(n+1)-A179827(n+1))^A014486(n)`
-/

namespace A179762.P14335219132479542277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179761 (n + 1) - A179827 (n + 1) : ℚ) ^ (A014486 n : ℤ)

end

end A179762.P14335219132479542277

/-! ## A179762.P7531480432164857672

`lcm(A179761(n+1)-A179827(n+1), A033999(n))`
-/

namespace A179762.P7531480432164857672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A179761 (n + 1) - A179827 (n + 1)) (A033999 n)

end

end A179762.P7531480432164857672

/-!
# A179763: Binary expansions of A179757 concatenated together to a single binary sequence, so that from each term of A179757, the most significant bits come before the least significant bits.

The programs for A179763, there is no canonical definition to state claims against.
-/

/-! ## A179763.P7258009196992241665

`xor(A179761(n+1), A179828(n+1))`
-/

namespace A179763.P7258009196992241665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A179761 (n + 1)) (A179828 (n + 1))

end

end A179763.P7258009196992241665

/-! ## A179763.P4403258470677607628

`xor(A179762(n+1), A179829(n+1))`
-/

namespace A179763.P4403258470677607628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A179762 (n + 1)) (A179829 (n + 1))

end

end A179763.P4403258470677607628

/-! ## A179763.P8930627402461922540

`(A179761(n+1)-A179828(n+1))^A002378(n)`
-/

namespace A179763.P8930627402461922540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179761 (n + 1) - A179828 (n + 1) : ℚ) ^ (A002378 n : ℤ)

end

end A179763.P8930627402461922540

/-! ## A179763.P18139157765865998883

`(A179761(n+1)-A179828(n+1))^A014486(n)`
-/

namespace A179763.P18139157765865998883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179761 (n + 1) - A179828 (n + 1) : ℚ) ^ (A014486 n : ℤ)

end

end A179763.P18139157765865998883

/-! ## A179763.P4807342109061156433

`(A179762(n+1)-A179829(n+1))^A014486(n)`
-/

namespace A179763.P4807342109061156433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179762 (n + 1) - A179829 (n + 1) : ℚ) ^ (A014486 n : ℤ)

end

end A179763.P4807342109061156433

/-! ## A179763.P2086397682506067025

`lcm(A179761(n+1)-A179828(n+1), A033999(n))`
-/

namespace A179763.P2086397682506067025
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A179761 (n + 1) - A179828 (n + 1)) (A033999 n)

end

end A179763.P2086397682506067025

/-!
# A179764: Partial sums of -(A033999(A179761(n))).

The programs for A179764, there is no canonical definition to state claims against.
-/

/-! ## A179764.P15803173903208809115

`∑[2*A179761(1+n)-1]`
-/

namespace A179764.P15803173903208809115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179761 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179764.P15803173903208809115

/-! ## A179764.P9802363666083268768

`A004273(∑[A179761(1+n)])-n`
-/

namespace A179764.P9802363666083268768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179761 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179764.P9802363666083268768

/-! ## A179764.P14140483363720677255

`A247328(∑[A179761(1+n)])-n`
-/

namespace A179764.P14140483363720677255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179761 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247328 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179764.P14140483363720677255

/-! ## A179764.P14177234496653940449

`A317107(∑[A179761(n+1)])-n`
-/

namespace A179764.P14177234496653940449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179761 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317107 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179764.P14177234496653940449

/-! ## A179764.P9743307988717370283

`A005843(∑[A179761(n+1)])-(n+1)`
-/

namespace A179764.P9743307988717370283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179761 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n + 1 : ℤ)

end

end A179764.P9743307988717370283

/-!
# A179765: Partial sums of -(A033999(A179762(n))).

The programs for A179765, there is no canonical definition to state claims against.
-/

/-! ## A179765.P4882638856301007853

`∑[2*A179762(1+n)-1]`
-/

namespace A179765.P4882638856301007853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179762 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179765.P4882638856301007853

/-! ## A179765.P7220469553520589573

`A004273(∑[A179762(1+n)])-n`
-/

namespace A179765.P7220469553520589573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179762 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179765.P7220469553520589573

/-! ## A179765.P3569212928895468763

`A004277(∑[A179762(n+1)])-(n+1)`
-/

namespace A179765.P3569212928895468763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179762 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n + 1 : ℤ)

end

end A179765.P3569212928895468763

/-! ## A179765.P7456544986399227520

`A005843(∑[A179762(n+1)])-(n+1)`
-/

namespace A179765.P7456544986399227520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179762 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n + 1 : ℤ)

end

end A179765.P7456544986399227520

/-! ## A179765.P9568508426766654812

`A005408(∑[A179762(n+1)])-(n+2)`
-/

namespace A179765.P9568508426766654812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179762 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n + 2 : ℤ)

end

end A179765.P9568508426766654812

/-!
# A179766: Partial sums of -(A033999(A179763(n))).

The programs for A179766, there is no canonical definition to state claims against.
-/

/-! ## A179766.P16757144205409364595

`∑[2*A179763(1+n)-1]`
-/

namespace A179766.P16757144205409364595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179763 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179766.P16757144205409364595

/-! ## A179766.P1071072272681023954

`A004273(∑[A179763(1+n)])-n`
-/

namespace A179766.P1071072272681023954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179763 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179766.P1071072272681023954

/-! ## A179766.P6920845625189095013

`A247328(∑[A179763(1+n)])-n`
-/

namespace A179766.P6920845625189095013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179763 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247328 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179766.P6920845625189095013

/-! ## A179766.P2462609703763411281

`A317107(∑[A179763(n+1)])-n`
-/

namespace A179766.P2462609703763411281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317107 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179766.P2462609703763411281

/-! ## A179766.P8349506243685380684

`A317439(∑[A179763(n+1)])-n`
-/

namespace A179766.P8349506243685380684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n : ℤ)

end

end A179766.P8349506243685380684

/-! ## A179766.P3543173579227295979

`A005843(∑[A179763(n+1)])-(n+1)`
-/

namespace A179766.P3543173579227295979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - (n + 1 : ℤ)

end

end A179766.P3543173579227295979

/-!
# A179767: a(n) is the smallest prime of the form 4k + 3 such that the first n iterations of the map p -> 4p + 3 are prime with the next iteration being composite.

The programs for A179767, there is no canonical definition to state claims against.
-/

/-! ## A179767.P4028454361944856028

`A006530(A226962(n+1)+11)`
-/

namespace A179767.P4028454361944856028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A226962 (n + 1) + 11).toNat

end

end A179767.P4028454361944856028

/-!
# A179768: Semiprimes of form p*q with p < q, such that 2^p - 1 == 0 (mod q).

The programs for A179768, there is no canonical definition to state claims against.
-/

/-! ## A179768.P7320201128262056544

`∩[A054395(n+1), A093106(n+1)]`
-/

namespace A179768.P7320201128262056544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179768.P7320201128262056544

/-! ## A179768.P10607211455489406814

`∩[A064899(n+1), A093106(n+1)]`
-/

namespace A179768.P10607211455489406814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179768.P10607211455489406814

/-! ## A179768.P5283546868857126244

`filter[A093106(n+1), A354927(#)]`
-/

namespace A179768.P5283546868857126244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093106 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A179768.P5283546868857126244

/-! ## A179768.P7315665861073378860

`filter[A093106(n+1), A374128(#)]`
-/

namespace A179768.P7315665861073378860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093106 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A179768.P7315665861073378860

/-! ## A179768.P1095937235255123783

`∩[A001358(n+1), A093106(n+1)]`
-/

namespace A179768.P1095937235255123783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179768.P1095937235255123783

/-!
# A179769: Number of steps for the map of primes p -> 4p + 3, starting at the n-th prime == 3 (mod 4), needed to reach the final prime in the trajectory.

The programs for A179769, there is no canonical definition to state claims against.
-/

/-! ## A179769.P6496039208884530684

`A075522(A332807(2*(n+1)))-1`
-/

namespace A179769.P6496039208884530684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075522 (A332807 (2 * (n + 1))).toNat - 1

end

end A179769.P6496039208884530684

/-! ## A179769.P1424123254044803897

`11%A075522(A332807(2*n+2))`
-/

namespace A179769.P1424123254044803897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 11 (A075522 (A332807 (2 * n + 2)).toNat)

end

end A179769.P1424123254044803897

/-! ## A179769.P433785744989480813

`A080843(A250120(n+1)+A023431(n))`
-/

namespace A179769.P433785744989480813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080843 (A250120 (n + 1) + A023431 n).toNat

end

end A179769.P433785744989480813

/-! ## A179769.P13593929481131659277

`A054546(A164387(n))-A054521(n+1)`
-/

namespace A179769.P13593929481131659277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054546 (A164387 n).toNat - A054521 (n + 1)

end

end A179769.P13593929481131659277

/-! ## A179769.P17603972544417311739

`A050605(A094954(3*n+4)+A001414(n+2)+2)`
-/

namespace A179769.P17603972544417311739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050605 (A094954 (3 * n + 4) + (A001414 (n + 2) + 2)).toNat

end

end A179769.P17603972544417311739

/-!
# A179770: The fourth central column of triangle A122242, i.e., A179761(4), A179761(11), A179761(20), A179761(31), ...

The programs for A179770, there is no canonical definition to state claims against.
-/

/-! ## A179770.P10637440268227803905

`A179761(A028875(n+3))`
-/

namespace A179770.P10637440268227803905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179761 (A028875 (n + 3)).toNat

end

end A179770.P10637440268227803905

/-! ## A179770.P17482682521970990591

`A179761((n+3)²-5)`
-/

namespace A179770.P17482682521970990591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179761 ((n + 3) ^ 2 - 5)

end

end A179770.P17482682521970990591

/-! ## A179770.P12687697859698753426

`A179828((n+3)²-5)`
-/

namespace A179770.P12687697859698753426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179828 ((n + 3) ^ 2 - 5)

end

end A179770.P12687697859698753426

/-! ## A179770.P5599712824363674864

`A188093(A027642(n+1))`
-/

namespace A179770.P5599712824363674864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188093 (A027642 (n + 1)).toNat

end

end A179770.P5599712824363674864

/-! ## A179770.P18009832358773978382

`A267155(A090106(n+1))`
-/

namespace A179770.P18009832358773978382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267155 (A090106 (n + 1)).toNat

end

end A179770.P18009832358773978382

/-!
# A179771: Quadrisection of the fourth central column of triangle A122242, a(n) = A179770(4*n).

The programs for A179771, there is no canonical definition to state claims against.
-/

/-! ## A179771.P12824699102276118188

`A179770(4*(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A179771.P12824699102276118188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (4 * (n + 1))

end

end A179771.P12824699102276118188

/-! ## A179771.P12636926802245153458

`Δ[fp[A179772(n+1)]]`
-/

namespace A179771.P12636926802245153458
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179772 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A179771.P12636926802245153458

/-! ## A179771.P14961131095259835990

`char[A179772(1+n)-1]`
-/

namespace A179771.P14961131095259835990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179772 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A179771.P14961131095259835990

/-! ## A179771.P3342129134127919465

`char[A179773(n)+a(n-1)]` with `a(0)=0`
-/

namespace A179771.P3342129134127919465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A179773 n + f1 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A179771.P3342129134127919465

/-! ## A179771.P8875143414661851012

`char[A023443(A179772(1+n))]`
-/

namespace A179771.P8875143414661851012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A179772 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A179771.P8875143414661851012

/-! ## A179771.P4272961736423322105

`char[eq[1, A179770(A008574(n))]-1]`
-/

namespace A179771.P4272961736423322105
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (A008574 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A179771.P4272961736423322105

/-! ## A179771.P12202844958607006144

`A000007(n)+char[∑[A179773(n+1)]]`
-/

namespace A179771.P12202844958607006144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179773 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A179771.P12202844958607006144

/-! ## A179771.P2899887012056404456

`A179761(A028875(Δ[2*(n+1)²]))`
-/

namespace A179771.P2899887012056404456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179761 (A028875 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A179771.P2899887012056404456

/-! ## A179771.P1750203104453231248

`char[comp[A179774(n+1)-1]]`
-/

namespace A179771.P1750203104453231248
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179774 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A179771.P1750203104453231248

/-! ## A179771.P6090180933468621625

`char[A023443(n)*A179770(A008574(n))]`
-/

namespace A179771.P6090180933468621625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 n * A179770 (A008574 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A179771.P6090180933468621625

/-!
# A179772: Position of ones in A179771.

The programs for A179772, there is no canonical definition to state claims against.
-/

/-! ## A179772.P16671077915008476819

`A179773(n)+a(n-1)` with `a(0)=1`
-/

namespace A179772.P16671077915008476819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A179773 n + a (n - 1)

end

end A179772.P16671077915008476819

/-! ## A179772.P5968128342316240143

`∑[A179773(round(sqrt(n²+1)))]`
-/

namespace A179772.P5968128342316240143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179773 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179772.P5968128342316240143

/-! ## A179772.P10348519136452657829

`∑[A179773(n)/A378660(a(n-1))]` with `a(0)=1`
-/

namespace A179772.P10348519136452657829
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (A179773 n : ℚ) / (A378660 (SequenceMachineLib.roundAway (f1 (n - 1))).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179772.P10348519136452657829

/-! ## A179772.P8742331983657057847

`∑[A179773(n+1)]+1-A179773(n+1)`
-/

namespace A179772.P8742331983657057847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A179773 (n + 1))

end

end A179772.P8742331983657057847

/-! ## A179772.P234312535569073466

`eq[1, A179771(1+n)]+1`
-/

namespace A179772.P234312535569073466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A179772.P234312535569073466

/-! ## A179772.P15284452071800317730

`record[(n+1)*A179771(n+1)]`
-/

namespace A179772.P15284452071800317730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A179771 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179772.P15284452071800317730

/-! ## A179772.P16850271792086972199

`lt[0, A179770(4*(n+1))]+1`
-/

namespace A179772.P16850271792086972199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (4 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A179772.P16850271792086972199

/-! ## A179772.P13015589901734509339

`eq[1, A179770(A008574(n))]`
-/

namespace A179772.P13015589901734509339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179772.P13015589901734509339

/-! ## A179772.P10890001995547131859

`filter[A069782(n+1), A179771(#)]`
-/

namespace A179772.P10890001995547131859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P10890001995547131859

/-! ## A179772.P5504221309416441358

`filter[A132999(n+1), A179771(#)]`
-/

namespace A179772.P5504221309416441358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P5504221309416441358

/-! ## A179772.P10192907598608196484

`filter[A296900(n+1), A179771(#)]`
-/

namespace A179772.P10192907598608196484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P10192907598608196484

/-! ## A179772.P8475550016544569282

`filter[A296903(n+1), A179771(#)]`
-/

namespace A179772.P8475550016544569282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P8475550016544569282

/-! ## A179772.P16968671523522873644

`filter[A305801(n+1), A179771(#)]`
-/

namespace A179772.P16968671523522873644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P16968671523522873644

/-! ## A179772.P2867891419345250631

`filter[A305810(n+1), A179771(#)]`
-/

namespace A179772.P2867891419345250631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P2867891419345250631

/-! ## A179772.P14214113902362487615

`filter[A305890(n+1), A179771(#)]`
-/

namespace A179772.P14214113902362487615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P14214113902362487615

/-! ## A179772.P17704631324689975824

`filter[A305900(n+1), A179771(#)]`
-/

namespace A179772.P17704631324689975824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P17704631324689975824

/-! ## A179772.P3922888018111449774

`filter[A305901(n+1), A179771(#)]`
-/

namespace A179772.P3922888018111449774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P3922888018111449774

/-! ## A179772.P16134330414051279488

`filter[A305902(n+1), A179771(#)]`
-/

namespace A179772.P16134330414051279488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179771 (f1 j).toNat = 1) n)

end

end A179772.P16134330414051279488

/-! ## A179772.P11433148337171358478

`record[A034887(n*A179771(A034887(n)))]`
-/

namespace A179772.P11433148337171358478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034887 ((n : ℤ) * A179771 (A034887 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179772.P11433148337171358478

/-! ## A179772.P6093272891652664080

`eq[n, A028310(n)*A179771(A028310(n))]`
-/

namespace A179772.P6093272891652664080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A179771 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179772.P6093272891652664080

/-!
# A179773: First differences of A179772.

The programs for A179773, there is no canonical definition to state claims against.
-/

/-! ## A179773.P11550949840617764843

`A179772(n+2)-A179772(n+1)`
-/

namespace A179773.P11550949840617764843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179772 (n + 2) - A179772 (n + 1)

end

end A179773.P11550949840617764843

/-! ## A179773.P524679314361086692

`Δ[A179772(1+n)]`
-/

namespace A179773.P524679314361086692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179772 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179773.P524679314361086692

/-! ## A179773.P10693084631127303024

`Δ[record[A179772(A154958(n))]]`
-/

namespace A179773.P10693084631127303024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179772 (A154958 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179773.P10693084631127303024

/-! ## A179773.P15002844756188426754

`Δ[A179772(A029579(2*n))%A017114(n)]`
-/

namespace A179773.P15002844756188426754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179772 (A029579 (2 * n)).toNat) (A017114 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179773.P15002844756188426754

/-! ## A179773.P18021793775941991615

`runs[∑[A179771(n+1)]]`
-/

namespace A179773.P18021793775941991615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A179773.P18021793775941991615

/-! ## A179773.P8927586603422398180

`Δ[eq[1, A179770(4*(n+1))]]`
-/

namespace A179773.P8927586603422398180
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (4 * (n + 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A179773.P8927586603422398180

/-!
# A179774: Position of zeros in A179771. Complement of A179772.

The programs for A179774, there is no canonical definition to state claims against.
-/

/-! ## A179774.P9951607429952221671

`eq[0, A179771(1+n)]+1`
-/

namespace A179774.P9951607429952221671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A179774.P9951607429952221671

/-! ## A179774.P448229781169388577

`lt[A179771(n+1), 1]+1`
-/

namespace A179774.P448229781169388577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A179774.P448229781169388577

/-! ## A179774.P9190030548255331909

`comp[A179772(1+n)-1]+1`
-/

namespace A179774.P9190030548255331909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179772 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A179774.P9190030548255331909

/-! ## A179774.P18182951175895280971

`eq[0, A179770(4*(n+1))]+1`
-/

namespace A179774.P18182951175895280971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (4 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A179774.P18182951175895280971

/-! ## A179774.P16109379151646588230

`eq[0, A179771(A028310(n))]`
-/

namespace A179774.P16109379151646588230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179774.P16109379151646588230

/-! ## A179774.P5594674345229748913

`A020725(eq[0, A179771(n+1)])`
-/

namespace A179774.P5594674345229748913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179774.P5594674345229748913

/-! ## A179774.P11466912175113714788

`A065475(eq[0, A179771(n+1)])`
-/

namespace A179774.P11466912175113714788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179774.P11466912175113714788

/-! ## A179774.P3350825576573569919

`eq[0, A179771(A233583(n+1))]`
-/

namespace A179774.P3350825576573569919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179774.P3350825576573569919

/-! ## A179774.P3557677482782678146

`eq[0, A179771(A000007(n)+n)]`
-/

namespace A179774.P3557677482782678146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179771 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179774.P3557677482782678146

/-! ## A179774.P433927314544881303

`eq[A000007(n), A179770(A008574(n))]`
-/

namespace A179774.P433927314544881303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A179774.P433927314544881303

/-! ## A179774.P2582561936015171950

`eq[A000038(n), A179770(A008574(n))]`
-/

namespace A179774.P2582561936015171950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A179774.P2582561936015171950

/-! ## A179774.P5340173508585242640

`eq[A130706(n), A179770(A008574(n))]`
-/

namespace A179774.P5340173508585242640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179770 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A179774.P5340173508585242640

/-!
# A179775: The fourth central column of triangle A122245, i.e., A179762(4), A179762(11), A179762(20), A179762(31), ...

The programs for A179775, there is no canonical definition to state claims against.
-/

/-! ## A179775.P7301498203669278754

`A179762(A028875(n+3))`
-/

namespace A179775.P7301498203669278754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179762 (A028875 (n + 3)).toNat

end

end A179775.P7301498203669278754

/-! ## A179775.P9009223561025132450

`A179762((n+3)²-5)`
-/

namespace A179775.P9009223561025132450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179762 ((n + 3) ^ 2 - 5)

end

end A179775.P9009223561025132450

/-! ## A179775.P9218865190209358623

`A179829((3+n)²-5)`
-/

namespace A179775.P9218865190209358623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179829 ((3 + n) ^ 2 - 5)

end

end A179775.P9218865190209358623

/-! ## A179775.P6587069722417351173

`A010054(gcd(A026812(n+1), A276084(3*n+4)))`
-/

namespace A179775.P6587069722417351173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (Int.gcd (A026812 (n + 1)) (A276084 (3 * n + 4)))

end

end A179775.P6587069722417351173

/-! ## A179775.P1223507059158164033

`A010815(A007814(n+1)*A207187(n+1))`
-/

namespace A179775.P1223507059158164033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A007814 (n + 1) * A207187 (n + 1)).toNat

end

end A179775.P1223507059158164033

/-! ## A179775.P8317268359515582165

`A051731(A007814(n+3)*A094564(n+1)+1)`
-/

namespace A179775.P8317268359515582165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (A007814 (n + 3) * A094564 (n + 1) + 1).toNat

end

end A179775.P8317268359515582165

/-!
# A179776: Quadrisection of the fourth central column of triangle A122245, a(n) = A179775((4*n)-2).

The programs for A179776, there is no canonical definition to state claims against.
-/

/-! ## A179776.P5441321128127452505

`A179775(4*(n+1)-2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A179776.P5441321128127452505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179775 (4 * (n + 1) - 2)

end

end A179776.P5441321128127452505

/-! ## A179776.P2585944092906256133

`Δ[fp[A179777(n+1)]]`
-/

namespace A179776.P2585944092906256133
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179777 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A179776.P2585944092906256133

/-! ## A179776.P6450540244776244421

`char[A179777(1+n)-1]`
-/

namespace A179776.P6450540244776244421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179777 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A179776.P6450540244776244421

/-! ## A179776.P8654440159279997078

`char[record[A179777(A154958(n))]-1]`
-/

namespace A179776.P8654440159279997078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179777 (A154958 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A179776.P8654440159279997078

/-! ## A179776.P3981409961643546411

`A000007(n)+char[∑[A179778(n+1)]]`
-/

namespace A179776.P3981409961643546411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179778 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A179776.P3981409961643546411

/-! ## A179776.P17933607029903474000

`A179762(A028875(4*(n+1)))`
-/

namespace A179776.P17933607029903474000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179762 (A028875 (4 * (n + 1))).toNat

end

end A179776.P17933607029903474000

/-!
# A179777: Position of ones in A179776.

The programs for A179777, there is no canonical definition to state claims against.
-/

/-! ## A179777.P6786840235400969210

`A179778(n)+a(n-1)` with `a(0)=1`
-/

namespace A179777.P6786840235400969210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A179778 n + a (n - 1)

end

end A179777.P6786840235400969210

/-! ## A179777.P6042545180895044902

`∑[A179778(round(sqrt(1+n²)))]`
-/

namespace A179777.P6042545180895044902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179778 (SequenceMachineLib.roundAway (Real.sqrt (1 + n ^ 2 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179777.P6042545180895044902

/-! ## A179777.P3906734447957467660

`∑[A179778(abs(1-n)+1)]-3`
-/

namespace A179777.P3906734447957467660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179778 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 3

end

end A179777.P3906734447957467660

/-! ## A179777.P440681360004869534

`∑[A179778(n)-A151909(a(n-1))]` with `a(0)=1`
-/

namespace A179777.P440681360004869534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A179778 n - A151909 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179777.P440681360004869534

/-! ## A179777.P9126838860521587509

`lt[0, A179776(n+1)]+1`
-/

namespace A179777.P9126838860521587509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A179777.P9126838860521587509

/-! ## A179777.P4858529052083907242

`eq[1, A179776(1+n)]+1`
-/

namespace A179777.P4858529052083907242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A179777.P4858529052083907242

/-! ## A179777.P7527088679076233252

`filter[A069782(n+1), A179776(#)]`
-/

namespace A179777.P7527088679076233252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P7527088679076233252

/-! ## A179777.P16324494758780873972

`filter[A212445(n+1), A179776(#)]`
-/

namespace A179777.P16324494758780873972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212445 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P16324494758780873972

/-! ## A179777.P10726219066066602203

`filter[A296900(n+1), A179776(#)]`
-/

namespace A179777.P10726219066066602203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P10726219066066602203

/-! ## A179777.P2217102519550417323

`filter[A296903(n+1), A179776(#)]`
-/

namespace A179777.P2217102519550417323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P2217102519550417323

/-! ## A179777.P6312771471559344638

`filter[A305801(n+1), A179776(#)]`
-/

namespace A179777.P6312771471559344638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P6312771471559344638

/-! ## A179777.P5492626717643936409

`filter[A305810(n+1), A179776(#)]`
-/

namespace A179777.P5492626717643936409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P5492626717643936409

/-! ## A179777.P4685183121581647325

`filter[A305890(n+1), A179776(#)]`
-/

namespace A179777.P4685183121581647325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P4685183121581647325

/-! ## A179777.P15254280145017846983

`filter[A305900(n+1), A179776(#)]`
-/

namespace A179777.P15254280145017846983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P15254280145017846983

/-! ## A179777.P10932778846566594997

`filter[A305901(n+1), A179776(#)]`
-/

namespace A179777.P10932778846566594997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P10932778846566594997

/-! ## A179777.P7804837930085017316

`filter[A305902(n+1), A179776(#)]`
-/

namespace A179777.P7804837930085017316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P7804837930085017316

/-! ## A179777.P5035902451504218

`filter[A305903(n+1), A179776(#)]`
-/

namespace A179777.P5035902451504218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179776 (f1 j).toNat = 1) n)

end

end A179777.P5035902451504218

/-! ## A179777.P11730466654142082888

`record[A000027(n+1)*A179776(n+1)]`
-/

namespace A179777.P11730466654142082888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A179776 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179777.P11730466654142082888

/-! ## A179777.P12369455432845016874

`eq[n, A028310(n)*A179776(A028310(n))]`
-/

namespace A179777.P12369455432845016874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A179776 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179777.P12369455432845016874

/-!
# A179778: First differences of A179777.

The programs for A179778, there is no canonical definition to state claims against.
-/

/-! ## A179778.P10563386593610164046

`A179777(n+2)-A179777(n+1)`
-/

namespace A179778.P10563386593610164046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179777 (n + 2) - A179777 (n + 1)

end

end A179778.P10563386593610164046

/-! ## A179778.P7907080037151805341

`Δ[A179777(1+n)]`
-/

namespace A179778.P7907080037151805341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179777 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179778.P7907080037151805341

/-! ## A179778.P9315659780820475037

`Δ[record[A179777(A154958(n))]]`
-/

namespace A179778.P9315659780820475037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179777 (A154958 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179778.P9315659780820475037

/-! ## A179778.P5995264771357950965

`runs[∑[A179776(n+1)]]`
-/

namespace A179778.P5995264771357950965
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A179778.P5995264771357950965

/-! ## A179778.P14583768772042345877

`Δ[record[A179777(A051340(n))]]`
-/

namespace A179778.P14583768772042345877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179777 (A051340 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179778.P14583768772042345877

/-!
# A179779: Position of zeros in A179776. Complement of A179777.

The programs for A179779, there is no canonical definition to state claims against.
-/

/-! ## A179779.P18314230137282909735

`eq[0, A179776(1+n)]+1`
-/

namespace A179779.P18314230137282909735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A179779.P18314230137282909735

/-! ## A179779.P9362107940607182475

`lt[A179776(n+1), 1]+1`
-/

namespace A179779.P9362107940607182475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A179779.P9362107940607182475

/-! ## A179779.P10508248472210946353

`comp[A179777(n+1)-1]+1`
-/

namespace A179779.P10508248472210946353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179777 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A179779.P10508248472210946353

/-! ## A179779.P1582280561807715544

`lt[A179776(n*a(a(n-1))), 1]` with `a(0)=1, a(1)=1`
-/

namespace A179779.P1582280561807715544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A179776 ((n : ℤ) * f1 (f1 (n - 1)).toNat).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A179779.P1582280561807715544

/-! ## A179779.P108326819458122008

`eq[0, A179776(A028310(n))]`
-/

namespace A179779.P108326819458122008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179779.P108326819458122008

/-! ## A179779.P13881027149047914956

`eq[0, A179775(A113127(n))]`
-/

namespace A179779.P13881027149047914956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179775 (A113127 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179779.P13881027149047914956

/-! ## A179779.P10769489273910700409

`A020725(eq[0, A179776(n+1)])`
-/

namespace A179779.P10769489273910700409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179779.P10769489273910700409

/-! ## A179779.P15238432129244483349

`A065475(eq[0, A179776(n+1)])`
-/

namespace A179779.P15238432129244483349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179779.P15238432129244483349

/-! ## A179779.P9302327091652707900

`eq[0, A179775(A111284(n+1))]`
-/

namespace A179779.P9302327091652707900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179775 (A111284 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179779.P9302327091652707900

/-! ## A179779.P17632279354702822875

`eq[0, A179776(A233583(n+1))]`
-/

namespace A179779.P17632279354702822875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179779.P17632279354702822875

/-! ## A179779.P13502827872290868223

`eq[0, A179776(A000007(n)+n)]`
-/

namespace A179779.P13502827872290868223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179776 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179779.P13502827872290868223

/-!
# A179780: Primes, q, such that for three consecutive primes, p, q & r, with p<q<r, neither (q - p)/(r - q) nor (r - q)/(q - p) is an integer.

The programs for A179780, there is no canonical definition to state claims against.
-/

/-! ## A179780.P12012595803252806432

`∩[A020633(n+1), A187884(n+1)]`
-/

namespace A179780.P12012595803252806432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187884 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179780.P12012595803252806432

/-! ## A179780.P9628296492684846480

`∩[A038948(n+1), A187884(n+1)]`
-/

namespace A179780.P9628296492684846480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187884 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179780.P9628296492684846480

/-! ## A179780.P11935569428890611519

`∩[A049483(n+1), A187884(n+1)]`
-/

namespace A179780.P11935569428890611519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049483 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187884 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179780.P11935569428890611519

/-! ## A179780.P13212980418744550003

`A007510(lt[A082722(n+1), A028887(n)])`
-/

namespace A179780.P13212980418744550003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028887 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007510 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A179780.P13212980418744550003

/-! ## A179780.P17632767146196010613

`A007510(lt[5, A383938(n)])`
-/

namespace A179780.P17632767146196010613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007510 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A179780.P17632767146196010613

/-!
# A179781: a(n) = AP(n) is the total number of aperiodic k-palindromes of n, 1 <= k <= n.

The programs for A179781, the canonical program `A179781.P16822267324910251204` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179781 has offset 1).

The definition of A179781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179781.P16822267324910251204

`∑{d}[n+1, A008683((n+1)/#)*2^floor(#/2)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A179781

/-- `∑{d}[n+1, A008683((n+1)/#)*2^floor(#/2)]` -/
def P16822267324910251204.Spec : Prop :=
  ∀ n, P16822267324910251204.a n = (A179781 (n + 1) : ℚ)

end A179781

/-! ## A179781.P966849526946660983

`A000046(n+1)-A308706(n+1)`
-/

namespace A179781.P966849526946660983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000046 (n + 1) - A308706 (n + 1)

end

end A179781.P966849526946660983

namespace A179781

/-- `A000046(n+1)-A308706(n+1)` -/
def P966849526946660983.Spec : Prop :=
  ∀ n, P966849526946660983.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P12720803721346919106

`2*A000046(n+1)-A000048(n+1)`
-/

namespace A179781.P12720803721346919106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000046 (n + 1) - A000048 (n + 1)

end

end A179781.P12720803721346919106

namespace A179781

/-- `2*A000046(n+1)-A000048(n+1)` -/
def P12720803721346919106.Spec : Prop :=
  ∀ n, P12720803721346919106.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P9640498778268757181

`A000048(n+1)-2*A308706(n+1)`
-/

namespace A179781.P9640498778268757181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 (n + 1) - 2 * A308706 (n + 1)

end

end A179781.P9640498778268757181

namespace A179781

/-- `A000048(n+1)-2*A308706(n+1)` -/
def P9640498778268757181.Spec : Prop :=
  ∀ n, P9640498778268757181.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P18118024565986006516

`A056493(n+1)-A056476(n+1)`
-/

namespace A179781.P18118024565986006516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056493 (n + 1) - A056476 (n + 1)

end

end A179781.P18118024565986006516

namespace A179781

/-- `A056493(n+1)-A056476(n+1)` -/
def P18118024565986006516.Spec : Prop :=
  ∀ n, P18118024565986006516.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P3575472668383678622

`abs(A056476(n+1)-A056498(n+1))`
-/

namespace A179781.P3575472668383678622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A056476 (n + 1) - A056498 (n + 1)|

end

end A179781.P3575472668383678622

namespace A179781

/-- `abs(A056476(n+1)-A056498(n+1))` -/
def P3575472668383678622.Spec : Prop :=
  ∀ n, P3575472668383678622.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P7948194753720838077

`A056493(n+1)-A056458(n+1)/2`
-/

namespace A179781.P7948194753720838077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056493 (n + 1) : ℚ) - (A056458 (n + 1) : ℚ) / 2

end

end A179781.P7948194753720838077

namespace A179781

/-- `A056493(n+1)-A056458(n+1)/2` -/
def P7948194753720838077.Spec : Prop :=
  ∀ n, P7948194753720838077.a n = (A179781 (n + 1) : ℚ)

end A179781

/-! ## A179781.P4372289502389249143

`A056476(n+1)+A056498(n+1)-A056463(n+1)`
-/

namespace A179781.P4372289502389249143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056476 (n + 1) + (A056498 (n + 1) - A056463 (n + 1))

end

end A179781.P4372289502389249143

namespace A179781

/-- `A056476(n+1)+A056498(n+1)-A056463(n+1)` -/
def P4372289502389249143.Spec : Prop :=
  ∀ n, P4372289502389249143.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P2837298057645986071

`A180249(n+1)-A180750(n+1)`
-/

namespace A179781.P2837298057645986071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180249 (n + 1) - A180750 (n + 1)

end

end A179781.P2837298057645986071

namespace A179781

/-- `A180249(n+1)-A180750(n+1)` -/
def P2837298057645986071.Spec : Prop :=
  ∀ n, P2837298057645986071.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P13720834055711064891

`A180322(n+1)-A181135(n+1)`
-/

namespace A179781.P13720834055711064891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180322 (n + 1) - A181135 (n + 1)

end

end A179781.P13720834055711064891

namespace A179781

/-- `A180322(n+1)-A181135(n+1)` -/
def P13720834055711064891.Spec : Prop :=
  ∀ n, P13720834055711064891.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P2498541312558895021

`A180322(n+1)+A057428(n)*A181135(n+1)`
-/

namespace A179781.P2498541312558895021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180322 (n + 1) + A057428 n * A181135 (n + 1)

end

end A179781.P2498541312558895021

namespace A179781

/-- `A180322(n+1)+A057428(n)*A181135(n+1)` -/
def P2498541312558895021.Spec : Prop :=
  ∀ n, P2498541312558895021.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P11491538828492985600

`A051159(n)+A180322(n+1)%(A181135(n+1)+A051159(n))`
-/

namespace A179781.P11491538828492985600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051159 n + Int.tmod (A180322 (n + 1)) (A181135 (n + 1) + A051159 n)

end

end A179781.P11491538828492985600

namespace A179781

/-- `A051159(n)+A180322(n+1)%(A181135(n+1)+A051159(n))` -/
def P11491538828492985600.Spec : Prop :=
  ∀ n, P11491538828492985600.a n = A179781 (n + 1)

end A179781

/-! ## A179781.P5041952720726619581

`A000046(n+1)+A056366(n+1)-A056303(n+1)`
-/

namespace A179781.P5041952720726619581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000046 (n + 1) + (A056366 (n + 1) - A056303 (n + 1))

end

end A179781.P5041952720726619581

namespace A179781

/-- `A000046(n+1)+A056366(n+1)-A056303(n+1)` -/
def P5041952720726619581.Spec : Prop :=
  ∀ n, P5041952720726619581.a n = A179781 (n + 1)

end A179781

/-!
# A179783: a(n) = 2*n*(n+1)*(n+2)/3 + (-1)^n.

The programs for A179783, the canonical program `A179783.P10045782264614118652` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179783 has offset 0).

The definition of A179783 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A179783.anchor (n : ℕ) : (A179783 n : ℚ) = (2 * n * (n + 1) * (n + 2) : ℚ) / 3 + ((-1) ^ n : ℚ)` in `Proof.A179.A179783`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179783.P1534892103655454442

`ogf((1+10x^2-4x^3+x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A179783.P1534892103655454442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 10, -4, 1] [1, -3, 2, 2, -3, 1] n

end

end A179783.P1534892103655454442

namespace A179783

/-- `ogf((1+10x^2-4x^3+x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P1534892103655454442.Spec : Prop :=
  ∀ n, P1534892103655454442.a n = A179783 n

end A179783

/-! ## A179783.P11938946222800042048

`2/3*n*(n+1)*(n+2)+(-1)^n`
-/

namespace A179783.P11938946222800042048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (n : ℚ) * (n + 1 : ℚ) * (n + 2 : ℚ) + ((-1) ^ n : ℚ)

end

end A179783.P11938946222800042048

namespace A179783

/-- `2/3*n*(n+1)*(n+2)+(-1)^n` -/
def P11938946222800042048.Spec : Prop :=
  ∀ n, P11938946222800042048.a n = (A179783 n : ℚ)

end A179783

/-! ## A179783.P10045782264614118652

`2*n*(n+1)*(n+2)/3+(-1)^n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179783

/-- `2*n*(n+1)*(n+2)/3+(-1)^n` -/
def P10045782264614118652.Spec : Prop :=
  ∀ n, P10045782264614118652.a n = (A179783 n : ℚ)

end A179783

/-! ## A179783.P1683210669659897335

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=1, a(1)=3, a(2)=17, a(3)=39, a(4)=81`
-/

namespace A179783.P1683210669659897335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 17, 39, 81] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A179783.P1683210669659897335

namespace A179783

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P1683210669659897335.Spec : Prop :=
  ∀ n, P1683210669659897335.a n = A179783 n

end A179783

/-! ## A179783.P691612976300770501

`(2*n)²+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A179783.P691612976300770501
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  (2 * n) ^ 2 + a (n - 2)

end

end A179783.P691612976300770501

namespace A179783

/-- `(2*n)²+a(n-2)` -/
def P691612976300770501.Spec : Prop :=
  ∀ n, (P691612976300770501.a n : ℤ) = A179783 n

end A179783

/-! ## A179783.P9759960451437247860

`record[(-1)^n+4*C(n, 3)]`
-/

namespace A179783.P9759960451437247860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n + (4 * Nat.choose n 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179783.P9759960451437247860

namespace A179783

/-- `record[(-1)^n+4*C(n, 3)]` -/
def P9759960451437247860.Spec : Prop :=
  ∀ n, P9759960451437247860.a n = A179783 n

end A179783

/-! ## A179783.P7333585912210522461

`∑[(2*n)²-a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A179783.P7333585912210522461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ((2 * n) ^ 2 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179783.P7333585912210522461

namespace A179783

/-- `∑[(2*n)²-a(n-1)]` -/
def P7333585912210522461.Spec : Prop :=
  ∀ n, P7333585912210522461.a n = A179783 n

end A179783

/-! ## A179783.P6160660495518456039

`Δ[a(n-2)+C(2*n, 3)]` with `a(0)=1, a(1)=2`
-/

namespace A179783.P6160660495518456039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 2) + Nat.choose (2 * n) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A179783.P6160660495518456039

namespace A179783

/-- `Δ[a(n-2)+C(2*n, 3)]` -/
def P6160660495518456039.Spec : Prop :=
  ∀ n, P6160660495518456039.a n = A179783 n

end A179783

/-! ## A179783.P13119331713573174733

`floor(a(n-2)+4*n*n)` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A179783.P13119331713573174733
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + 4 * n * n

end

end A179783.P13119331713573174733

namespace A179783

/-- `floor(a(n-2)+4*n*n)` -/
def P13119331713573174733.Spec : Prop :=
  ∀ n, (P13119331713573174733.a n : ℤ) = A179783 n

end A179783

/-! ## A179783.P2559707433356842381

`4*(a(n-2)/4+n*n)` with `a(0)=1, a(1)=3`
-/

namespace A179783.P2559707433356842381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 * (a (n - 2) / 4 + (n * n : ℚ))

end

end A179783.P2559707433356842381

namespace A179783

/-- `4*(a(n-2)/4+n*n)` -/
def P2559707433356842381.Spec : Prop :=
  ∀ n, P2559707433356842381.a n = (A179783 n : ℚ)

end A179783

/-! ## A179783.P12797398192320073853

`a(n-2)%a(n-1)+4*n*n` with `a(0)=1, a(1)=3`
-/

namespace A179783.P12797398192320073853
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) % a (n - 1) + 4 * n * n

end

end A179783.P12797398192320073853

namespace A179783

/-- `a(n-2)%a(n-1)+4*n*n` -/
def P12797398192320073853.Spec : Prop :=
  ∀ n, (P12797398192320073853.a n : ℤ) = A179783 n

end A179783

/-! ## A179783.P3894420305627933496

`∑[A280560(n)+∑[4*n]]`
-/

namespace A179783.P3894420305627933496
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179783.P3894420305627933496

namespace A179783

/-- `∑[A280560(n)+∑[4*n]]` -/
def P3894420305627933496.Spec : Prop :=
  ∀ n, P3894420305627933496.a n = A179783 n

end A179783

/-! ## A179783.P17519778860620070576

`∑[A142463(n)+Δ[A014681(n)]]`
-/

namespace A179783.P17519778860620070576
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142463 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179783.P17519778860620070576

namespace A179783

/-- `∑[A142463(n)+Δ[A014681(n)]]` -/
def P17519778860620070576.Spec : Prop :=
  ∀ n, P17519778860620070576.a n = A179783 n

end A179783

/-! ## A179783.P2103899845730941536

`abs(∑[A046092(n)]*A056594(2*(n+1))-1)`
-/

namespace A179783.P2103899845730941536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(∑ j ∈ Finset.range (n + 1), f1 j) * A056594 (2 * (n + 1)) - 1|

end

end A179783.P2103899845730941536

namespace A179783

/-- `abs(∑[A046092(n)]*A056594(2*(n+1))-1)` -/
def P2103899845730941536.Spec : Prop :=
  ∀ n, P2103899845730941536.a n = A179783 n

end A179783

/-! ## A179783.P15255601796045910061

`∑[A063210(∑[A168277(n+1)])]`
-/

namespace A179783.P15255601796045910061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168277 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063210 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179783.P15255601796045910061

namespace A179783

/-- `∑[A063210(∑[A168277(n+1)])]` -/
def P15255601796045910061.Spec : Prop :=
  ∀ n, P15255601796045910061.a n = A179783 n

end A179783

/-! ## A179783.P10968599186584167626

`∑[A063210(∑[A063210(n+1)]-n)]`
-/

namespace A179783.P10968599186584167626
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063210 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063210 (∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179783.P10968599186584167626

namespace A179783

/-- `∑[A063210(∑[A063210(n+1)]-n)]` -/
def P10968599186584167626.Spec : Prop :=
  ∀ n, P10968599186584167626.a n = A179783 n

end A179783

/-!
# A179785: Values x for records of minima of the positive distance d between the seventh power of a positive integer x and the square of an integer y such that d = x^7 - y^2 (x <> k^2 and y <> k^7).

The programs for A179785, there is no canonical definition to state claims against.
-/

/-! ## A179785.P4268243439445877728

`ceil(root(A179786(n+1), 7)²)`
-/

namespace A179785.P4268243439445877728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A179786 (n + 1) : ℝ) ^ (1 / (7 : ℝ))) ^ 2⌉

end

end A179785.P4268243439445877728

/-!
# A179786: Values y for records of the minima of the positive distance d between the seventh power of a positive integer x and the square of an integer y such that d = x^7 - y^2 (x <> k^2 and y <> k^7).

The programs for A179786, there is no canonical definition to state claims against.
-/

/-! ## A179786.P11097403599760324935

`floor(sqrt(A179785(n+1))^7)`
-/

namespace A179786.P11097403599760324935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (A179785 (n + 1) : ℝ) ^ 7⌋

end

end A179786.P11097403599760324935

/-! ## A179786.P13344329746808253504

`A155014(A179785(n+1))`
-/

namespace A179786.P13344329746808253504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155014 (A179785 (n + 1)).toNat

end

end A179786.P13344329746808253504

/-!
# A179787: Let the operation <+> be defined by x<+>y = A038502(x+y). a(n) is the period in the track of the iterated application x<+>(x<+>...(x<+>1)) for x = A001651(n-1).

The programs for A179787, there is no canonical definition to state claims against.
-/

/-! ## A179787.P2803465157231064579

`A158379(comp[3*n])`
-/

namespace A179787.P2803465157231064579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158379 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A179787.P2803465157231064579

/-! ## A179787.P15191339853364543279

`Δ[A158379(A001651(n))+a(n-1)]` with `a(0)=1`
-/

namespace A179787.P15191339853364543279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A158379 (A001651 n).toNat + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179787.P15191339853364543279

/-!
# A179789: Sum of the differences between the first prime and the next, inside in the first jump in a Sieve of Eratosthenes table.

The programs for A179789, there is no canonical definition to state claims against.
-/

/-! ## A179789.P11947671418577124262

`A290288(A000040(1+n))/2`
-/

namespace A179789.P11947671418577124262
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290288 (A000040 (1 + n)).toNat : ℚ) / 2

end

end A179789.P11947671418577124262

/-! ## A179789.P2403919444163081966

`A294022(A100484(1+n))/2`
-/

namespace A179789.P2403919444163081966
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294022 (A100484 (1 + n)).toNat : ℚ) / 2

end

end A179789.P2403919444163081966

/-! ## A179789.P9593010164592489227

`A294022(A001747(2+n))/2`
-/

namespace A179789.P9593010164592489227
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294022 (A001747 (2 + n)).toNat : ℚ) / 2

end

end A179789.P9593010164592489227

/-! ## A179789.P6885511658618350109

`A294022(2*p?[A143051(n)])/2`
-/

namespace A179789.P6885511658618350109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143051 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294022 (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2

end

end A179789.P6885511658618350109

/-! ## A179789.P6736463798998059989

`A294022(2*A000040(n+1))/2`
-/

namespace A179789.P6736463798998059989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294022 (2 * A000040 (n + 1)).toNat : ℚ) / 2

end

end A179789.P6736463798998059989

/-! ## A179789.P11114881297721044776

`A065033(A294022(A100484(n+1)))`
-/

namespace A179789.P11114881297721044776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A294022 (A100484 (n + 1)).toNat).toNat

end

end A179789.P11114881297721044776

/-!
# A179790: Records for minima of the positive distance d between the ninth power of a positive integer x and the square of an integer y such that d = x^9 - y^2 (x <> k^2 and y <> k^9).

The programs for A179790, there is no canonical definition to state claims against.
-/

/-! ## A179790.P394651848710744138

`A154333(A240859(n+2))`
-/

namespace A179790.P394651848710744138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154333 (A240859 (n + 2)).toNat

end

end A179790.P394651848710744138

/-!
# A179791: Values x for records of the minima of the positive distance d between the ninth power of a positive integer x and the square of an integer y such that d = x^9 - y^2 (x <> k^2 and y <> k^9).

The programs for A179791, there is no canonical definition to state claims against.
-/

/-! ## A179791.P9451799126846596499

`round(root(A179792(n+1), 9)²)`
-/

namespace A179791.P9451799126846596499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A179792 (n + 1) : ℝ) ^ (1 / (9 : ℝ))) ^ 2)

end

end A179791.P9451799126846596499

/-!
# A179792: Values y for records of the minima of the positive distance d between the ninth power of a positive integer x and the square of an integer y such that d = x^9 - y^2 (x <> k^2 and y <> k^9).

The programs for A179792, there is no canonical definition to state claims against.
-/

/-! ## A179792.P7742948875595414915

`A238170(A179791(n+1))`
-/

namespace A179792.P7742948875595414915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238170 (A179791 (n + 1)).toNat

end

end A179792.P7742948875595414915

/-! ## A179792.P8547925284266609960

`A000093(A179791(n+1)^3)`
-/

namespace A179792.P8547925284266609960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000093 (A179791 (n + 1) ^ 3).toNat

end

end A179792.P8547925284266609960

/-!
# A179794: Values x for records of the minima of the positive distance d between the eleventh power of a positive integer x and the square of an integer y such that d = x^11 - y^2 (x <> k^2 and y <> k^11).

The programs for A179794, there is no canonical definition to state claims against.
-/

/-! ## A179794.P5884715805585846914

`lt[A277162(n), A277158(A277121(2*(n+1)))]`
-/

namespace A179794.P5884715805585846914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277162 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277158 (A277121 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A179794.P5884715805585846914

/-!
# A179795: Values y for records of the minima of the positive distance d between the eleventh power of a positive integer x and the square of an integer y such that d = x^11 - y^2 (x <> k^2 and y <> k^11).

The programs for A179795, there is no canonical definition to state claims against.
-/

/-! ## A179795.P6295204601966604748

`A155015(A179794(n+1))`
-/

namespace A179795.P6295204601966604748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155015 (A179794 (n + 1)).toNat

end

end A179795.P6295204601966604748

/-! ## A179795.P16988012465095993359

`floor(A003313(A028988(n+3))^(11/2))`
-/

namespace A179795.P16988012465095993359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A003313 (A028988 (n + 3)).toNat : ℝ) ^ ((11 : ℚ) / 2 : ℝ)⌋

end

end A179795.P16988012465095993359

/-!
# A179796: Numbers of the form abc + abd + acd + bcd, with 0 < a < b < c < d.

The programs for A179796, there is no canonical definition to state claims against.
-/

/-! ## A179796.P2512820920842203138

`comp[∪[A179797(1+n), n²]]`
-/

namespace A179796.P2512820920842203138
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P2512820920842203138

/-! ## A179796.P17224458357725506254

`comp[∪[A000290(n), A179797(n+1)]]`
-/

namespace A179796.P17224458357725506254
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P17224458357725506254

/-! ## A179796.P2508779726929435472

`comp[∪[A001654(n), A179797(n+1)]]`
-/

namespace A179796.P2508779726929435472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P2508779726929435472

/-! ## A179796.P7910602103360164195

`comp[∪[A002278(n), A179797(n+1)]]`
-/

namespace A179796.P7910602103360164195
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002278 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P7910602103360164195

/-! ## A179796.P10971948239635156590

`comp[∪[A004254(n), A179797(n+1)]]`
-/

namespace A179796.P10971948239635156590
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P10971948239635156590

/-! ## A179796.P12869636655510485732

`comp[∪[A005320(n), A179797(n+1)]]`
-/

namespace A179796.P12869636655510485732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005320 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P12869636655510485732

/-! ## A179796.P1297053698367875529

`comp[∪[A037205(n), A179797(n+1)]]`
-/

namespace A179796.P1297053698367875529
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037205 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P1297053698367875529

/-! ## A179796.P13069063556122165692

`comp[∪[A194275(n), A179797(n+1)]]`
-/

namespace A179796.P13069063556122165692
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194275 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P13069063556122165692

/-! ## A179796.P3238359176851858075

`comp[∪[A195024(n), A179797(n+1)]]`
-/

namespace A179796.P3238359176851858075
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195024 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P3238359176851858075

/-! ## A179796.P9167561594915121617

`comp[∪[A204094(n), A179797(n+1)]]`
-/

namespace A179796.P9167561594915121617
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204094 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179797 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A179796.P9167561594915121617

/-!
# A179797: Numbers not of the form abc + abd + acd + bcd, with 0 < a < b < c < d.

The programs for A179797, there is no canonical definition to state claims against.
-/

/-! ## A179797.P16603583744734259937

`comp[A241089(A024629(n))]`
-/

namespace A179797.P16603583744734259937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241089 (A024629 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A179797.P16603583744734259937

/-! ## A179797.P983076911726915769

`comp[ceil(((A184907(2*n+1)+10)*A373493(n+1))²/2)]`
-/

namespace A179797.P983076911726915769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((A184907 (2 * n + 1) + 10) * A373493 (n + 1)) ^ 2 : ℚ) / 2⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A179797.P983076911726915769

/-! ## A179797.P9360889420145817139

`lt[A255350(A351995(n)), A351997(n+1)]`
-/

namespace A179797.P9360889420145817139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255350 (A351995 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351997 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A179797.P9360889420145817139

/-! ## A179797.P14692702255833237958

`record[A063882(n+1)-A349797(A205400(n+1))]`
-/

namespace A179797.P14692702255833237958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063882 (n + 1) - A349797 (A205400 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179797.P14692702255833237958

/-! ## A179797.P9207834158575988882

`A297046(A340641(n+1))+A297046(n+1)+n+1`
-/

namespace A179797.P9207834158575988882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297046 (A340641 (n + 1)).toNat + A297046 (n + 1) + (n + 1 : ℤ)

end

end A179797.P9207834158575988882

/-! ## A179797.P16384427484290584986

`n+1+A297046(A175968(n+2)+1)+A297046(n+1)`
-/

namespace A179797.P16384427484290584986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A297046 (A175968 (n + 2) + 1).toNat + A297046 (n + 1))

end

end A179797.P16384427484290584986

/-! ## A179797.P2542177708640677859

`floor(∑[sqrt(A240228(n+3))])`
-/

namespace A179797.P2542177708640677859
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A240228 (n + 3) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A179797.P2542177708640677859

/-! ## A179797.P12600758681408038188

`comp[A304818(A062513(3*(n+1))²)]`
-/

namespace A179797.P12600758681408038188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304818 (A062513 (3 * (n + 1)) ^ 2).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A179797.P12600758681408038188

/-! ## A179797.P13989428600247917596

`record[and(n+1, A085393(A340666(n)+1)+n+1)]`
-/

namespace A179797.P13989428600247917596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A085393 (A340666 n + 1).toNat + (n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179797.P13989428600247917596

/-! ## A179797.P6170401846059500401

`lt[A062685(A194959(n+1)), A194981(n+1)]`
-/

namespace A179797.P6170401846059500401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062685 (A194959 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194981 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A179797.P6170401846059500401

/-!
# A179799: Values x for records of minima of the positive distance d between an 11th power of a positive integer x and a square of an integer y such that d = x^13 - y^2 (x<>k^2 and y<>k^13).

The programs for A179799, there is no canonical definition to state claims against.
-/

/-! ## A179799.P9793569234733687582

`ceil(root(A179800(n+1), 13)²)`
-/

namespace A179799.P9793569234733687582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A179800 (n + 1) : ℝ) ^ (1 / (13 : ℝ))) ^ 2⌉

end

end A179799.P9793569234733687582

