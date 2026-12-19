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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A025400: Numbers that are the sum of 3 distinct positive cubes in exactly 2 ways.

The programs for A025400, there is no canonical definition to state claims against.
-/

/-! ## A025400.P11006488301667362654

`A024974(A160547(n+1))%A173095(A046854(n))`
-/

namespace A025400.P11006488301667362654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024974 (A160547 (n + 1)).toNat) (A173095 (A046854 n).toNat)

end

end A025400.P11006488301667362654

/-! ## A025400.P3792857704195871631

`A024974(A160547(n+1))+A000007(A059867(n+1))`
-/

namespace A025400.P3792857704195871631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024974 (A160547 (n + 1)).toNat + A000007 (A059867 (n + 1)).toNat

end

end A025400.P3792857704195871631

/-! ## A025400.P14416920752731342461

`A024974(A160547(n+1))+A000007(A097755(n+1))`
-/

namespace A025400.P14416920752731342461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024974 (A160547 (n + 1)).toNat + A000007 (A097755 (n + 1)).toNat

end

end A025400.P14416920752731342461

/-! ## A025400.P3787114865958124943

`A024974(A160547(n+1))*A035316(A107805(n+1))`
-/

namespace A025400.P3787114865958124943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024974 (A160547 (n + 1)).toNat * A035316 (A107805 (n + 1)).toNat

end

end A025400.P3787114865958124943

/-! ## A025400.P174783518158083504

`A024974(A160547(n+1))-A057428(A099597(n))-1`
-/

namespace A025400.P174783518158083504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024974 (A160547 (n + 1)).toNat - A057428 (A099597 n).toNat - 1

end

end A025400.P174783518158083504

/-! ## A025400.P7649882642207338321

`A024974(A160547(n+1))*A057427(A208340(n+1))`
-/

namespace A025400.P7649882642207338321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024974 (A160547 (n + 1)).toNat * A057427 (A208340 (n + 1)).toNat

end

end A025400.P7649882642207338321

/-! ## A025400.P12849909656366359250

`A055672(A067725(n))+A024974(A160547(n+1))`
-/

namespace A025400.P12849909656366359250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055672 (A067725 n).toNat + A024974 (A160547 (n + 1)).toNat

end

end A025400.P12849909656366359250

/-!
# A025401: Numbers that are the sum of 3 distinct positive cubes in exactly 3 ways.

The programs for A025401, there is no canonical definition to state claims against.
-/

/-! ## A025401.P5192738081787735450

`A025402(record[A297115(n+1)])`
-/

namespace A025401.P5192738081787735450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297115 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025402 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A025401.P5192738081787735450

/-! ## A025401.P3318450191984026836

`A025398(lt[A074047(n+1), A038041(3*n+1)])`
-/

namespace A025401.P3318450191984026836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074047 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038041 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025398 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A025401.P3318450191984026836

/-!
# A025402: Numbers that are the sum of 3 distinct positive cubes in 3 or more ways.

The programs for A025402, there is no canonical definition to state claims against.
-/

/-! ## A025402.P9569887646186302551

`A025398(∑{e}[A128029(n+1), A269804(n+1)-#])`
-/

namespace A025402.P9569887646186302551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128029 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025398 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, (A269804 (n + 1) - (Nat.factorization (f1 n).natAbs p : ℤ))).toNat

end

end A025402.P9569887646186302551

/-!
# A025403: Numbers that are the sum of 4 positive cubes in exactly 1 way.

The programs for A025403, there is no canonical definition to state claims against.
-/

/-! ## A025403.P9095325862037069114

`eq[1, A025457(n)]`
-/

namespace A025403.P9095325862037069114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025457 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A025403.P9095325862037069114

/-! ## A025403.P13360757279229848997

`eq[A025447(n)+1, A025448(n)]`
-/

namespace A025403.P13360757279229848997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025447 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A025403.P13360757279229848997

/-! ## A025403.P17790538571064619325

`eq[1, A025448(n)-(A025456(n)+A025446(n))]`
-/

namespace A025403.P17790538571064619325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n - (A025456 n + A025446 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A025403.P17790538571064619325

/-! ## A025403.P1056642546288080101

`record[A003327(n+1)/A025457(A003327(n+1))]`
-/

namespace A025403.P1056642546288080101
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003327 (n + 1) : ℚ) / (A025457 (A003327 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025403.P1056642546288080101

/-! ## A025403.P14524194164379809333

`lt[2, -A053254(A025457(n)+2*n)]`
-/

namespace A025403.P14524194164379809333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A053254 (A025457 n + (2 * n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A025403.P14524194164379809333

/-! ## A025403.P5633352697229616085

`eq[1, A320841(A238531(n)+2+n)]`
-/

namespace A025403.P5633352697229616085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A238531 n + 2 + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A025403.P5633352697229616085

/-! ## A025403.P17642112953665553472

`eq[ceil(3/(n+1)), A320841(A145018(n+1))]`
-/

namespace A025403.P17642112953665553472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 / (n + 1 : ℚ)⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A145018 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A025403.P17642112953665553472

/-!
# A025404: Numbers that are the sum of 4 positive cubes in exactly 2 ways.

The programs for A025404, there is no canonical definition to state claims against.
-/

/-! ## A025404.P2003313100219553686

`eq[2, A025457(n)]`
-/

namespace A025404.P2003313100219553686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025457 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A025404.P2003313100219553686

/-!
# A025405: Numbers that are the sum of 4 positive cubes in exactly 3 ways.

The programs for A025405, there is no canonical definition to state claims against.
-/

/-! ## A025405.P2200305053816100100

`A025407(A102799(n+1)^A274013(n+3))`
-/

namespace A025405.P2200305053816100100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025407 (SequenceMachineLib.roundAway ((A102799 (n + 1) : ℚ) ^ (A274013 (n + 3) : ℤ))).toNat

end

end A025405.P2200305053816100100

/-!
# A025406: Numbers that are the sum of 4 positive cubes in 2 or more ways.

The programs for A025406, there is no canonical definition to state claims against.
-/

/-! ## A025406.P8256003048614131380

`∪[A025404(1+n), A025407(n+1)]`
-/

namespace A025406.P8256003048614131380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025404 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025406.P8256003048614131380

/-! ## A025406.P15590995772583480158

`lt[1, A025457(n)]`
-/

namespace A025406.P15590995772583480158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025457 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A025406.P15590995772583480158

/-!
# A025407: Numbers that are the sum of 4 positive cubes in 3 or more ways.

The programs for A025407, there is no canonical definition to state claims against.
-/

/-! ## A025407.P4515408554205849336

`∪[A025405(1+n), A343971(n+1)]`
-/

namespace A025407.P4515408554205849336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025405 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343971 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025407.P4515408554205849336

/-! ## A025407.P2857855223523949963

`A025405(A292125(n+1))`
-/

namespace A025407.P2857855223523949963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025405 (A292125 (n + 1)).toNat

end

end A025407.P2857855223523949963

/-!
# A025409: Numbers that are the sum of 4 distinct positive cubes in exactly 2 ways.

The programs for A025409, there is no canonical definition to state claims against.
-/

/-! ## A025409.P5272101785466583944

`A025412(∑[A115583(A123519(n))])`
-/

namespace A025409.P5272101785466583944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115583 (A123519 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025412 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A025409.P5272101785466583944

/-! ## A025409.P3449459754958112062

`record[A025412(n+1)/A115583(A123519(n))]`
-/

namespace A025409.P3449459754958112062
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025412 (n + 1) : ℚ) / (A115583 (A123519 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025409.P3449459754958112062

/-! ## A025409.P5886449177662144051

`A025412(∑[A088806(n+1)!])`
-/

namespace A025409.P5886449177662144051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A088806 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025412 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025409.P5886449177662144051

/-! ## A025409.P4780942807503960883

`A218876(A077643(n))+A025412(n+1)`
-/

namespace A025409.P4780942807503960883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218876 (A077643 n).toNat + A025412 (n + 1)

end

end A025409.P4780942807503960883

/-!
# A025410: Numbers that are the sum of 4 distinct positive cubes in exactly 3 ways.

The programs for A025410, there is no canonical definition to state claims against.
-/

/-! ## A025410.P11003020198743541629

`A025413(∑[A304327(A022325(n))])`
-/

namespace A025410.P11003020198743541629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304327 (A022325 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025413 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A025410.P11003020198743541629

/-! ## A025410.P15679140665366557888

`record[A025413(n+1)/A304327(A022325(n))]`
-/

namespace A025410.P15679140665366557888
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025413 (n + 1) : ℚ) / (A304327 (A022325 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025410.P15679140665366557888

/-! ## A025410.P14450013676845087463

`A025413(A077168(n))`
-/

namespace A025410.P14450013676845087463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025413 (A077168 n).toNat

end

end A025410.P14450013676845087463

/-!
# A025411: Numbers that are the sum of 4 distinct positive cubes.

The programs for A025411, there is no canonical definition to state claims against.
-/

/-! ## A025411.P1128375516201377911

`∪[A025408(n+1), A025412(n+1)]`
-/

namespace A025411.P1128375516201377911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025408 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025412 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025411.P1128375516201377911

/-!
# A025412: Numbers that are the sum of 4 distinct positive cubes in 2 or more ways.

The programs for A025412, there is no canonical definition to state claims against.
-/

/-! ## A025412.P10364751212512171978

`∪[A025409(n+1), A025413(n+1)]`
-/

namespace A025412.P10364751212512171978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025409 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025413 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025412.P10364751212512171978

/-!
# A025414: a(n) is the smallest number that is the sum of 3 nonzero squares in exactly n ways.

The programs for A025414, there is no canonical definition to state claims against.
-/

/-! ## A025414.P6711610748846557681

`A334274(A320891(2*n+1))-A379786(n)`
-/

namespace A025414.P6711610748846557681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334274 (A320891 (2 * n + 1)).toNat - A379786 n

end

end A025414.P6711610748846557681

/-!
# A025416: Least sum of 4 nonzero squares in exactly n ways.

The programs for A025416, there is no canonical definition to state claims against.
-/

/-! ## A025416.P4128807401567445254

`fo[A025428(n)]`
-/

namespace A025416.P4128807401567445254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A025416.P4128807401567445254

/-!
# A025417: Least sum of 4 distinct nonzero squares in exactly n ways.

The programs for A025417, there is no canonical definition to state claims against.
-/

/-! ## A025417.P11738078844660706469

`fo[A025443(n)-1]`
-/

namespace A025417.P11738078844660706469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025443 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A025417.P11738078844660706469

/-!
# A025422: Number of partitions of n into 7 squares.

The programs for A025422, there is no canonical definition to state claims against.
-/

/-! ## A025422.P17096790334804379742

`A025431(n)+A000177(n)`
-/

namespace A025422.P17096790334804379742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025431 n + A000177 n

end

end A025422.P17096790334804379742

/-! ## A025422.P8316992181971330173

`A025423(n)-A025432(n)`
-/

namespace A025422.P8316992181971330173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025423 n - A025432 n

end

end A025422.P8316992181971330173

/-! ## A025422.P6642069585397866511

`A000174(n)+A025431(n)+A025430(n)`
-/

namespace A025422.P6642069585397866511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000174 n + (A025431 n + A025430 n)

end

end A025422.P6642069585397866511

/-! ## A025422.P16324968640362967739

`A025424(n)-(A025433(n)+A025432(n))`
-/

namespace A025422.P16324968640362967739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025424 n - (A025433 n + A025432 n)

end

end A025422.P16324968640362967739

/-! ## A025422.P11381509415641726644

`A025431(A028310(n))-A001489(A000177(n))`
-/

namespace A025422.P11381509415641726644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025431 (A028310 n).toNat - A001489 (A000177 n).toNat

end

end A025422.P11381509415641726644

/-! ## A025422.P3981335524591533619

`A025423(n)-A243148(∑[A160755(n+1)])`
-/

namespace A025422.P3981335524591533619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160755 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025423 n - A243148 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A025422.P3981335524591533619

/-!
# A025423: Number of partitions of n into 8 squares.

The programs for A025423, there is no canonical definition to state claims against.
-/

/-! ## A025423.P16567359407796937550

`A025432(n)+A025422(n)`
-/

namespace A025423.P16567359407796937550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025432 n + A025422 n

end

end A025423.P16567359407796937550

/-! ## A025423.P10951914612034513482

`A025424(n)-A025433(n)`
-/

namespace A025423.P10951914612034513482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025424 n - A025433 n

end

end A025423.P10951914612034513482

/-! ## A025423.P7129123838413713459

`A000177(n)+A025432(n)+A025431(n)`
-/

namespace A025423.P7129123838413713459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000177 n + (A025432 n + A025431 n)

end

end A025423.P7129123838413713459

/-! ## A025423.P8102613829850238918

`A025425(n)-(A025434(n)+A025433(n))`
-/

namespace A025423.P8102613829850238918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025425 n - (A025434 n + A025433 n)

end

end A025423.P8102613829850238918

/-! ## A025423.P12255905677609069315

`A025432(A028310(n))-A001489(A025422(n))`
-/

namespace A025423.P12255905677609069315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025432 (A028310 n).toNat - A001489 (A025422 n).toNat

end

end A025423.P12255905677609069315

/-! ## A025423.P13476741434609001979

`A243148(∑[A160755(n+1)])+A025422(n)`
-/

namespace A025423.P13476741434609001979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160755 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A025422 n

end

end A025423.P13476741434609001979

/-!
# A025424: Number of partitions of n into 9 squares.

The programs for A025424, there is no canonical definition to state claims against.
-/

/-! ## A025424.P11506502084646372085

`A025433(n)+A025423(n)`
-/

namespace A025424.P11506502084646372085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025433 n + A025423 n

end

end A025424.P11506502084646372085

/-! ## A025424.P6897200318418614275

`A025425(n)-A025434(n)`
-/

namespace A025424.P6897200318418614275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025425 n - A025434 n

end

end A025424.P6897200318418614275

/-! ## A025424.P4022872677651145107

`A025422(n)+A025433(n)+A025432(n)`
-/

namespace A025424.P4022872677651145107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n + (A025433 n + A025432 n)

end

end A025424.P4022872677651145107

/-! ## A025424.P5336369989455335288

`A025433(A028310(n))-A001489(A025423(n))`
-/

namespace A025424.P5336369989455335288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025433 (A028310 n).toNat - A001489 (A025423 n).toNat

end

end A025424.P5336369989455335288

/-! ## A025424.P10221506849158178902

`A025425(A028310(n))+A001489(A025434(n))`
-/

namespace A025424.P10221506849158178902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025425 (A028310 n).toNat + A001489 (A025434 n).toNat

end

end A025424.P10221506849158178902

/-!
# A025425: Number of partitions of n into 10 squares.

The programs for A025425, there is no canonical definition to state claims against.
-/

/-! ## A025425.P4655623980339177082

`A025434(n)+A025424(n)`
-/

namespace A025425.P4655623980339177082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025434 n + A025424 n

end

end A025425.P4655623980339177082

/-! ## A025425.P16128251674029060879

`A025423(n)+A025434(n)+A025433(n)`
-/

namespace A025425.P16128251674029060879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025423 n + (A025434 n + A025433 n)

end

end A025425.P16128251674029060879

/-! ## A025425.P17951990736118158799

`A025434(n)+A025422(n)+A025433(n)+A025432(n)`
-/

namespace A025425.P17951990736118158799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025434 n + (A025422 n + (A025433 n + A025432 n))

end

end A025425.P17951990736118158799

/-! ## A025425.P14199866266114420281

`A025434(A028310(n))-A001489(A025424(n))`
-/

namespace A025425.P14199866266114420281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025434 (A028310 n).toNat - A001489 (A025424 n).toNat

end

end A025425.P14199866266114420281

/-!
# A025426: Number of partitions of n into 2 nonzero squares.

The programs for A025426, the canonical program `A025426.P2677414616858277204` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025426 has offset 0).

The definition of A025426 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A025426.P2677414616858277204

`∑{#}[floor(n/2)-1, A010052(#+1)*A010052(n-(#+1))]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A025426

/-- `∑{#}[floor(n/2)-1, A010052(#+1)*A010052(n-(#+1))]` -/
def P2677414616858277204.Spec : Prop :=
  ∀ n, P2677414616858277204.a n = A025426 n

theorem P2677414616858277204.correct : P2677414616858277204.Spec := by
  intro n
  simp only [A025426]

end A025426

/-! ## A025426.P9414248645359162695

`ceil(A063725(n)/2)`
-/

namespace A025426.P9414248645359162695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A063725 n : ℚ) / 2⌉

end

end A025426.P9414248645359162695

namespace A025426

/-- `ceil(A063725(n)/2)` -/
def P9414248645359162695.Spec : Prop :=
  ∀ n, P9414248645359162695.a n = A025426 n

end A025426

/-! ## A025426.P5468138983608992570

`A000161(n)-char[n²]`
-/

namespace A025426.P5468138983608992570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A025426.P5468138983608992570

namespace A025426

/-- `A000161(n)-char[n²]` -/
def P5468138983608992570.Spec : Prop :=
  ∀ n, P5468138983608992570.a n = A025426 n

end A025426

/-! ## A025426.P7741357107652817304

`A110654(A063725(n))`
-/

namespace A025426.P7741357107652817304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A063725 n).toNat

end

end A025426.P7741357107652817304

namespace A025426

/-- `A110654(A063725(n))` -/
def P7741357107652817304.Spec : Prop :=
  ∀ n, P7741357107652817304.a n = A025426 n

end A025426

/-! ## A025426.P6435031583894599051

`A004526(A063725(n)+1)`
-/

namespace A025426.P6435031583894599051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A063725 n + 1).toNat

end

end A025426.P6435031583894599051

namespace A025426

/-- `A004526(A063725(n)+1)` -/
def P6435031583894599051.Spec : Prop :=
  ∀ n, P6435031583894599051.a n = A025426 n

end A025426

/-! ## A025426.P6682812835406897880

`A244415(2^A063725(n))`
-/

namespace A025426.P6682812835406897880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244415 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A063725 n : ℤ))).toNat

end

end A025426.P6682812835406897880

namespace A025426

/-- `A244415(2^A063725(n))` -/
def P6682812835406897880.Spec : Prop :=
  ∀ n, P6682812835406897880.a n = A025426 n

end A025426

/-! ## A025426.P7918846775669480272

`A063725(n)-A025441(n)`
-/

namespace A025426.P7918846775669480272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n - A025441 n

end

end A025426.P7918846775669480272

namespace A025426

/-- `A063725(n)-A025441(n)` -/
def P7918846775669480272.Spec : Prop :=
  ∀ n, P7918846775669480272.a n = A025426 n

end A025426

/-! ## A025426.P17198731976065737201

`val(A070875(A063725(n)+1), 2)`
-/

namespace A025426.P17198731976065737201
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A070875 (A063725 n + 1).toNat).toNat 2

end

end A025426.P17198731976065737201

namespace A025426

/-- `val(A070875(A063725(n)+1), 2)` -/
def P17198731976065737201.Spec : Prop :=
  ∀ n, (P17198731976065737201.a n : ℤ) = A025426 n

end A025426

/-! ## A025426.P9710162106202801789

`A025435(2*n)`
-/

namespace A025426.P9710162106202801789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025435 (2 * n)

end

end A025426.P9710162106202801789

namespace A025426

/-- `A025435(2*n)` -/
def P9710162106202801789.Spec : Prop :=
  ∀ n, P9710162106202801789.a n = A025426 n

end A025426

/-! ## A025426.P2453824678276791196

`floor(A000925(2*n)/2)`
-/

namespace A025426.P2453824678276791196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000925 (2 * n) : ℚ) / 2⌋

end

end A025426.P2453824678276791196

namespace A025426

/-- `floor(A000925(2*n)/2)` -/
def P2453824678276791196.Spec : Prop :=
  ∀ n, P2453824678276791196.a n = A025426 n

end A025426

/-! ## A025426.P1990863276723713554

`round(A143574(2*n)/(2*n+1))`
-/

namespace A025426.P1990863276723713554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A143574 (2 * n) : ℚ) / (2 * n + 1 : ℚ))

end

end A025426.P1990863276723713554

namespace A025426

/-- `round(A143574(2*n)/(2*n+1))` -/
def P1990863276723713554.Spec : Prop :=
  ∀ n, P1990863276723713554.a n = A025426 n

end A025426

/-! ## A025426.P16676944583599732809

`A000925(2*n)-A000161(n)`
-/

namespace A025426.P16676944583599732809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (2 * n) - A000161 n

end

end A025426.P16676944583599732809

namespace A025426

/-- `A000925(2*n)-A000161(n)` -/
def P16676944583599732809.Spec : Prop :=
  ∀ n, P16676944583599732809.a n = A025426 n

end A025426

/-! ## A025426.P15208691708486252257

`A394746(n)-A393711(n)`
-/

namespace A025426.P15208691708486252257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394746 n - A393711 n

end

end A025426.P15208691708486252257

namespace A025426

/-- `A394746(n)-A393711(n)` -/
def P15208691708486252257.Spec : Prop :=
  ∀ n, P15208691708486252257.a n = A025426 n

end A025426

/-! ## A025426.P4457478236458384059

`∑{#}[floor(n/2)-1, floor(cos(π*sqrt(#+1))²)*floor(cos(π*sqrt(n-(#+1)))²)]`
-/

namespace A025426.P4457478236458384059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ⌊Real.cos (Real.pi * Real.sqrt (k + 1 : ℝ)) ^ 2⌋ * ⌊Real.cos (Real.pi * Real.sqrt ((n : ℤ) - (k + 1 : ℤ) : ℝ)) ^ 2⌋

end

end A025426.P4457478236458384059

namespace A025426

/-- `∑{#}[floor(n/2)-1, floor(cos(π*sqrt(#+1))²)*floor(cos(π*sqrt(n-(#+1)))²)]` -/
def P4457478236458384059.Spec : Prop :=
  ∀ n, P4457478236458384059.a n = A025426 n

end A025426

/-! ## A025426.P14482669497089632515

`floor(sqrt(A084888(n)))`
-/

namespace A025426.P14482669497089632515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A084888 n)

end

end A025426.P14482669497089632515

namespace A025426

/-- `floor(sqrt(A084888(n)))` -/
def P14482669497089632515.Spec : Prop :=
  ∀ n, P14482669497089632515.a n = A025426 n

end A025426

/-! ## A025426.P17647679336349308749

`A000196(A084888(n))`
-/

namespace A025426.P17647679336349308749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A084888 n).toNat

end

end A025426.P17647679336349308749

namespace A025426

/-- `A000196(A084888(n))` -/
def P17647679336349308749.Spec : Prop :=
  ∀ n, P17647679336349308749.a n = A025426 n

end A025426

/-! ## A025426.P10877456952335761670

`A243148(A133263(n))`
-/

namespace A025426.P10877456952335761670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (A133263 n).toNat

end

end A025426.P10877456952335761670

namespace A025426

/-- `A243148(A133263(n))` -/
def P10877456952335761670.Spec : Prop :=
  ∀ n, P10877456952335761670.a n = A025426 n

end A025426

/-!
# A025427: Number of partitions of n into 3 nonzero squares.

The programs for A025427, there is no canonical definition to state claims against.
-/

/-! ## A025427.P14973050393937343213

`A216278(n)+A025442(n)`
-/

namespace A025427.P14973050393937343213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216278 n + A025442 n

end

end A025427.P14973050393937343213

/-! ## A025427.P37699124357919349

`A000164(n)-A000161(n)`
-/

namespace A025427.P37699124357919349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - A000161 n

end

end A025427.P37699124357919349

/-! ## A025427.P5997650944648896527

`floor(A000164(n)-A000925(n)/2)`
-/

namespace A025427.P5997650944648896527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000164 n : ℚ) - (A000925 n : ℚ) / 2⌋

end

end A025427.P5997650944648896527

/-! ## A025427.P16585219915477004390

`A000164(n)-(A025426(n)+char[n²])`
-/

namespace A025427.P16585219915477004390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - (A025426 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A025427.P16585219915477004390

/-! ## A025427.P10303520423959747190

`A000164(n)-A004526(A000925(n)+1)`
-/

namespace A025427.P10303520423959747190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - A004526 (A000925 n + 1).toNat

end

end A025427.P10303520423959747190

/-! ## A025427.P11539075559853350536

`A000164(n)+A025435(n)-A000925(n)`
-/

namespace A025427.P11539075559853350536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n + (A025435 n - A000925 n)

end

end A025427.P11539075559853350536

/-! ## A025427.P1935007194854575792

`A002635(n)-(A025428(n)+A000161(n))`
-/

namespace A025427.P1935007194854575792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 n - (A025428 n + A000161 n)

end

end A025427.P1935007194854575792

/-! ## A025427.P14403220081551087830

`(A000290(n)+A000164(n))%(A000290(n)+A000161(n))`
-/

namespace A025427.P14403220081551087830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 n + A000164 n) (A000290 n + A000161 n)

end

end A025427.P14403220081551087830

/-! ## A025427.P11606939277650575481

`A000164(n)-(A025435(2*n)+char[n²])`
-/

namespace A025427.P11606939277650575481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - (A025435 (2 * n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A025427.P11606939277650575481

/-! ## A025427.P2694825676864826297

`(A124978(n+1)+A000164(n))%(A124978(n+1)+A000161(n))`
-/

namespace A025427.P2694825676864826297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124978 (n + 1) + A000164 n) (A124978 (n + 1) + A000161 n)

end

end A025427.P2694825676864826297

/-! ## A025427.P2657721252573315645

`A243148(∑[n]+3)`
-/

namespace A025427.P2657721252573315645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A025427.P2657721252573315645

/-!
# A025428: Number of partitions of n into 4 nonzero squares.

The programs for A025428, there is no canonical definition to state claims against.
-/

/-! ## A025428.P4163768430909006064

`A002635(n)-A000164(n)`
-/

namespace A025428.P4163768430909006064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 n - A000164 n

end

end A025428.P4163768430909006064

/-! ## A025428.P10882904857478931234

`A000174(n)-(A025429(n)+A000164(n))`
-/

namespace A025428.P10882904857478931234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000174 n - (A025429 n + A000164 n)

end

end A025428.P10882904857478931234

/-! ## A025428.P13793430948459110092

`A002635(n)-(A025427(n)+A000161(n))`
-/

namespace A025428.P13793430948459110092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 n - (A025427 n + A000161 n)

end

end A025428.P13793430948459110092

/-! ## A025428.P8098355252809057672

`A002635(n)-(A025427(n)+ceil(A004018(n)/8))`
-/

namespace A025428.P8098355252809057672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 n - (A025427 n + ⌈(A004018 n : ℚ) / 8⌉)

end

end A025428.P8098355252809057672

/-! ## A025428.P7895895603561152232

`A002635(A028310(n))+A001489(A000164(n))`
-/

namespace A025428.P7895895603561152232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 (A028310 n).toNat + A001489 (A000164 n).toNat

end

end A025428.P7895895603561152232

/-! ## A025428.P16051805875860587136

`A110654(A213024(n))+A025443(n)`
-/

namespace A025428.P16051805875860587136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A213024 n).toNat + A025443 n

end

end A025428.P16051805875860587136

/-! ## A025428.P8067939001987015780

`A002635(A233583(n+1))+A001489(A000164(n))`
-/

namespace A025428.P8067939001987015780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 (A233583 (n + 1)).toNat + A001489 (A000164 n).toNat

end

end A025428.P8067939001987015780

/-! ## A025428.P15809204992529576080

`A243148(∑[n+1]-(n-3%(n+1)))`
-/

namespace A025428.P15809204992529576080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - ((3 % (n + 1) : ℕ) : ℤ))).toNat

end

end A025428.P15809204992529576080

/-! ## A025428.P6848037754016939428

`A243148(3-(n-∑[n+1]))%A000041(n)`
-/

namespace A025428.P6848037754016939428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A243148 (3 - ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))).toNat) (A000041 n)

end

end A025428.P6848037754016939428

/-!
# A025429: Number of partitions of n into 5 nonzero squares.

The programs for A025429, there is no canonical definition to state claims against.
-/

/-! ## A025429.P12404249662910872050

`A000174(n)-A002635(n)`
-/

namespace A025429.P12404249662910872050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000174 n - A002635 n

end

end A025429.P12404249662910872050

/-! ## A025429.P13886954952674323764

`A000174(n)-(A025428(n)+A000164(n))`
-/

namespace A025429.P13886954952674323764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000174 n - (A025428 n + A000164 n)

end

end A025429.P13886954952674323764

/-! ## A025429.P3945264935447021023

`A000177(n)-(A025430(n)+A002635(n))`
-/

namespace A025429.P3945264935447021023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000177 n - (A025430 n + A002635 n)

end

end A025429.P3945264935447021023

/-! ## A025429.P14645658500623060234

`A001489(A002635(n))+A000174(A028310(n))`
-/

namespace A025429.P14645658500623060234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A002635 n).toNat + A000174 (A028310 n).toNat

end

end A025429.P14645658500623060234

/-! ## A025429.P13285723373351566265

`A001489(A002635(n))+A000174(A233583(n+1))`
-/

namespace A025429.P13285723373351566265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A002635 n).toNat + A000174 (A233583 (n + 1)).toNat

end

end A025429.P13285723373351566265

/-! ## A025429.P17912924926183658266

`A243148(A077169(n)+n)`
-/

namespace A025429.P17912924926183658266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (A077169 n + (n : ℤ)).toNat

end

end A025429.P17912924926183658266

/-!
# A025430: Number of partitions of n into 6 nonzero squares.

The programs for A025430, there is no canonical definition to state claims against.
-/

/-! ## A025430.P9641649459869251768

`A000177(n)-A000174(n)`
-/

namespace A025430.P9641649459869251768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000177 n - A000174 n

end

end A025430.P9641649459869251768

/-! ## A025430.P13806809328613125860

`A000177(n)-(A025429(n)+A002635(n))`
-/

namespace A025430.P13806809328613125860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000177 n - (A025429 n + A002635 n)

end

end A025430.P13806809328613125860

/-! ## A025430.P10693338986464880331

`A025422(n)-(A025431(n)+A000174(n))`
-/

namespace A025430.P10693338986464880331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n - (A025431 n + A000174 n)

end

end A025430.P10693338986464880331

/-! ## A025430.P5407137365286109361

`A001489(A000174(n))+A000177(A028310(n))`
-/

namespace A025430.P5407137365286109361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A000174 n).toNat + A000177 (A028310 n).toNat

end

end A025430.P5407137365286109361

/-! ## A025430.P14802188313876713978

`A001489(A000174(n))+A000177(A233583(n+1))`
-/

namespace A025430.P14802188313876713978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A000174 n).toNat + A000177 (A233583 (n + 1)).toNat

end

end A025430.P14802188313876713978

/-! ## A025430.P6442419256755241046

`A243148(A184218(n+1)+7)`
-/

namespace A025430.P6442419256755241046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (A184218 (n + 1) + 7).toNat

end

end A025430.P6442419256755241046

/-!
# A025431: Number of partitions of n into 7 nonzero squares.

The programs for A025431, there is no canonical definition to state claims against.
-/

/-! ## A025431.P6668995907563840526

`A025422(n)-A000177(n)`
-/

namespace A025431.P6668995907563840526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n - A000177 n

end

end A025431.P6668995907563840526

/-! ## A025431.P11079761912845665131

`A025422(n)-(A025430(n)+A000174(n))`
-/

namespace A025431.P11079761912845665131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n - (A025430 n + A000174 n)

end

end A025431.P11079761912845665131

/-! ## A025431.P14851845501114350294

`A025423(n)-(A025432(n)+A000177(n))`
-/

namespace A025431.P14851845501114350294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025423 n - (A025432 n + A000177 n)

end

end A025431.P14851845501114350294

/-! ## A025431.P13308324835431331215

`A025422(A028310(n))+A001489(A000177(n))`
-/

namespace A025431.P13308324835431331215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 (A028310 n).toNat + A001489 (A000177 n).toNat

end

end A025431.P13308324835431331215

/-! ## A025431.P14022540664221533816

`A025422(A233583(n+1))+A001489(A000177(n))`
-/

namespace A025431.P14022540664221533816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 (A233583 (n + 1)).toNat + A001489 (A000177 n).toNat

end

end A025431.P14022540664221533816

/-!
# A025432: Number of partitions of n into 8 nonzero squares.

The programs for A025432, there is no canonical definition to state claims against.
-/

/-! ## A025432.P13009855680830539792

`A025423(n)-A025422(n)`
-/

namespace A025432.P13009855680830539792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025423 n - A025422 n

end

end A025432.P13009855680830539792

/-! ## A025432.P7156643890622600287

`(A025423(n)+A000290(n))%(A025422(n)+A000290(n))`
-/

namespace A025432.P7156643890622600287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025423 n + A000290 n) (A025422 n + A000290 n)

end

end A025432.P7156643890622600287

/-! ## A025432.P11327286436476367920

`(A025424(n)+A025423(n))%(A025424(n)+A025422(n))`
-/

namespace A025432.P11327286436476367920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025424 n + A025423 n) (A025424 n + A025422 n)

end

end A025432.P11327286436476367920

/-! ## A025432.P10830350860157641216

`(A025425(n)+A025423(n))%(A025425(n)+A025422(n))`
-/

namespace A025432.P10830350860157641216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025425 n + A025423 n) (A025425 n + A025422 n)

end

end A025432.P10830350860157641216

/-! ## A025432.P17625948797550895496

`(A124978(n+1)+A025423(n))%(A124978(n+1)+A025422(n))`
-/

namespace A025432.P17625948797550895496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124978 (n + 1) + A025423 n) (A124978 (n + 1) + A025422 n)

end

end A025432.P17625948797550895496

/-! ## A025432.P1674160885934664268

`(A025423(n)%A180149(n+1))%A025422(n)`
-/

namespace A025432.P1674160885934664268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A025423 n) (A180149 (n + 1))) (A025422 n)

end

end A025432.P1674160885934664268

/-! ## A025432.P8511465360541958461

`A243148(∑[A160755(n+1)])`
-/

namespace A025432.P8511465360541958461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160755 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A025432.P8511465360541958461

/-!
# A025433: Number of partitions of n into 9 nonzero squares.

The programs for A025433, there is no canonical definition to state claims against.
-/

/-! ## A025433.P12536151377395458324

`A025424(n)-A025423(n)`
-/

namespace A025433.P12536151377395458324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025424 n - A025423 n

end

end A025433.P12536151377395458324

/-! ## A025433.P9962497480078369777

`A025424(n)-(A025432(n)+A025422(n))`
-/

namespace A025433.P9962497480078369777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025424 n - (A025432 n + A025422 n)

end

end A025433.P9962497480078369777

/-! ## A025433.P12210083524611231112

`A025425(n)-(A025434(n)+A025423(n))`
-/

namespace A025433.P12210083524611231112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025425 n - (A025434 n + A025423 n)

end

end A025433.P12210083524611231112

/-! ## A025433.P4918925418106181749

`(A025424(n)+A000290(n))%(A025423(n)+A000290(n))`
-/

namespace A025433.P4918925418106181749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025424 n + A000290 n) (A025423 n + A000290 n)

end

end A025433.P4918925418106181749

/-! ## A025433.P16639708338235609138

`A025434(A010052(A340947(n))+n+1)`
-/

namespace A025433.P16639708338235609138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025434 (A010052 (A340947 (n + 10)).toNat + (n + 1 : ℤ)).toNat

end

end A025433.P16639708338235609138

/-!
# A025434: Number of partitions of n into 10 nonzero squares.

The programs for A025434, there is no canonical definition to state claims against.
-/

/-! ## A025434.P13762133163295447747

`A025425(n)-A025424(n)`
-/

namespace A025434.P13762133163295447747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025425 n - A025424 n

end

end A025434.P13762133163295447747

/-! ## A025434.P11706769864528394801

`A025425(n)-(A025433(n)+A025423(n))`
-/

namespace A025434.P11706769864528394801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025425 n - (A025433 n + A025423 n)

end

end A025434.P11706769864528394801

/-! ## A025434.P8456101915929307036

`A025425(n)-(A025422(n)+A025433(n)+A025432(n))`
-/

namespace A025434.P8456101915929307036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025425 n - (A025422 n + (A025433 n + A025432 n))

end

end A025434.P8456101915929307036

/-! ## A025434.P15241112790711819650

`(A025425(n)+A000290(n))%(A025424(n)+A000290(n))`
-/

namespace A025434.P15241112790711819650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025425 n + A000290 n) (A025424 n + A000290 n)

end

end A025434.P15241112790711819650

/-! ## A025434.P15622482994144611618

`A368774(A109539(n))`
-/

namespace A025434.P15622482994144611618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368774 (A109539 n).toNat

end

end A025434.P15622482994144611618

/-!
# A025435: Number of partitions of n into 2 distinct squares.

The programs for A025435, the canonical program `A025435.P3024463487466648612` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025435 has offset 0).

The definition of A025435 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000161, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A025435.P3024463487466648612

`A000161(n)-A010052(2*n)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A025435

/-- `A000161(n)-A010052(2*n)` -/
def P3024463487466648612.Spec : Prop :=
  ∀ n, P3024463487466648612.a n = A025435 n

theorem P3024463487466648612.correct : P3024463487466648612.Spec := by
  intro n
  simp only [A025435]

end A025435

/-! ## A025435.P724066653720692643

`A025426(2*n)`
-/

namespace A025435.P724066653720692643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 (2 * n)

end

end A025435.P724066653720692643

namespace A025435

/-- `A025426(2*n)` -/
def P724066653720692643.Spec : Prop :=
  ∀ n, P724066653720692643.a n = A025435 n

end A025435

/-! ## A025435.P10040719553890005561

`floor(A000925(n)/2)`
-/

namespace A025435.P10040719553890005561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000925 n : ℚ) / 2⌋

end

end A025435.P10040719553890005561

namespace A025435

/-- `floor(A000925(n)/2)` -/
def P10040719553890005561.Spec : Prop :=
  ∀ n, P10040719553890005561.a n = A025435 n

end A025435

/-! ## A025435.P6462517204533410169

`round(A143574(n)/(n+1))`
-/

namespace A025435.P6462517204533410169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A143574 n : ℚ) / (n + 1 : ℚ))

end

end A025435.P6462517204533410169

namespace A025435

/-- `round(A143574(n)/(n+1))` -/
def P6462517204533410169.Spec : Prop :=
  ∀ n, P6462517204533410169.a n = A025435 n

end A025435

/-! ## A025435.P7972417733700812155

`A025441(n)+char[(n+1)²]`
-/

namespace A025435.P7972417733700812155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025441 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A025435.P7972417733700812155

namespace A025435

/-- `A025441(n)+char[(n+1)²]` -/
def P7972417733700812155.Spec : Prop :=
  ∀ n, P7972417733700812155.a n = A025435 n

end A025435

/-! ## A025435.P18249762710678318849

`A004526(A000925(n))`
-/

namespace A025435.P18249762710678318849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A000925 n).toNat

end

end A025435.P18249762710678318849

namespace A025435

/-- `A004526(A000925(n))` -/
def P18249762710678318849.Spec : Prop :=
  ∀ n, P18249762710678318849.a n = A025435 n

end A025435

/-! ## A025435.P18370603505193898365

`A002265(2*A000925(n))`
-/

namespace A025435.P18370603505193898365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * A000925 n).toNat

end

end A025435.P18370603505193898365

namespace A025435

/-- `A002265(2*A000925(n))` -/
def P18370603505193898365.Spec : Prop :=
  ∀ n, P18370603505193898365.a n = A025435 n

end A025435

/-! ## A025435.P1811726224369931272

`A000925(n)-A000161(n)`
-/

namespace A025435.P1811726224369931272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 n - A000161 n

end

end A025435.P1811726224369931272

namespace A025435

/-- `A000925(n)-A000161(n)` -/
def P1811726224369931272.Spec : Prop :=
  ∀ n, P1811726224369931272.a n = A025435 n

end A025435

/-! ## A025435.P13670241580746225851

`A000161(n)-A379480(n)`
-/

namespace A025435.P13670241580746225851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 n - A379480 n

end

end A025435.P13670241580746225851

namespace A025435

/-- `A000161(n)-A379480(n)` -/
def P13670241580746225851.Spec : Prop :=
  ∀ n, P13670241580746225851.a n = A025435 n

end A025435

/-! ## A025435.P15202588527514264920

`A273190(n)-A393564(n)`
-/

namespace A025435.P15202588527514264920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273190 n - A393564 n

end

end A025435.P15202588527514264920

namespace A025435

/-- `A273190(n)-A393564(n)` -/
def P15202588527514264920.Spec : Prop :=
  ∀ n, P15202588527514264920.a n = A025435 n

/-- Found by the tactic `unfold_references`. -/
theorem P15202588527514264920.correct : P15202588527514264920.Spec := by
  intro n
  simp only [A025435, Nat.add_sub_cancel, A025435.P15202588527514264920.a, A025435.P3024463487466648612.a, A000161, A000161.P12733227588245460575.f1, A000161.P12733227588245460575.f2, A000161.P12733227588245460575.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A273190, A273190.P4537096407027587621.a, A393564, A393564.P18420932766056836635.a, A063725, A063725.P16120519344882003695.a, A000122, A000122.P3320260168237709222.f1, A000122.P3320260168237709222.f2, A000122.P3320260168237709222.a, A000925, A000925.P5258766593392703248.a, A025426, A025426.P2677414616858277204.f1, A025426.P2677414616858277204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A025435

/-! ## A025435.P5714873704962666630

`A008621(2*A000925(n))-1`
-/

namespace A025435.P5714873704962666630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (2 * A000925 n).toNat - 1

end

end A025435.P5714873704962666630

namespace A025435

/-- `A008621(2*A000925(n))-1` -/
def P5714873704962666630.Spec : Prop :=
  ∀ n, P5714873704962666630.a n = A025435 n

end A025435

/-! ## A025435.P13077552341012190198

`A004907(or(1, A000925(n)))/2`
-/

namespace A025435.P13077552341012190198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004907 (Int.lor 1 (A000925 n)).toNat : ℚ) / 2

end

end A025435.P13077552341012190198

namespace A025435

/-- `A004907(or(1, A000925(n)))/2` -/
def P13077552341012190198.Spec : Prop :=
  ∀ n, P13077552341012190198.a n = (A025435 n : ℚ)

end A025435

/-! ## A025435.P15084496177990707127

`A010052(n)+A025441(n)-A000007(n)`
-/

namespace A025435.P15084496177990707127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 n + (A025441 n - A000007 n)

end

end A025435.P15084496177990707127

namespace A025435

/-- `A010052(n)+A025441(n)-A000007(n)` -/
def P15084496177990707127.Spec : Prop :=
  ∀ n, P15084496177990707127.a n = A025435 n

end A025435

/-! ## A025435.P9749143383434503019

`ceil(A063725(2*n)/2)`
-/

namespace A025435.P9749143383434503019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A063725 (2 * n) : ℚ) / 2⌉

end

end A025435.P9749143383434503019

namespace A025435

/-- `ceil(A063725(2*n)/2)` -/
def P9749143383434503019.Spec : Prop :=
  ∀ n, P9749143383434503019.a n = A025435 n

end A025435

/-! ## A025435.P535607077406855817

`A063725(2*n)-A025441(n)`
-/

namespace A025435.P535607077406855817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 (2 * n) - A025441 n

end

end A025435.P535607077406855817

namespace A025435

/-- `A063725(2*n)-A025441(n)` -/
def P535607077406855817.Spec : Prop :=
  ∀ n, P535607077406855817.a n = A025435 n

end A025435

/-! ## A025435.P1080944316313841832

`A394746(2*n)-A393711(2*n)`
-/

namespace A025435.P1080944316313841832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394746 (2 * n) - A393711 (2 * n)

end

end A025435.P1080944316313841832

namespace A025435

/-- `A394746(2*n)-A393711(2*n)` -/
def P1080944316313841832.Spec : Prop :=
  ∀ n, P1080944316313841832.a n = A025435 n

end A025435

/-! ## A025435.P8286001019547746724

`floor(sqrt(A084888(2*n)))`
-/

namespace A025435.P8286001019547746724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A084888 (2 * n))

end

end A025435.P8286001019547746724

namespace A025435

/-- `floor(sqrt(A084888(2*n)))` -/
def P8286001019547746724.Spec : Prop :=
  ∀ n, P8286001019547746724.a n = A025435 n

end A025435

/-! ## A025435.P10795316903784264396

`A000196(A084888(2*n))`
-/

namespace A025435.P10795316903784264396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A084888 (2 * n)).toNat

end

end A025435.P10795316903784264396

namespace A025435

/-- `A000196(A084888(2*n))` -/
def P10795316903784264396.Spec : Prop :=
  ∀ n, P10795316903784264396.a n = A025435 n

end A025435

/-! ## A025435.P114851475877992285

`A001222(A000925(n*A000925(n)²))`
-/

namespace A025435.P114851475877992285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A000925 ((n : ℤ) * A000925 n ^ 2).toNat).toNat

end

end A025435.P114851475877992285

namespace A025435

/-- `A001222(A000925(n*A000925(n)²))` -/
def P114851475877992285.Spec : Prop :=
  ∀ n, P114851475877992285.a n = A025435 n

end A025435

/-!
# A025436: Number of partitions of n into 3 distinct squares.

The programs for A025436, there is no canonical definition to state claims against.
-/

/-! ## A025436.P16098843204691534421

`A025442(n)+A025441(n)`
-/

namespace A025436.P16098843204691534421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 n + A025441 n

end

end A025436.P16098843204691534421

/-! ## A025436.P12282377475873445247

`A347534(n)-A010052(n)`
-/

namespace A025436.P12282377475873445247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347534 n - A010052 n

end

end A025436.P12282377475873445247

/-! ## A025436.P9208075939873402764

`floor(A025442(n)+A063725(n)/2)`
-/

namespace A025436.P9208075939873402764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A025442 n : ℚ) + (A063725 n : ℚ) / 2⌋

end

end A025436.P9208075939873402764

/-! ## A025436.P9953372093532308059

`A025442(n)+floor(A004018(n)/8)`
-/

namespace A025436.P9953372093532308059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 n + ⌊(A004018 n : ℚ) / 8⌋

end

end A025436.P9953372093532308059

/-! ## A025436.P12135298410766723441

`A025442(n)+A025435(n)-char[(n+1)²]`
-/

namespace A025436.P12135298410766723441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 n + (A025435 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A025436.P12135298410766723441

/-! ## A025436.P1066304460399153657

`A025442(n)+A004526(A063725(n))`
-/

namespace A025436.P1066304460399153657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 n + A004526 (A063725 n).toNat

end

end A025436.P1066304460399153657

/-! ## A025436.P7881275150680246942

`A000164(n)-A110655(A033715(n))`
-/

namespace A025436.P7881275150680246942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - A110655 (A033715 n).toNat

end

end A025436.P7881275150680246942

/-! ## A025436.P6557655533233867232

`A000164(n)-A216282(A008574(n))`
-/

namespace A025436.P6557655533233867232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - A216282 (A008574 n).toNat

end

end A025436.P6557655533233867232

/-! ## A025436.P12664382994428383574

`A000164(n)-A216282(A257088(n))`
-/

namespace A025436.P12664382994428383574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - A216282 (A257088 n).toNat

end

end A025436.P12664382994428383574

/-! ## A025436.P9160752945524878870

`A025437(n)+A025441(n)-A025443(n)`
-/

namespace A025436.P9160752945524878870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n + (A025441 n - A025443 n)

end

end A025436.P9160752945524878870

/-! ## A025436.P6379782498952190189

`A357069(n)-(A025443(n)+A010052(n))`
-/

namespace A025436.P6379782498952190189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357069 n - (A025443 n + A010052 n)

end

end A025436.P6379782498952190189

/-! ## A025436.P866965894339060946

`A000164(n)-A216282(A022144(n))`
-/

namespace A025436.P866965894339060946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - A216282 (A022144 n).toNat

end

end A025436.P866965894339060946

/-! ## A025436.P14543939301117647418

`A000164(n)-A216282(A233583(n+1))`
-/

namespace A025436.P14543939301117647418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n - A216282 (A233583 (n + 1)).toNat

end

end A025436.P14543939301117647418

/-!
# A025437: Number of partitions of n into 4 distinct squares.

The programs for A025437, there is no canonical definition to state claims against.
-/

/-! ## A025437.P1856816434941602417

`A025443(n)+A025442(n)`
-/

namespace A025437.P1856816434941602417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025443 n + A025442 n

end

end A025437.P1856816434941602417

/-! ## A025437.P10982379660026950777

`A025436(n)+A025443(n)-A025441(n)`
-/

namespace A025437.P10982379660026950777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n + (A025443 n - A025441 n)

end

end A025437.P10982379660026950777

/-! ## A025437.P14286005830840090291

`A025438(n)+A025442(n)-A025444(n)`
-/

namespace A025437.P14286005830840090291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025438 n + (A025442 n - A025444 n)

end

end A025437.P14286005830840090291

/-! ## A025437.P1701244308069469872

`A357069(n)-(A025441(n)+A010052(n))`
-/

namespace A025437.P1701244308069469872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357069 n - (A025441 n + A010052 n)

end

end A025437.P1701244308069469872

/-! ## A025437.P323828623264800123

`A025442(n)+A357069(n)-A347534(n)`
-/

namespace A025437.P323828623264800123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 n + (A357069 n - A347534 n)

end

end A025437.P323828623264800123

/-! ## A025437.P5107051080228007048

`A025427(n)+A025443(n)-A002265(A033715(n))`
-/

namespace A025437.P5107051080228007048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025427 n + (A025443 n - A002265 (A033715 n).toNat)

end

end A025437.P5107051080228007048

/-! ## A025437.P4576659248506520860

`A025436(n)+A025443(n)-A004526(A063725(n))`
-/

namespace A025437.P4576659248506520860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n + (A025443 n - A004526 (A063725 n).toNat)

end

end A025437.P4576659248506520860

/-! ## A025437.P7487666568465650788

`A025443(n)+A025436(n)+A093709(n)-A000161(n)`
-/

namespace A025437.P7487666568465650788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025443 n + (A025436 n + (A093709 n - A000161 n))

end

end A025437.P7487666568465650788

/-! ## A025437.P2792652802292518781

`A025443(n)+A008615(A339431(n))%5`
-/

namespace A025437.P2792652802292518781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025443 n + Int.tmod (A008615 (A339431 n).toNat) 5

end

end A025437.P2792652802292518781

/-! ## A025437.P10959991691698914163

`A025442(n)+A025427(A339430(n)²)`
-/

namespace A025437.P10959991691698914163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 n + A025427 (A339430 n ^ 2).toNat

end

end A025437.P10959991691698914163

/-!
# A025438: Number of partitions of n into 5 distinct squares.

The programs for A025438, there is no canonical definition to state claims against.
-/

/-! ## A025438.P9609082687405673066

`A025444(n)+A025443(n)`
-/

namespace A025438.P9609082687405673066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 n + A025443 n

end

end A025438.P9609082687405673066

/-! ## A025438.P12273883327859964383

`A025437(n)+A025444(n)-A025442(n)`
-/

namespace A025438.P12273883327859964383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n + (A025444 n - A025442 n)

end

end A025438.P12273883327859964383

/-! ## A025438.P17990972899031349684

`A025444(n)+A357069(n)-A347534(n)`
-/

namespace A025438.P17990972899031349684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 n + (A357069 n - A347534 n)

end

end A025438.P17990972899031349684

/-! ## A025438.P14692011031483531176

`A025444(n)+A025437(n)+A025441(n)-A025436(n)`
-/

namespace A025438.P14692011031483531176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 n + (A025437 n + (A025441 n - A025436 n))

end

end A025438.P14692011031483531176

/-! ## A025438.P2979976799580617801

`A025444(n)+A025437(n)-(A025427(n)-A002265(A033715(n)))`
-/

namespace A025438.P2979976799580617801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 n + (A025437 n - (A025427 n - A002265 (A033715 n).toNat))

end

end A025438.P2979976799580617801

/-! ## A025438.P17948228615664058744

`A025444(n)+A025437(n)-(A025436(n)-A004526(A063725(n)))`
-/

namespace A025438.P17948228615664058744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 n + (A025437 n - (A025436 n - A004526 (A063725 n).toNat))

end

end A025438.P17948228615664058744

/-! ## A025438.P11790650033631158322

`A025444(n)+A025428(n)-A110654(A213024(n))`
-/

namespace A025438.P11790650033631158322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 n + (A025428 n - A110654 (A213024 n).toNat)

end

end A025438.P11790650033631158322

/-! ## A025438.P16179419968978051570

`A025443(n)+val(A276076(A339431(n)), 11)`
-/

namespace A025438.P16179419968978051570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025443 n + (SequenceMachineLib.valuation (A276076 (A339431 n).toNat).toNat 11 : ℤ)

end

end A025438.P16179419968978051570

/-! ## A025438.P2810032292279239873

`A025444(n)+A025437(n)-A224772(A214392(n)^A178334(n))`
-/

namespace A025438.P2810032292279239873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 n + (A025437 n - A224772 (SequenceMachineLib.roundAway ((A214392 n : ℚ) ^ (A178334 n : ℤ))).toNat)

end

end A025438.P2810032292279239873

/-! ## A025438.P1123579950663859355

`A025439(n)+A025427(A339430(n)²)`
-/

namespace A025438.P1123579950663859355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025439 n + A025427 (A339430 n ^ 2).toNat

end

end A025438.P1123579950663859355

/-!
# A025439: Number of partitions of n into 6 distinct squares.

The programs for A025439, there is no canonical definition to state claims against.
-/

/-! ## A025439.P2204959514085523799

`A034968(A331844(n)%A039938(n+1))-A357069(n)`
-/

namespace A025439.P2204959514085523799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (Int.tmod (A331844 n) (A039938 (n + 1))).toNat - A357069 n

end

end A025439.P2204959514085523799

/-! ## A025439.P15002978586946791900

`A034968(A331844(n)%A198277(n))-A357069(n)`
-/

namespace A025439.P15002978586946791900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (Int.tmod (A331844 n) (A198277 n)).toNat - A357069 n

end

end A025439.P15002978586946791900

/-! ## A025439.P12034405594176282879

`A025444(n)^abs(A123019(n))`
-/

namespace A025439.P12034405594176282879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025444 n : ℚ) ^ (|A123019 n| : ℤ)

end

end A025439.P12034405594176282879

/-! ## A025439.P8189641756444789949

`A025444(n)^A256756(ceil(n/sin(2))+10)`
-/

namespace A025439.P8189641756444789949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025444 n : ℚ) ^ (A256756 (⌈(n : ℝ) / Real.sin (2 : ℝ)⌉ + 10).toNat : ℤ)

end

end A025439.P8189641756444789949

/-! ## A025439.P14943461138674453628

`A025444(n)^A256756(10-floor(n/sin(-2)))`
-/

namespace A025439.P14943461138674453628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025444 n : ℚ) ^ (A256756 (10 - ⌊(n : ℝ) / Real.sin (-2 : ℝ)⌋).toNat : ℤ)

end

end A025439.P14943461138674453628

/-! ## A025439.P18153513093436927214

`A025444(n)^A083434(A126759(n))`
-/

namespace A025439.P18153513093436927214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025444 n : ℚ) ^ (A083434 (A126759 n).toNat : ℤ)

end

end A025439.P18153513093436927214

/-! ## A025439.P1022352447324585731

`A025444(n)^A173681(A003622(n+1))`
-/

namespace A025439.P1022352447324585731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025444 n : ℚ) ^ (A173681 (A003622 (n + 1)).toNat : ℤ)

end

end A025439.P1022352447324585731

/-! ## A025439.P669993973175739521

`A025444(n)^(A081422(n)-A025462(n))`
-/

namespace A025439.P669993973175739521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025444 n : ℚ) ^ (A081422 n - A025462 n : ℤ)

end

end A025439.P669993973175739521

/-! ## A025439.P15266895200695374831

`A025444(n)^A130912(A233583(2*(n+1)))`
-/

namespace A025439.P15266895200695374831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025444 n : ℚ) ^ (A130912 (A233583 (2 * (n + 1))).toNat : ℤ)

end

end A025439.P15266895200695374831

/-! ## A025439.P15748626924262668810

`A025444(A259361(n²)+1-A025446(n))`
-/

namespace A025439.P15748626924262668810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 (A259361 (n ^ 2) + 1 - A025446 n).toNat

end

end A025439.P15748626924262668810

/-! ## A025439.P9865213699222773602

`A025444(n)^A248509(n+1)^A340988(n)`
-/

namespace A025439.P9865213699222773602
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A025444 n : ℝ) ^ ((A248509 (n + 1) : ℚ) ^ (A340988 (n + 91) : ℤ) : ℝ)

end

end A025439.P9865213699222773602

/-! ## A025439.P13212318265880930864

`A025444(A025444(A202728(n+1)))+A025444(n)`
-/

namespace A025439.P13212318265880930864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025444 (A025444 (A202728 (n + 1)).toNat).toNat + A025444 n

end

end A025439.P13212318265880930864

/-!
# A025440: Expansion of 1/((1-2x)(1-3x)(1-4x)(1-6x)).

The programs for A025440, the canonical program `A025440.P7685219295960810872` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025440 has offset 0).

The definition of A025440 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+80x^2-180x^3+144x^4))` (program `A025440.P7685219295960810872`, by `A025440.P7685219295960810872.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025440.P7685219295960810872

`ogf(1/(1-15x+80x^2-180x^3+144x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025440

/-- `ogf(1/(1-15x+80x^2-180x^3+144x^4))` -/
def P7685219295960810872.Spec : Prop :=
  ∀ n, P7685219295960810872.a n = A025440 n

theorem P7685219295960810872.correct : P7685219295960810872.Spec := by
  intro n
  simp only [A025440]

end A025440

/-! ## A025440.P11251878173917130302

`A016765(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025440.P11251878173917130302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016765 n + 2 * a (n - 1)

end

end A025440.P11251878173917130302

namespace A025440

/-- `A016765(n)+2*a(n-1)` -/
def P11251878173917130302.Spec : Prop :=
  ∀ n, P11251878173917130302.a n = A025440 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11251878173917130302.correct : P11251878173917130302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025440] [A025440.P11251878173917130302.a, A025440.P7685219295960810872.a] [A016765, A016765.P12707879281516995447.a]

end A025440

/-! ## A025440.P12635912518950493525

`A016269(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A025440.P12635912518950493525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016269 n + 6 * a (n - 1)

end

end A025440.P12635912518950493525

namespace A025440

/-- `A016269(n)+6*a(n-1)` -/
def P12635912518950493525.Spec : Prop :=
  ∀ n, P12635912518950493525.a n = A025440 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12635912518950493525.correct : P12635912518950493525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025440] [A025440.P12635912518950493525.a, A025440.P7685219295960810872.a] [A016269, A016269.P629723056826128420.a]

end A025440

/-! ## A025440.P5719609849875052995

`∑[A027650(n)]+6*a(n-1)` with `a(0)=1`
-/

namespace A025440.P5719609849875052995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * a (n - 1)

end

end A025440.P5719609849875052995

namespace A025440

/-- `∑[A027650(n)]+6*a(n-1)` -/
def P5719609849875052995.Spec : Prop :=
  ∀ n, P5719609849875052995.a n = A025440 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5719609849875052995.correct : P5719609849875052995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025440] [A025440.P5719609849875052995.f1, A025440.P5719609849875052995.a, A025440.P7685219295960810872.a] [A027650, A027650.P18314882017031302540.a]

end A025440

/-! ## A025440.P2660193802630084595

`A001240(n+1)+4*a(n-1)` with `a(0)=1`
-/

namespace A025440.P2660193802630084595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001240 (n + 1) + 4 * a (n - 1)

end

end A025440.P2660193802630084595

namespace A025440

/-- `A001240(n+1)+4*a(n-1)` -/
def P2660193802630084595.Spec : Prop :=
  ∀ n, P2660193802630084595.a n = A025440 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2660193802630084595.correct : P2660193802630084595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025440] [A025440.P2660193802630084595.a, A025440.P7685219295960810872.a] [A001240, A001240.P11469628122582966680.a]

end A025440

/-! ## A025440.P6535888323472807224

`Δ[A016200(n)-A016208(n)]`
-/

namespace A025440.P6535888323472807224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016200 n - A016208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025440.P6535888323472807224

namespace A025440

/-- `Δ[A016200(n)-A016208(n)]` -/
def P6535888323472807224.Spec : Prop :=
  ∀ n, P6535888323472807224.a n = A025440 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6535888323472807224.correct : P6535888323472807224.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025440, Nat.add_sub_cancel, A025440.P6535888323472807224.f1, A025440.P6535888323472807224.a, A025440.P7685219295960810872.a, A016200, A016200.P6171531235258922616.a, A016208, A016208.P12265354449877673901.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 80, -180, 144] [1, -9, 20, -12] [1, -24, 235, -1212, 3544, -5856, 5040, -1728] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -8, 19, -12] [1, -16, 88, -192, 144] [1, -24, 235, -1212, 3544, -5856, 5040, -1728] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -9, 20, -12] [1, -15, 80, -180, 144] [1, -24, 235, -1212, 3544, -5856, 5040, -1728] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -8, 19, -12] [1, -16, 88, -192, 144] [1, -24, 235, -1212, 3544, -5856, 5040, -1728] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -9, 20, -12] [1, -15, 80, -180, 144] [1, -24, 235, -1212, 3544, -5856, 5040, -1728] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025440

/-! ## A025440.P9328681697713735630

`Δ[A056273(n+4)-A007581(n+3)]`
-/

namespace A025440.P9328681697713735630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056273 (n + 4) - A007581 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025440.P9328681697713735630

namespace A025440

/-- `Δ[A056273(n+4)-A007581(n+3)]` -/
def P9328681697713735630.Spec : Prop :=
  ∀ n, P9328681697713735630.a n = A025440 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9328681697713735630.correct : P9328681697713735630.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025440, Nat.add_sub_cancel, A025440.P9328681697713735630.f1, A025440.P9328681697713735630.a, A025440.P7685219295960810872.a, A007581, A007581.P15232168184730947590.a, A056273, A056273.P13842352750268613856.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 80, -180, 144] [1, -7, 14, -8] [1, -22, 199, -958, 2644, -4168, 3456, -1152] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, -15, 81, -192, 189, -53] [1, -16, 95, -260, 324, -144] [1, -6, 8] [1, -22, 199, -958, 2644, -4168, 3456, -1152] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1, -15, 81, -192, 189, -53] [1, -16, 95, -260, 324, -144] [1, -6, 8] [1, -22, 199, -958, 2644, -4168, 3456, -1152] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 11 - 1 = m + 10 by omega, show m + 10 < m + 11 by omega, show m + 11 - 2 = m + 9 by omega, show m + 9 < m + 11 by omega, show m + 11 - 3 = m + 8 by omega, show m + 8 < m + 11 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025440

/-! ## A025440.P4594822919295810328

`Δ[A056273(n+4)-A124303(n+4)]`
-/

namespace A025440.P4594822919295810328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056273 (n + 4) - A124303 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025440.P4594822919295810328

namespace A025440

/-- `Δ[A056273(n+4)-A124303(n+4)]` -/
def P4594822919295810328.Spec : Prop :=
  ∀ n, P4594822919295810328.a n = A025440 n

end A025440

/-! ## A025440.P17417424025240484222

`∑[A016765(n)/A000079(n)]*A000079(n)`
-/

namespace A025440.P17417424025240484222
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016765 n : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A025440.P17417424025240484222

namespace A025440

/-- `∑[A016765(n)/A000079(n)]*A000079(n)` -/
def P17417424025240484222.Spec : Prop :=
  ∀ n, P17417424025240484222.a n = (A025440 n : ℚ)

end A025440

/-! ## A025440.P1599390251410974526

`A005173(n+2)+A000225(n+1)*A005173(n+1)`
-/

namespace A025440.P1599390251410974526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005173 (n + 2) + A000225 (n + 1) * A005173 (n + 1)

end

end A025440.P1599390251410974526

namespace A025440

/-- `A005173(n+2)+A000225(n+1)*A005173(n+1)` -/
def P1599390251410974526.Spec : Prop :=
  ∀ n, P1599390251410974526.a n = A025440 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1599390251410974526.correct : P1599390251410974526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025440] [A025440.P1599390251410974526.a, A025440.P7685219295960810872.a] [A000225, A000225.P6535533121115206393.a, A005173, A005173.P1945891269379355515.a]

end A025440

/-! ## A025440.P2979456750042951143

`Δ[A021076(n)-A021029(n)]`
-/

namespace A025440.P2979456750042951143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021076 n - A021029 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025440.P2979456750042951143

namespace A025440

/-- `Δ[A021076(n)-A021029(n)]` -/
def P2979456750042951143.Spec : Prop :=
  ∀ n, P2979456750042951143.a n = A025440 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2979456750042951143.correct : P2979456750042951143.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025440, Nat.add_sub_cancel, A025440.P2979456750042951143.f1, A025440.P2979456750042951143.a, A025440.P7685219295960810872.a, A021029, A021029.P17291718932762861534.a, A021076, A021076.P3940765071836404375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 80, -180, 144] [1, -12, 47, -72, 36] [1, -27, 307, -1917, 7180, -16488, 22608, -16848, 5184] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -13, 56, -92, 48] [1, -14, 69, -144, 108] [1, -27, 307, -1917, 7180, -16488, 22608, -16848, 5184] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -12, 47, -72, 36] [1, -15, 80, -180, 144] [1, -27, 307, -1917, 7180, -16488, 22608, -16848, 5184] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -14, 69, -144, 108] [1, -27, 307, -1917, 7180, -16488, 22608, -16848, 5184] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 47, -72, 36] [1, -15, 80, -180, 144] [1, -27, 307, -1917, 7180, -16488, 22608, -16848, 5184] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025440

/-!
# A025441: Number of partitions of n into 2 distinct nonzero squares.

The programs for A025441, the canonical program `A025441.P2356104381513953852` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025441 has offset 0).

The definition of A025441 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000161, A093709, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A025441.P2356104381513953852

`A000161(n)-A093709(n)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A025441

/-- `A000161(n)-A093709(n)` -/
def P2356104381513953852.Spec : Prop :=
  ∀ n, P2356104381513953852.a n = A025441 n

theorem P2356104381513953852.correct : P2356104381513953852.Spec := by
  intro n
  simp only [A025441]

end A025441

/-! ## A025441.P11878837708827307268

`floor(A063725(n)/2)`
-/

namespace A025441.P11878837708827307268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A063725 n : ℚ) / 2⌋

end

end A025441.P11878837708827307268

namespace A025441

/-- `floor(A063725(n)/2)` -/
def P11878837708827307268.Spec : Prop :=
  ∀ n, P11878837708827307268.a n = A025441 n

end A025441

/-! ## A025441.P8501121778967109863

`floor(A004018(n)/8)`
-/

namespace A025441.P8501121778967109863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004018 n : ℚ) / 8⌋

end

end A025441.P8501121778967109863

namespace A025441

/-- `floor(A004018(n)/8)` -/
def P8501121778967109863.Spec : Prop :=
  ∀ n, P8501121778967109863.a n = A025441 n

end A025441

/-! ## A025441.P18349543498619956720

`A025435(n)-char[(n+1)²]`
-/

namespace A025441.P18349543498619956720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025435 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A025441.P18349543498619956720

namespace A025441

/-- `A025435(n)-char[(n+1)²]` -/
def P18349543498619956720.Spec : Prop :=
  ∀ n, P18349543498619956720.a n = A025441 n

end A025441

/-! ## A025441.P16516316480031466261

`floor(A002654(gcd(n, C(2, n)))/2)`
-/

namespace A025441.P16516316480031466261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002654 (Nat.gcd n (Nat.choose 2 n)) : ℚ) / 2⌋

end

end A025441.P16516316480031466261

namespace A025441

/-- `floor(A002654(gcd(n, C(2, n)))/2)` -/
def P16516316480031466261.Spec : Prop :=
  ∀ n, P16516316480031466261.a n = A025441 n

end A025441

/-! ## A025441.P13677050168931960832

`A004526(A063725(n))`
-/

namespace A025441.P13677050168931960832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A063725 n).toNat

end

end A025441.P13677050168931960832

namespace A025441

/-- `A004526(A063725(n))` -/
def P13677050168931960832.Spec : Prop :=
  ∀ n, P13677050168931960832.a n = A025441 n

end A025441

/-! ## A025441.P15269482694003613536

`A008615(3*A063725(n))`
-/

namespace A025441.P15269482694003613536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (3 * A063725 n).toNat

end

end A025441.P15269482694003613536

namespace A025441

/-- `A008615(3*A063725(n))` -/
def P15269482694003613536.Spec : Prop :=
  ∀ n, P15269482694003613536.a n = A025441 n

end A025441

/-! ## A025441.P1602158854517842014

`A004524(or(1, A063725(n)))`
-/

namespace A025441.P1602158854517842014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (Int.lor 1 (A063725 n)).toNat

end

end A025441.P1602158854517842014

namespace A025441

/-- `A004524(or(1, A063725(n)))` -/
def P1602158854517842014.Spec : Prop :=
  ∀ n, P1602158854517842014.a n = A025441 n

end A025441

/-! ## A025441.P4646295675580751791

`A025436(n)-A025442(n)`
-/

namespace A025441.P4646295675580751791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n - A025442 n

end

end A025441.P4646295675580751791

namespace A025441

/-- `A025436(n)-A025442(n)` -/
def P4646295675580751791.Spec : Prop :=
  ∀ n, P4646295675580751791.a n = A025441 n

end A025441

/-! ## A025441.P539627594310623948

`A063725(n)-A025426(n)`
-/

namespace A025441.P539627594310623948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n - A025426 n

end

end A025441.P539627594310623948

namespace A025441

/-- `A063725(n)-A025426(n)` -/
def P539627594310623948.Spec : Prop :=
  ∀ n, P539627594310623948.a n = A025441 n

end A025441

/-! ## A025441.P17777611310547388914

`A320278(n)-A393564(n)`
-/

namespace A025441.P17777611310547388914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320278 n - A393564 n

end

end A025441.P17777611310547388914

namespace A025441

/-- `A320278(n)-A393564(n)` -/
def P17777611310547388914.Spec : Prop :=
  ∀ n, P17777611310547388914.a n = A025441 n

end A025441

/-! ## A025441.P17217918577226930494

`A025426(n*A169695(n))`
-/

namespace A025441.P17217918577226930494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 ((n : ℤ) * A169695 n).toNat

end

end A025441.P17217918577226930494

namespace A025441

/-- `A025426(n*A169695(n))` -/
def P17217918577226930494.Spec : Prop :=
  ∀ n, P17217918577226930494.a n = A025441 n

end A025441

/-! ## A025441.P5533835724126271250

`min(A025426(n), A025435(n))`
-/

namespace A025441.P5533835724126271250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A025426 n) (A025435 n)

end

end A025441.P5533835724126271250

namespace A025441

/-- `min(A025426(n), A025435(n))` -/
def P5533835724126271250.Spec : Prop :=
  ∀ n, P5533835724126271250.a n = A025441 n

end A025441

/-! ## A025441.P11695986334708805839

`A004018(n)+1-A228298(A004018(n)+1)`
-/

namespace A025441.P11695986334708805839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n + (1 - A228298 (A004018 n + 1).toNat)

end

end A025441.P11695986334708805839

namespace A025441

/-- `A004018(n)+1-A228298(A004018(n)+1)` -/
def P11695986334708805839.Spec : Prop :=
  ∀ n, P11695986334708805839.a n = A025441 n

end A025441

/-! ## A025441.P17636007085898959228

`A025435(A037213(n)²+n)`
-/

namespace A025441.P17636007085898959228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025435 (A037213 n ^ 2 + (n : ℤ)).toNat

end

end A025441.P17636007085898959228

namespace A025441

/-- `A025435(A037213(n)²+n)` -/
def P17636007085898959228.Spec : Prop :=
  ∀ n, P17636007085898959228.a n = A025441 n

end A025441

/-! ## A025441.P11961201024405366877

`A063725(n)-A025435(2*n)`
-/

namespace A025441.P11961201024405366877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n - A025435 (2 * n)

end

end A025441.P11961201024405366877

namespace A025441

/-- `A063725(n)-A025435(2*n)` -/
def P11961201024405366877.Spec : Prop :=
  ∀ n, P11961201024405366877.a n = A025441 n

end A025441

/-! ## A025441.P10656222587852819949

`A393712(n)-A393710(n)`
-/

namespace A025441.P10656222587852819949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393712 n - A393710 n

end

end A025441.P10656222587852819949

namespace A025441

/-- `A393712(n)-A393710(n)` -/
def P10656222587852819949.Spec : Prop :=
  ∀ n, P10656222587852819949.a n = A025441 n

end A025441

/-! ## A025441.P14781118167402280660

`A073490(A063725(n)^7+1)`
-/

namespace A025441.P14781118167402280660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073490 (A063725 n ^ 7 + 1).toNat

end

end A025441.P14781118167402280660

namespace A025441

/-- `A073490(A063725(n)^7+1)` -/
def P14781118167402280660.Spec : Prop :=
  ∀ n, P14781118167402280660.a n = A025441 n

end A025441

/-!
# A025442: Number of partitions of n into 3 distinct nonzero squares.

The programs for A025442, there is no canonical definition to state claims against.
-/

/-! ## A025442.P6673960766326523138

`A025436(n)-A025441(n)`
-/

namespace A025442.P6673960766326523138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n - A025441 n

end

end A025442.P6673960766326523138

/-! ## A025442.P7379120576168485143

`A025437(n)-A025443(n)`
-/

namespace A025442.P7379120576168485143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n - A025443 n

end

end A025442.P7379120576168485143

/-! ## A025442.P9384069520751342692

`A025427(n)-A216278(n)`
-/

namespace A025442.P9384069520751342692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025427 n - A216278 n

end

end A025442.P9384069520751342692

/-! ## A025442.P6265944551707966491

`A025436(n)-floor(A063725(n)/2)`
-/

namespace A025442.P6265944551707966491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n - ⌊(A063725 n : ℚ) / 2⌋

end

end A025442.P6265944551707966491

/-! ## A025442.P12779477426074742788

`A025436(n)-floor(A004018(n)/8)`
-/

namespace A025442.P12779477426074742788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n - ⌊(A004018 n : ℚ) / 8⌋

end

end A025442.P12779477426074742788

/-! ## A025442.P17744572167230172934

`A025436(n)-(A025435(n)-char[(n+1)²])`
-/

namespace A025442.P17744572167230172934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n - (A025435 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A025442.P17744572167230172934

/-! ## A025442.P7236981492438017940

`A025427(n)-A002265(A033715(n))`
-/

namespace A025442.P7236981492438017940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025427 n - A002265 (A033715 n).toNat

end

end A025442.P7236981492438017940

/-! ## A025442.P7126306512776757495

`A025436(n)-A004526(A063725(n))`
-/

namespace A025442.P7126306512776757495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n - A004526 (A063725 n).toNat

end

end A025442.P7126306512776757495

/-! ## A025442.P10207498588623489454

`A025426(n)+A025436(n)-A063725(n)`
-/

namespace A025442.P10207498588623489454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n + (A025436 n - A063725 n)

end

end A025442.P10207498588623489454

/-! ## A025442.P13407010049659855427

`A025436(n)+A093709(n)-A000161(n)`
-/

namespace A025442.P13407010049659855427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n + (A093709 n - A000161 n)

end

end A025442.P13407010049659855427

/-! ## A025442.P14049767233438101757

`A008615(A339431(n))%5`
-/

namespace A025442.P14049767233438101757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008615 (A339431 n).toNat) 5

end

end A025442.P14049767233438101757

/-! ## A025442.P4741376746988601020

`val(A276076(A331844(n)), 5)`
-/

namespace A025442.P4741376746988601020
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A276076 (A331844 n).toNat).toNat 5

end

end A025442.P4741376746988601020

/-! ## A025442.P17933831079059644284

`A224772(A214392(n^A178334(n)))`
-/

namespace A025442.P17933831079059644284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224772 (A214392 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat).toNat

end

end A025442.P17933831079059644284

/-!
# A025443: Number of partitions of n into 4 distinct nonzero squares.

The programs for A025443, there is no canonical definition to state claims against.
-/

/-! ## A025443.P9747170630971711418

`A025437(n)-A025442(n)`
-/

namespace A025443.P9747170630971711418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n - A025442 n

end

end A025443.P9747170630971711418

/-! ## A025443.P2559088542109789470

`A025438(n)-A025444(n)`
-/

namespace A025443.P2559088542109789470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025438 n - A025444 n

end

end A025443.P2559088542109789470

/-! ## A025443.P4871359764592006697

`A357069(n)-A347534(n)`
-/

namespace A025443.P4871359764592006697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357069 n - A347534 n

end

end A025443.P4871359764592006697

/-! ## A025443.P16921342374873445750

`A025437(n)+A025441(n)-A025436(n)`
-/

namespace A025443.P16921342374873445750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n + (A025441 n - A025436 n)

end

end A025443.P16921342374873445750

/-! ## A025443.P9806597595865687923

`A025437(n)-(A025427(n)-A002265(A033715(n)))`
-/

namespace A025443.P9806597595865687923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n - (A025427 n - A002265 (A033715 n).toNat)

end

end A025443.P9806597595865687923

/-! ## A025443.P10443455643007881332

`A025437(n)-(A025436(n)-A004526(A063725(n)))`
-/

namespace A025443.P10443455643007881332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n - (A025436 n - A004526 (A063725 n).toNat)

end

end A025443.P10443455643007881332

/-! ## A025443.P3996251563519229288

`A025437(n)-(A025426(n)+A025436(n)-A063725(n))`
-/

namespace A025443.P3996251563519229288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n - (A025426 n + (A025436 n - A063725 n))

end

end A025443.P3996251563519229288

/-! ## A025443.P6663591898373905961

`A025428(n)-A110654(A213024(n))`
-/

namespace A025443.P6663591898373905961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 n - A110654 (A213024 n).toNat

end

end A025443.P6663591898373905961

/-! ## A025443.P17844612123278715756

`A002635(n)-A000164(n)-A110654(A213024(n))`
-/

namespace A025443.P17844612123278715756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 n - A000164 n - A110654 (A213024 n).toNat

end

end A025443.P17844612123278715756

/-! ## A025443.P13242483742525669979

`A243148(∑[n+1]-(n-3%(n+1)))-A110654(A213024(n))`
-/

namespace A025443.P13242483742525669979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - ((3 % (n + 1) : ℕ) : ℤ))).toNat - A110654 (A213024 n).toNat

end

end A025443.P13242483742525669979

/-! ## A025443.P1397585310344949306

`A025437(n)-val(A276076(A331844(n)), 5)`
-/

namespace A025443.P1397585310344949306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 n - (SequenceMachineLib.valuation (A276076 (A331844 n).toNat).toNat 5 : ℤ)

end

end A025443.P1397585310344949306

/-!
# A025444: Number of partitions of n into 5 distinct nonzero squares.

The programs for A025444, there is no canonical definition to state claims against.
-/

/-! ## A025444.P2866948067643584190

`A025438(n)-A025443(n)`
-/

namespace A025444.P2866948067643584190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025438 n - A025443 n

end

end A025444.P2866948067643584190

/-! ## A025444.P6873163430435623392

`A025438(n)+A025442(n)-A025437(n)`
-/

namespace A025444.P6873163430435623392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025438 n + (A025442 n - A025437 n)

end

end A025444.P6873163430435623392

/-! ## A025444.P11941933640499169377

`A025438(n-char[1])-(A025437(n)-A025442(n))`
-/

namespace A025444.P11941933640499169377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025438 (n - (if ∃ j, f1 j = n then 1 else 0)) - (A025437 n - A025442 n)

end

end A025444.P11941933640499169377

/-! ## A025444.P558746926656462568

`A025438(n)-(A025437(n)+A025441(n)-A025436(n))`
-/

namespace A025444.P558746926656462568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025438 n - (A025437 n + (A025441 n - A025436 n))

end

end A025444.P558746926656462568

/-! ## A025444.P17307924645899466161

`A025438(n)-(A025437(n)-(A025427(n)-A002265(A033715(n))))`
-/

namespace A025444.P17307924645899466161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025438 n - (A025437 n - (A025427 n - A002265 (A033715 n).toNat))

end

end A025444.P17307924645899466161

/-! ## A025444.P2268850310418915840

`A025438(n)-(A025428(n)-A110654(A213024(n)))`
-/

namespace A025444.P2268850310418915840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025438 n - (A025428 n - A110654 (A213024 n).toNat)

end

end A025444.P2268850310418915840

/-! ## A025444.P1857521631006544561

`val(A276076(A339431(n)), 11)`
-/

namespace A025444.P1857521631006544561
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A276076 (A339431 n).toNat).toNat 11

end

end A025444.P1857521631006544561

/-! ## A025444.P5612823237839728254

`floor(A339431(n)/A327101(A116922(n+1)))`
-/

namespace A025444.P5612823237839728254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A339431 n : ℚ) / (A327101 (A116922 (n + 1)).toNat : ℚ)⌋

end

end A025444.P5612823237839728254

/-! ## A025444.P5384179068851866197

`and(A025439(n), A247461(A082073(n+1)))`
-/

namespace A025444.P5384179068851866197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A025439 n) (A247461 (A082073 (n + 1)).toNat)

end

end A025444.P5384179068851866197

/-! ## A025444.P10613796097043386135

`and(A025439(n), A252305(3*(n+1)))`
-/

namespace A025444.P10613796097043386135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A025439 n) (A252305 (3 * (n + 1)))

end

end A025444.P10613796097043386135

/-! ## A025444.P4767842501892081002

`A025439(A106608(n)^A025439(n))`
-/

namespace A025444.P4767842501892081002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025439 (SequenceMachineLib.roundAway ((A106608 n : ℚ) ^ (A025439 n : ℤ))).toNat

end

end A025444.P4767842501892081002

/-! ## A025444.P10343277292942156378

`and(A020500(A008302(n+1)), A025439(n))`
-/

namespace A025444.P10343277292942156378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020500 (A008302 (n + 1)).toNat) (A025439 n)

end

end A025444.P10343277292942156378

/-! ## A025444.P9314908719417231344

`and(A025439(n), A188666(A002061(n)))`
-/

namespace A025444.P9314908719417231344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A025439 n) (A188666 (A002061 n).toNat)

end

end A025444.P9314908719417231344

/-! ## A025444.P16128590887232031403

`and(A001489(A044343(n+1)), A025439(n))`
-/

namespace A025444.P16128590887232031403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001489 (A044343 (n + 1)).toNat) (A025439 n)

end

end A025444.P16128590887232031403

/-! ## A025444.P431259515475235293

`C(n+1, 56)^(n+1)`
-/

namespace A025444.P431259515475235293
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 56 ^ (n + 1)

end

end A025444.P431259515475235293

/-!
# A025445: Expansion of 1/((1-2*x)*(1-3*x)*(1-4*x)*(1-7*x)).

The programs for A025445, the canonical program `A025445.P17474247706085873460` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025445 has offset 0).

The definition of A025445 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+89x^2-206x^3+168x^4))` (program `A025445.P17474247706085873460`, by `A025445.P17474247706085873460.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025445.P17474247706085873460

`ogf(1/(1-16x+89x^2-206x^3+168x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025445

/-- `ogf(1/(1-16x+89x^2-206x^3+168x^4))` -/
def P17474247706085873460.Spec : Prop :=
  ∀ n, P17474247706085873460.a n = A025445 n

theorem P17474247706085873460.correct : P17474247706085873460.Spec := by
  intro n
  simp only [A025445]

end A025445

/-! ## A025445.P9200416271559402186

`A016801(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025445.P9200416271559402186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016801 n + 2 * a (n - 1)

end

end A025445.P9200416271559402186

namespace A025445

/-- `A016801(n)+2*a(n-1)` -/
def P9200416271559402186.Spec : Prop :=
  ∀ n, P9200416271559402186.a n = A025445 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9200416271559402186.correct : P9200416271559402186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025445] [A025445.P9200416271559402186.a, A025445.P17474247706085873460.a] [A016801, A016801.P14614971766338851379.a]

end A025445

/-! ## A025445.P6542790278685927257

`A016285(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A025445.P6542790278685927257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016285 n + 3 * a (n - 1)

end

end A025445.P6542790278685927257

namespace A025445

/-- `A016285(n)+3*a(n-1)` -/
def P6542790278685927257.Spec : Prop :=
  ∀ n, P6542790278685927257.a n = A025445 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6542790278685927257.correct : P6542790278685927257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025445] [A025445.P6542790278685927257.a, A025445.P17474247706085873460.a] [A016285, A016285.P10250052277916323569.a]

end A025445

/-! ## A025445.P7593030426656216942

`A016269(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A025445.P7593030426656216942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016269 n + 7 * a (n - 1)

end

end A025445.P7593030426656216942

namespace A025445

/-- `A016269(n)+7*a(n-1)` -/
def P7593030426656216942.Spec : Prop :=
  ∀ n, P7593030426656216942.a n = A025445 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7593030426656216942.correct : P7593030426656216942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025445] [A025445.P7593030426656216942.a, A025445.P17474247706085873460.a] [A016269, A016269.P629723056826128420.a]

end A025445

/-! ## A025445.P1610849235656363844

`∑[A027650(n)]+7*a(n-1)` with `a(0)=1`
-/

namespace A025445.P1610849235656363844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7 * a (n - 1)

end

end A025445.P1610849235656363844

namespace A025445

/-- `∑[A027650(n)]+7*a(n-1)` -/
def P1610849235656363844.Spec : Prop :=
  ∀ n, P1610849235656363844.a n = A025445 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1610849235656363844.correct : P1610849235656363844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025445] [A025445.P1610849235656363844.f1, A025445.P1610849235656363844.a, A025445.P17474247706085873460.a] [A027650, A027650.P18314882017031302540.a]

end A025445

/-! ## A025445.P12279271171844806678

`2*A021364(n)-A021079(n)`
-/

namespace A025445.P12279271171844806678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021364 n - A021079 n

end

end A025445.P12279271171844806678

namespace A025445

/-- `2*A021364(n)-A021079(n)` -/
def P12279271171844806678.Spec : Prop :=
  ∀ n, P12279271171844806678.a n = A025445 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12279271171844806678.correct : P12279271171844806678.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025445, Nat.add_sub_cancel, A025445.P12279271171844806678.a, A025445.P17474247706085873460.a, A021079, A021079.P17985615466560573406.a, A021364, A021364.P13091299508581558463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -206, 168] [1, -14, 63, -106, 56] [1, -30, 376, -2566, 10411, -25660, 37404, -29344, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -15, 76, -156, 112] [1, -30, 376, -2566, 10411, -25660, 37404, -29344, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -16, 89, -206, 168] [1, -30, 376, -2566, 10411, -25660, 37404, -29344, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025445

/-! ## A025445.P6174339924932938496

`A025931(n)+A025931(n)-A025959(n)`
-/

namespace A025445.P6174339924932938496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025931 n + (A025931 n - A025959 n)

end

end A025445.P6174339924932938496

namespace A025445

/-- `A025931(n)+A025931(n)-A025959(n)` -/
def P6174339924932938496.Spec : Prop :=
  ∀ n, P6174339924932938496.a n = A025445 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6174339924932938496.correct : P6174339924932938496.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025445, Nat.add_sub_cancel, A025445.P6174339924932938496.a, A025445.P17474247706085873460.a, A025931, A025931.P6192433816313007881.a, A025959, A025959.P5075423728799466021.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -206, 168] [1, -17, 101, -247, 210] [1, -33, 462, -3582, 16821, -49005, 86540, -84756, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 115, -306, 280] [1, -15, 77, -165, 126] [1, -33, 462, -3582, 16821, -49005, 86540, -84756, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 101, -247, 210] [1, -16, 89, -206, 168] [1, -33, 462, -3582, 16821, -49005, 86540, -84756, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025445

/-! ## A025445.P6480429263708594186

`∑[A016269(n)/A000420(n)]*A000420(n)`
-/

namespace A025445.P6480429263708594186
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016269 n : ℚ) / (A000420 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000420 n : ℚ)

end

end A025445.P6480429263708594186

namespace A025445

/-- `∑[A016269(n)/A000420(n)]*A000420(n)` -/
def P6480429263708594186.Spec : Prop :=
  ∀ n, P6480429263708594186.a n = (A025445 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6480429263708594186.correct : P6480429263708594186.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A025445] [A025445.P6480429263708594186.f1, A025445.P6480429263708594186.a, A025445.P17474247706085873460.a] [A000420, A000420.P3695589171832359676.a, A016269, A016269.P629723056826128420.a]

end A025445

/-! ## A025445.P14784330532629236528

`Δ[A021079(n)-A021034(n)]`
-/

namespace A025445.P14784330532629236528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021079 n - A021034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025445.P14784330532629236528

namespace A025445

/-- `Δ[A021079(n)-A021034(n)]` -/
def P14784330532629236528.Spec : Prop :=
  ∀ n, P14784330532629236528.a n = A025445 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14784330532629236528.correct : P14784330532629236528.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025445, Nat.add_sub_cancel, A025445.P14784330532629236528.f1, A025445.P14784330532629236528.a, A025445.P17474247706085873460.a, A021034, A021034.P13080570341910062862.a, A021079, A021079.P17985615466560573406.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -206, 168] [1, -13, 53, -83, 42] [1, -29, 350, -2294, 8933, -21161, 29740, -22596, 7056] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -14, 63, -106, 56] [1, -15, 77, -165, 126] [1, -29, 350, -2294, 8933, -21161, 29740, -22596, 7056] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -13, 53, -83, 42] [1, -16, 89, -206, 168] [1, -29, 350, -2294, 8933, -21161, 29740, -22596, 7056] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -15, 77, -165, 126] [1, -29, 350, -2294, 8933, -21161, 29740, -22596, 7056] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 53, -83, 42] [1, -16, 89, -206, 168] [1, -29, 350, -2294, 8933, -21161, 29740, -22596, 7056] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025445

/-! ## A025445.P11101778543891293936

`Δ[A021364(n)-A021079(n)]`
-/

namespace A025445.P11101778543891293936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021364 n - A021079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025445.P11101778543891293936

namespace A025445

/-- `Δ[A021364(n)-A021079(n)]` -/
def P11101778543891293936.Spec : Prop :=
  ∀ n, P11101778543891293936.a n = A025445 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11101778543891293936.correct : P11101778543891293936.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025445, Nat.add_sub_cancel, A025445.P11101778543891293936.f1, A025445.P11101778543891293936.a, A025445.P17474247706085873460.a, A021079, A021079.P17985615466560573406.a, A021364, A021364.P13091299508581558463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -206, 168] [1, -14, 63, -106, 56] [1, -30, 376, -2566, 10411, -25660, 37404, -29344, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -15, 75, -145, 84] [1, -15, 76, -156, 112] [1, -30, 376, -2566, 10411, -25660, 37404, -29344, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -14, 63, -106, 56] [1, -16, 89, -206, 168] [1, -30, 376, -2566, 10411, -25660, 37404, -29344, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 75, -145, 84] [1, -15, 76, -156, 112] [1, -30, 376, -2566, 10411, -25660, 37404, -29344, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 63, -106, 56] [1, -16, 89, -206, 168] [1, -30, 376, -2566, 10411, -25660, 37404, -29344, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025445

/-! ## A025445.P418747114335343998

`2*A025931(n)-A025959(n)`
-/

namespace A025445.P418747114335343998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025931 n - A025959 n

end

end A025445.P418747114335343998

namespace A025445

/-- `2*A025931(n)-A025959(n)` -/
def P418747114335343998.Spec : Prop :=
  ∀ n, P418747114335343998.a n = A025445 n

/-- Found by the tactic `common_recurrence`. -/
theorem P418747114335343998.correct : P418747114335343998.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025445, Nat.add_sub_cancel, A025445.P418747114335343998.a, A025445.P17474247706085873460.a, A025931, A025931.P6192433816313007881.a, A025959, A025959.P5075423728799466021.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -206, 168] [1, -17, 101, -247, 210] [1, -33, 462, -3582, 16821, -49005, 86540, -84756, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 115, -306, 280] [1, -15, 77, -165, 126] [1, -33, 462, -3582, 16821, -49005, 86540, -84756, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 101, -247, 210] [1, -16, 89, -206, 168] [1, -33, 462, -3582, 16821, -49005, 86540, -84756, 35280] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025445

/-! ## A025445.P934161523360853954

`2*A025927(n)-A025945(n)`
-/

namespace A025445.P934161523360853954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025927 n - A025945 n

end

end A025445.P934161523360853954

namespace A025445

/-- `2*A025927(n)-A025945(n)` -/
def P934161523360853954.Spec : Prop :=
  ∀ n, P934161523360853954.a n = A025445 n

/-- Found by the tactic `common_recurrence`. -/
theorem P934161523360853954.correct : P934161523360853954.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025445, Nat.add_sub_cancel, A025445.P934161523360853954.a, A025445.P17474247706085873460.a, A025927, A025927.P65022773241989024.a, A025945, A025945.P11866499576573147729.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 89, -206, 168] [1, -19, 116, -284, 240] [1, -35, 509, -4037, 19190, -56204, 99352, -97152, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 161, -452, 420] [1, -13, 62, -128, 96] [1, -35, 509, -4037, 19190, -56204, 99352, -97152, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 116, -284, 240] [1, -16, 89, -206, 168] [1, -35, 509, -4037, 19190, -56204, 99352, -97152, 40320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025445

/-!
# A025446: Number of partitions of n into 2 nonnegative cubes.

The programs for A025446, there is no canonical definition to state claims against.
-/

/-! ## A025446.P3455947998329407717

`A010057(n)+A025455(n)`
-/

namespace A025446.P3455947998329407717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 n + A025455 n

end

end A025446.P3455947998329407717

/-! ## A025446.P8992218542558208720

`row(A173677(n))`
-/

namespace A025446.P8992218542558208720
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A173677 n).toNat

end

end A025446.P8992218542558208720

/-! ## A025446.P5024016133591068316

`ceil(A175362(n)/8)`
-/

namespace A025446.P5024016133591068316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A175362 n : ℚ) / 8⌉

end

end A025446.P5024016133591068316

/-! ## A025446.P1151066400666517146

`A255270(A175362(n))`
-/

namespace A025446.P1151066400666517146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 (A175362 n).toNat

end

end A025446.P1151066400666517146

/-! ## A025446.P5093263363436662228

`A353984(A175362(n)+2)`
-/

namespace A025446.P5093263363436662228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353984 (A175362 n + 2).toNat

end

end A025446.P5093263363436662228

/-! ## A025446.P8141362738924961530

`A070099(A175362(n)+4)`
-/

namespace A025446.P8141362738924961530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070099 (A175362 n + 4).toNat

end

end A025446.P8141362738924961530

/-! ## A025446.P7285093675494800817

`A265404(2*A175362(n))`
-/

namespace A025446.P7285093675494800817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265404 (2 * A175362 n).toNat

end

end A025446.P7285093675494800817

/-! ## A025446.P4532216778341181295

`A025447(n)-A025456(n)`
-/

namespace A025446.P4532216778341181295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025447 n - A025456 n

end

end A025446.P4532216778341181295

/-! ## A025446.P4311931823271506129

`A173677(n)-A025464(n)`
-/

namespace A025446.P4311931823271506129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173677 n - A025464 n

end

end A025446.P4311931823271506129

/-! ## A025446.P7659487235842185216

`max(A025455(n), A373972(n))`
-/

namespace A025446.P7659487235842185216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A025455 n) (A373972 n)

end

end A025446.P7659487235842185216

/-! ## A025446.P16281309674352561983

`max(A025468(n), A373972(n))`
-/

namespace A025446.P16281309674352561983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A025468 n) (A373972 n)

end

end A025446.P16281309674352561983

/-! ## A025446.P6555849965872807039

`A000045(round(sqrt(A175362(n)/2)))`
-/

namespace A025446.P6555849965872807039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway (Real.sqrt ((A175362 n : ℚ) / 2 : ℝ))).toNat

end

end A025446.P6555849965872807039

/-! ## A025446.P12062574992833799548

`A048766(A175362(n)-A025455(n))`
-/

namespace A025446.P12062574992833799548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A175362 n - A025455 n).toNat

end

end A025446.P12062574992833799548

/-! ## A025446.P1209433310511534084

`A373972(n)+A025468(n)-A373971(n)`
-/

namespace A025446.P1209433310511534084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373972 n + A025468 n - A373971 n

end

end A025446.P1209433310511534084

/-! ## A025446.P18188283069995881258

`A318305(2^A175362(n))`
-/

namespace A025446.P18188283069995881258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318305 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A175362 n : ℤ))).toNat

end

end A025446.P18188283069995881258

/-! ## A025446.P13794364829624634857

`A002828(A175362(n)²²)`
-/

namespace A025446.P13794364829624634857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 ((A175362 n ^ 2) ^ 2).toNat

end

end A025446.P13794364829624634857

/-! ## A025446.P2247599042271046478

`A320841(A000217(A351376(n)))`
-/

namespace A025446.P2247599042271046478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A000217 (A351376 n).toNat).toNat

end

end A025446.P2247599042271046478

/-!
# A025447: Number of partitions of n into 3 nonnegative cubes.

The programs for A025447, there is no canonical definition to state claims against.
-/

/-! ## A025447.P1762021570976246578

`A025456(n)+A025446(n)`
-/

namespace A025447.P1762021570976246578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025456 n + A025446 n

end

end A025447.P1762021570976246578

/-! ## A025447.P2293094832448917057

`A025448(n)-A025457(n)`
-/

namespace A025447.P2293094832448917057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n - A025457 n

end

end A025447.P2293094832448917057

/-! ## A025447.P16272308276636872199

`A010057(n)+A025456(n)+A025455(n)`
-/

namespace A025447.P16272308276636872199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 n + (A025456 n + A025455 n)

end

end A025447.P16272308276636872199

/-! ## A025447.P918075047461838611

`A124764(A051343(n)²+2)`
-/

namespace A025447.P918075047461838611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124764 (A051343 n ^ 2 + 2).toNat

end

end A025447.P918075047461838611

/-! ## A025447.P16308849349820079465

`A133501(5*2^A051343(n))`
-/

namespace A025447.P16308849349820079465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133501 (SequenceMachineLib.roundAway (5 * (2 : ℚ) ^ (A051343 n : ℤ))).toNat

end

end A025447.P16308849349820079465

/-! ## A025447.P6725033227372251931

`A005091(3^A051343(n))`
-/

namespace A025447.P6725033227372251931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005091 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A051343 n : ℤ))).toNat

end

end A025447.P6725033227372251931

/-! ## A025447.P5344419489560995406

`A124764(12*A051343(n))`
-/

namespace A025447.P5344419489560995406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124764 (12 * A051343 n).toNat

end

end A025447.P5344419489560995406

/-! ## A025447.P13222753576495342173

`A233327(A233327(A051343(n))²)`
-/

namespace A025447.P13222753576495342173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233327 (A233327 (A051343 n).toNat ^ 2).toNat

end

end A025447.P13222753576495342173

/-! ## A025447.P6568283610938383005

`A019428(A000384(2*A175365(n)))`
-/

namespace A025447.P6568283610938383005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (A000384 (2 * A175365 n).toNat).toNat

end

end A025447.P6568283610938383005

/-! ## A025447.P8808481874636314370

`A262988(A038722(3^A051343(n)))`
-/

namespace A025447.P8808481874636314370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262988 (A038722 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A051343 n : ℤ))).toNat).toNat

end

end A025447.P8808481874636314370

/-! ## A025447.P28459881525404762

`A105700(A247328(3^A051343(n)))`
-/

namespace A025447.P28459881525404762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A247328 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A051343 n : ℤ))).toNat).toNat

end

end A025447.P28459881525404762

/-! ## A025447.P348142859937172363

`1-A055254(A051343(n))^A226801(n)`
-/

namespace A025447.P348142859937172363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (A055254 (A051343 n).toNat : ℚ) ^ (A226801 n : ℤ)

end

end A025447.P348142859937172363

/-! ## A025447.P6923194579579046413

`A001222(A001222(A252979(A051343(n)+2)))`
-/

namespace A025447.P6923194579579046413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001222 (A252979 (A051343 n + 2).toNat).toNat).toNat

end

end A025447.P6923194579579046413

/-!
# A025448: Number of partitions of n into 4 nonnegative cubes.

The programs for A025448, there is no canonical definition to state claims against.
-/

/-! ## A025448.P18070292120706253804

`A025457(n)+A025447(n)`
-/

namespace A025448.P18070292120706253804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025457 n + A025447 n

end

end A025448.P18070292120706253804

/-! ## A025448.P11225483864552065722

`A025449(n)-A025458(n)`
-/

namespace A025448.P11225483864552065722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n - A025458 n

end

end A025448.P11225483864552065722

/-! ## A025448.P12358985713081262282

`A025446(n)+A025457(n)+A025456(n)`
-/

namespace A025448.P12358985713081262282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025446 n + (A025457 n + A025456 n)

end

end A025448.P12358985713081262282

/-! ## A025448.P2266009464584182785

`A025450(n)-(A025459(n)+A025458(n))`
-/

namespace A025448.P2266009464584182785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n - (A025459 n + A025458 n)

end

end A025448.P2266009464584182785

/-! ## A025448.P4734663274068149144

`A025449(n)+A025458(n)*A057428(n)`
-/

namespace A025448.P4734663274068149144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n + A025458 n * A057428 n

end

end A025448.P4734663274068149144

/-! ## A025448.P2308333165464210379

`A053838(A175368(n)%A125576(n+1))`
-/

namespace A025448.P2308333165464210379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053838 (Int.tmod (A175368 n) (A125576 (n + 1))).toNat

end

end A025448.P2308333165464210379

/-! ## A025448.P3104843817698476583

`ceil(A347716(n)/12)`
-/

namespace A025448.P3104843817698476583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A347716 n : ℚ) / 12⌉

end

end A025448.P3104843817698476583

/-! ## A025448.P9208167506641401932

`A001221(A347716(n)+1)`
-/

namespace A025448.P9208167506641401932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A347716 n + 1).toNat

end

end A025448.P9208167506641401932

/-!
# A025449: Number of partitions of n into 5 nonnegative cubes.

The programs for A025449, there is no canonical definition to state claims against.
-/

/-! ## A025449.P1669006604712368421

`A025458(n)+A025448(n)`
-/

namespace A025449.P1669006604712368421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025458 n + A025448 n

end

end A025449.P1669006604712368421

/-! ## A025449.P3805042323937088792

`A025450(n)-A025459(n)`
-/

namespace A025449.P3805042323937088792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n - A025459 n

end

end A025449.P3805042323937088792

/-! ## A025449.P15833599194501939172

`A025447(n)+A025458(n)+A025457(n)`
-/

namespace A025449.P15833599194501939172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025447 n + (A025458 n + A025457 n)

end

end A025449.P15833599194501939172

/-! ## A025449.P16010571095436211091

`A025451(n)-(A025460(n)+A025459(n))`
-/

namespace A025449.P16010571095436211091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n - (A025460 n + A025459 n)

end

end A025449.P16010571095436211091

/-! ## A025449.P14273387116211950929

`A025450(n)+A025459(n)*A057428(n)`
-/

namespace A025449.P14273387116211950929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n + A025459 n * A057428 n

end

end A025449.P14273387116211950929

/-! ## A025449.P14736255441005673189

`A279060(A059268(n)*A173679(n))`
-/

namespace A025449.P14736255441005673189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279060 (A059268 n * A173679 n).toNat

end

end A025449.P14736255441005673189

/-! ## A025449.P1366933950877634313

`A001878(lcm(3, A347728(n)))`
-/

namespace A025449.P1366933950877634313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001878 (Int.lcm 3 (A347728 n))

end

end A025449.P1366933950877634313

/-! ## A025449.P14657653864559140510

`ceil(A347728(n)/A344482(n+1))`
-/

namespace A025449.P14657653864559140510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A347728 n : ℚ) / (A344482 (n + 1) : ℚ)⌉

end

end A025449.P14657653864559140510

/-!
# A025450: Number of partitions of n into 6 nonnegative cubes.

The programs for A025450, there is no canonical definition to state claims against.
-/

/-! ## A025450.P4782867891677290564

`A025459(n)+A025449(n)`
-/

namespace A025450.P4782867891677290564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025459 n + A025449 n

end

end A025450.P4782867891677290564

/-! ## A025450.P5183474997323895758

`A025451(n)-A025460(n)`
-/

namespace A025450.P5183474997323895758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n - A025460 n

end

end A025450.P5183474997323895758

/-! ## A025450.P15318530222605214804

`A025448(n)+A025459(n)+A025458(n)`
-/

namespace A025450.P15318530222605214804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n + (A025459 n + A025458 n)

end

end A025450.P15318530222605214804

/-! ## A025450.P17249557506839742560

`A025452(n)-(A025461(n)+A025460(n))`
-/

namespace A025450.P17249557506839742560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n - (A025461 n + A025460 n)

end

end A025450.P17249557506839742560

/-! ## A025450.P3220025370473706459

`A025451(n)+A025460(n)*A057428(n)`
-/

namespace A025450.P3220025370473706459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n + A025460 n * A057428 n

end

end A025450.P3220025370473706459

/-!
# A025451: Number of partitions of n into 7 nonnegative cubes.

The programs for A025451, there is no canonical definition to state claims against.
-/

/-! ## A025451.P18419247859792353481

`A025460(n)+A025450(n)`
-/

namespace A025451.P18419247859792353481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 n + A025450 n

end

end A025451.P18419247859792353481

/-! ## A025451.P26384675662231413

`A025452(n)-A025461(n)`
-/

namespace A025451.P26384675662231413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n - A025461 n

end

end A025451.P26384675662231413

/-! ## A025451.P9767190645695359702

`A025449(n)+A025460(n)+A025459(n)`
-/

namespace A025451.P9767190645695359702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n + (A025460 n + A025459 n)

end

end A025451.P9767190645695359702

/-! ## A025451.P9635106443470805143

`A025453(n)-(A025462(n)+A025461(n))`
-/

namespace A025451.P9635106443470805143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 n - (A025462 n + A025461 n)

end

end A025451.P9635106443470805143

/-! ## A025451.P11754740499820293176

`A025452(n)+A025461(n)*A057428(n)`
-/

namespace A025451.P11754740499820293176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n + A025461 n * A057428 n

end

end A025451.P11754740499820293176

/-! ## A025451.P8112599949427228001

`A025452(A028310(n))+A001489(A025461(n))`
-/

namespace A025451.P8112599949427228001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 (A028310 n).toNat + A001489 (A025461 n).toNat

end

end A025451.P8112599949427228001

/-!
# A025452: Number of partitions of n into 8 nonnegative cubes.

The programs for A025452, there is no canonical definition to state claims against.
-/

/-! ## A025452.P456575571575863778

`A025461(n)+A025451(n)`
-/

namespace A025452.P456575571575863778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025461 n + A025451 n

end

end A025452.P456575571575863778

/-! ## A025452.P546360080342611106

`A025453(n)-A025462(n)`
-/

namespace A025452.P546360080342611106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 n - A025462 n

end

end A025452.P546360080342611106

/-! ## A025452.P252321668885337830

`A025450(n)+A025461(n)+A025460(n)`
-/

namespace A025452.P252321668885337830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n + (A025461 n + A025460 n)

end

end A025452.P252321668885337830

/-! ## A025452.P11919105427196456468

`A025454(n)-(A025463(n)+A025462(n))`
-/

namespace A025452.P11919105427196456468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n - (A025463 n + A025462 n)

end

end A025452.P11919105427196456468

/-! ## A025452.P13812356792448022375

`A025453(n)+A025462(n)*A057428(n)`
-/

namespace A025452.P13812356792448022375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 n + A025462 n * A057428 n

end

end A025452.P13812356792448022375

/-!
# A025453: Number of partitions of n into 9 nonnegative cubes.

The programs for A025453, there is no canonical definition to state claims against.
-/

/-! ## A025453.P1724566564165509828

`A025462(n)+A025452(n)`
-/

namespace A025453.P1724566564165509828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025462 n + A025452 n

end

end A025453.P1724566564165509828

/-! ## A025453.P14436200586592211671

`A025454(n)-A025463(n)`
-/

namespace A025453.P14436200586592211671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n - A025463 n

end

end A025453.P14436200586592211671

/-! ## A025453.P14830836612304991068

`A025451(n)+A025462(n)+A025461(n)`
-/

namespace A025453.P14830836612304991068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n + (A025462 n + A025461 n)

end

end A025453.P14830836612304991068

/-! ## A025453.P209010405366950867

`A025452(n)-A025462(n)*A057428(n)`
-/

namespace A025453.P209010405366950867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n - A025462 n * A057428 n

end

end A025453.P209010405366950867

/-! ## A025453.P13102883596290944285

`A025454(A028310(n))+A001489(A025463(n))`
-/

namespace A025453.P13102883596290944285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 (A028310 n).toNat + A001489 (A025463 n).toNat

end

end A025453.P13102883596290944285

/-!
# A025454: Number of partitions of n into 10 nonnegative cubes.

The programs for A025454, there is no canonical definition to state claims against.
-/

/-! ## A025454.P10278262311401645036

`A025463(n)+A025453(n)`
-/

namespace A025454.P10278262311401645036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025463 n + A025453 n

end

end A025454.P10278262311401645036

/-! ## A025454.P7727879665023110883

`A025452(n)+A025463(n)+A025462(n)`
-/

namespace A025454.P7727879665023110883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n + (A025463 n + A025462 n)

end

end A025454.P7727879665023110883

/-! ## A025454.P9479007114454218426

`A025453(n)-A025463(n)*A057428(n)`
-/

namespace A025454.P9479007114454218426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 n - A025463 n * A057428 n

end

end A025454.P9479007114454218426

/-! ## A025454.P506117339277595384

`A025453(A028310(n))-A001489(A025463(n))`
-/

namespace A025454.P506117339277595384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 (A028310 n).toNat - A001489 (A025463 n).toNat

end

end A025454.P506117339277595384

/-! ## A025454.P12565831659342640539

`A025463(n)+A025451(n)+A025462(n)+A025461(n)`
-/

namespace A025454.P12565831659342640539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025463 n + (A025451 n + (A025462 n + A025461 n))

end

end A025454.P12565831659342640539

/-! ## A025454.P11660219938743748550

`A025453(n)+A025461(A289207(n))^A206916(n)`
-/

namespace A025454.P11660219938743748550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025453 n : ℚ) + (A025461 (A289207 n).toNat : ℚ) ^ (A206916 n : ℤ)

end

end A025454.P11660219938743748550

/-!
# A025455: a(n) is the number of partitions of n into 2 positive cubes.

The programs for A025455, there is no canonical definition to state claims against.
-/

/-! ## A025455.P2828059065028159738

`row(A280618(n))`
-/

namespace A025455.P2828059065028159738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A280618 n).toNat

end

end A025455.P2828059065028159738

/-! ## A025455.P9594640876297075771

`A025446(n)-A010057(n)`
-/

namespace A025455.P9594640876297075771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025446 n - A010057 n

end

end A025455.P9594640876297075771

/-! ## A025455.P10167059686297130019

`A280618(n)-A025468(n)`
-/

namespace A025455.P10167059686297130019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280618 n - A025468 n

end

end A025455.P10167059686297130019

/-! ## A025455.P15988282613382532513

`A280618(n)/gcd(2, A173677(n))`
-/

namespace A025455.P15988282613382532513
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280618 n : ℚ) / (Int.gcd 2 (A173677 n) : ℚ)

end

end A025455.P15988282613382532513

/-! ## A025455.P4211302039679801045

`ceil(A280618(n)/(A001222(n+2)+1))`
-/

namespace A025455.P4211302039679801045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A280618 n : ℚ) / (A001222 (n + 2) + 1 : ℚ)⌉

end

end A025455.P4211302039679801045

/-! ## A025455.P17512564624929628602

`ceil(A280618(n)/A002828(3*n+2))`
-/

namespace A025455.P17512564624929628602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A280618 n : ℚ) / (A002828 (3 * n + 2) : ℚ)⌉

end

end A025455.P17512564624929628602

/-! ## A025455.P12056836379058086410

`A071367(n+1)%(A280618(n)+1)`
-/

namespace A025455.P12056836379058086410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071367 (n + 1)) (A280618 n + 1)

end

end A025455.P12056836379058086410

/-! ## A025455.P9228683494636098817

`A019431(A019431(n+3)*A280618(n))`
-/

namespace A025455.P9228683494636098817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019431 (A019431 (n + 3) * A280618 n).toNat

end

end A025455.P9228683494636098817

/-! ## A025455.P4493189592078398341

`ceil(A280618(n)/A280583(A280619(n+1)))`
-/

namespace A025455.P4493189592078398341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A280618 n : ℚ) / (A280583 (A280619 (n + 1)).toNat : ℚ)⌉

end

end A025455.P4493189592078398341

/-! ## A025455.P5493777098673038168

`A005369(A175362(A005843(n))^A175362(n))`
-/

namespace A025455.P5493777098673038168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 (SequenceMachineLib.roundAway ((A175362 (A005843 n).toNat : ℚ) ^ (A175362 n : ℤ))).toNat

end

end A025455.P5493777098673038168

/-! ## A025455.P7496903774406560984

`A320841(A133263(n))`
-/

namespace A025455.P7496903774406560984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A133263 n).toNat

end

end A025455.P7496903774406560984

/-! ## A025455.P668153961554505193

`A025456((n+1)^A025456(n+8))`
-/

namespace A025455.P668153961554505193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025456 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (A025456 (n + 8) : ℤ))).toNat

end

end A025455.P668153961554505193

/-! ## A025455.P360137246922011163

`A005369(A175362(n²)^A175362(n))`
-/

namespace A025455.P360137246922011163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 (SequenceMachineLib.roundAway ((A175362 (n ^ 2) : ℚ) ^ (A175362 n : ℤ))).toNat

end

end A025455.P360137246922011163

/-!
# A025456: Number of partitions of n into 3 positive cubes.

The programs for A025456, there is no canonical definition to state claims against.
-/

/-! ## A025456.P10844175641590817501

`A025447(n)-A025446(n)`
-/

namespace A025456.P10844175641590817501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025447 n - A025446 n

end

end A025456.P10844175641590817501

/-! ## A025456.P4907497453630555873

`A025447(n)-(A173677(n)-A025464(n))`
-/

namespace A025456.P4907497453630555873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025447 n - (A173677 n - A025464 n)

end

end A025456.P4907497453630555873

/-! ## A025456.P10118555470797456644

`A001221(A051344(n)%A175524(n+1)²+1)`
-/

namespace A025456.P10118555470797456644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.tmod (A051344 n) (A175524 (n + 1) ^ 2) + 1).toNat

end

end A025456.P10118555470797456644

/-! ## A025456.P7569039325799446872

`A320841(3+∑[n])`
-/

namespace A025456.P7569039325799446872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (3 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025456.P7569039325799446872

/-! ## A025456.P16628688843642029178

`A010057(A173682(A173677(n)^A051343(n)))`
-/

namespace A025456.P16628688843642029178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 (A173682 (SequenceMachineLib.roundAway ((A173677 n : ℚ) ^ (A051343 n : ℤ))).toNat).toNat

end

end A025456.P16628688843642029178

/-! ## A025456.P18390890191674842707

`A212295(A331845(3*(n+1))^A051344(n))`
-/

namespace A025456.P18390890191674842707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212295 (SequenceMachineLib.roundAway ((A331845 (3 * (n + 1)) : ℚ) ^ (A051344 n : ℤ))).toNat

end

end A025456.P18390890191674842707

/-!
# A025457: Number of partitions of n into 4 positive cubes.

The programs for A025457, there is no canonical definition to state claims against.
-/

/-! ## A025457.P17999689604192971875

`A025448(n)-A025447(n)`
-/

namespace A025457.P17999689604192971875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n - A025447 n

end

end A025457.P17999689604192971875

/-! ## A025457.P183988110523170029

`A025448(n)-(A025456(n)+A025446(n))`
-/

namespace A025457.P183988110523170029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n - (A025456 n + A025446 n)

end

end A025457.P183988110523170029

/-! ## A025457.P10512726216911726143

`A320841(A238531(n)+2+n)`
-/

namespace A025457.P10512726216911726143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A238531 n + 2 + (n : ℤ)).toNat

end

end A025457.P10512726216911726143

/-! ## A025457.P1705305921161989128

`A320841(A145018(n+1))%A000009(n)`
-/

namespace A025457.P1705305921161989128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320841 (A145018 (n + 1)).toNat) (A000009 n)

end

end A025457.P1705305921161989128

/-! ## A025457.P1514982310012397953

`A043545(n+2)*A320841(A145018(n+1))`
-/

namespace A025457.P1514982310012397953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (n + 2) * A320841 (A145018 (n + 1)).toNat

end

end A025457.P1514982310012397953

/-! ## A025457.P2628136320848635451

`A320841(A145018(n+1))-A000007(xor(1, n))`
-/

namespace A025457.P2628136320848635451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A145018 (n + 1)).toNat - A000007 (Nat.xor 1 n)

end

end A025457.P2628136320848635451

/-! ## A025457.P16808186457890953578

`A320841(A145018(n+1))-A000007(A007599(n))`
-/

namespace A025457.P16808186457890953578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A145018 (n + 1)).toNat - A000007 (A007599 n).toNat

end

end A025457.P16808186457890953578

/-! ## A025457.P5512593313585859415

`A320841(A145018(n+1))-A046920(A096281(n+1))`
-/

namespace A025457.P5512593313585859415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A145018 (n + 1)).toNat - A046920 (A096281 (n + 1)).toNat

end

end A025457.P5512593313585859415

/-!
# A025458: Number of partitions of n into 5 positive cubes.

The programs for A025458, there is no canonical definition to state claims against.
-/

/-! ## A025458.P8336791691131656975

`A025449(n)-A025448(n)`
-/

namespace A025458.P8336791691131656975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025449 n - A025448 n

end

end A025458.P8336791691131656975

/-! ## A025458.P9095634207302611687

`A320841(A133263(n)+3)`
-/

namespace A025458.P9095634207302611687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A133263 n + 3).toNat

end

end A025458.P9095634207302611687

/-! ## A025458.P18189143756544175171

`A320841(∑[n]+5)%A026351(n)`
-/

namespace A025458.P18189143756544175171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320841 (∑ j ∈ Finset.range (n + 1), f1 j + 5)) (A026351 n)

end

end A025458.P18189143756544175171

/-!
# A025459: Number of partitions of n into 6 positive cubes.

The programs for A025459, there is no canonical definition to state claims against.
-/

/-! ## A025459.P17295014732635077676

`A025450(n)-A025449(n)`
-/

namespace A025459.P17295014732635077676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n - A025449 n

end

end A025459.P17295014732635077676

/-! ## A025459.P4331994596426961403

`A025450(n)-(A025458(n)+A025448(n))`
-/

namespace A025459.P4331994596426961403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025450 n - (A025458 n + A025448 n)

end

end A025459.P4331994596426961403

/-! ## A025459.P12549498832865397344

`A025451(n)-(A025460(n)+A025449(n))`
-/

namespace A025459.P12549498832865397344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n - (A025460 n + A025449 n)

end

end A025459.P12549498832865397344

/-! ## A025459.P3824605305723837221

`A025451(n)-A025460(n)-A025449(A028310(n))`
-/

namespace A025459.P3824605305723837221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n - A025460 n - A025449 (A028310 n).toNat

end

end A025459.P3824605305723837221

/-! ## A025459.P3822977349971180608

`A320841(A184218(n+1)+7)`
-/

namespace A025459.P3822977349971180608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A184218 (n + 1) + 7).toNat

end

end A025459.P3822977349971180608

/-!
# A025460: Number of partitions of n into 7 positive cubes.

The programs for A025460, there is no canonical definition to state claims against.
-/

/-! ## A025460.P1439597319840578166

`A025451(n)-A025450(n)`
-/

namespace A025460.P1439597319840578166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n - A025450 n

end

end A025460.P1439597319840578166

/-! ## A025460.P13401995933590916855

`A025451(n)-(A025459(n)+A025449(n))`
-/

namespace A025460.P13401995933590916855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n - (A025459 n + A025449 n)

end

end A025460.P13401995933590916855

/-! ## A025460.P17782578207414822826

`A025452(n)-(A025461(n)+A025450(n))`
-/

namespace A025460.P17782578207414822826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n - (A025461 n + A025450 n)

end

end A025460.P17782578207414822826

/-! ## A025460.P3399712066615760989

`A025451(n)+A001489(A025459(n)+A025449(n))`
-/

namespace A025460.P3399712066615760989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n + A001489 (A025459 n + A025449 n).toNat

end

end A025460.P3399712066615760989

/-! ## A025460.P10686520676863046874

`A025451(n)-(A025448(n)+A025459(n)+A025458(n))`
-/

namespace A025460.P10686520676863046874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025451 n - (A025448 n + (A025459 n + A025458 n))

end

end A025460.P10686520676863046874

/-! ## A025460.P15773563052577727501

`A320841(7+∑[n])`
-/

namespace A025460.P15773563052577727501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (7 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A025460.P15773563052577727501

/-!
# A025461: Number of partitions of n into 8 positive cubes.

The programs for A025461, there is no canonical definition to state claims against.
-/

/-! ## A025461.P2877060751607660922

`A025452(n)-A025451(n)`
-/

namespace A025461.P2877060751607660922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n - A025451 n

end

end A025461.P2877060751607660922

/-! ## A025461.P14577396397892922335

`A025452(n)-(A025460(n)+A025450(n))`
-/

namespace A025461.P14577396397892922335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n - (A025460 n + A025450 n)

end

end A025461.P14577396397892922335

/-! ## A025461.P9452596579408945323

`A025453(n)-(A025462(n)+A025451(n))`
-/

namespace A025461.P9452596579408945323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 n - (A025462 n + A025451 n)

end

end A025461.P9452596579408945323

/-! ## A025461.P12511022281394686837

`A025452(A028310(n))+A001489(A025451(n))`
-/

namespace A025461.P12511022281394686837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 (A028310 n).toNat + A001489 (A025451 n).toNat

end

end A025461.P12511022281394686837

/-! ## A025461.P11141100642677256397

`A025452(n)-(A025460(n)+A025459(n)+A025449(n))`
-/

namespace A025461.P11141100642677256397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n - (A025460 n + (A025459 n + A025449 n))

end

end A025461.P11141100642677256397

/-! ## A025461.P4358934773713902214

`A025463(A158366(n+2))`
-/

namespace A025461.P4358934773713902214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025463 (A158366 (n + 2)).toNat

end

end A025461.P4358934773713902214

/-!
# A025462: Number of partitions of n into 9 positive cubes.

The programs for A025462, there is no canonical definition to state claims against.
-/

/-! ## A025462.P4158852948833076772

`A025453(n)-A025452(n)`
-/

namespace A025462.P4158852948833076772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 n - A025452 n

end

end A025462.P4158852948833076772

/-! ## A025462.P4318609313251263004

`A025453(n)-(A025461(n)+A025451(n))`
-/

namespace A025462.P4318609313251263004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 n - (A025461 n + A025451 n)

end

end A025462.P4318609313251263004

/-! ## A025462.P6406676335093178844

`A025454(n)-(A025463(n)+A025452(n))`
-/

namespace A025462.P6406676335093178844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n - (A025463 n + A025452 n)

end

end A025462.P6406676335093178844

/-! ## A025462.P1356990501234308439

`A025453(A028310(n))+A001489(A025452(n))`
-/

namespace A025462.P1356990501234308439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025453 (A028310 n).toNat + A001489 (A025452 n).toNat

end

end A025462.P1356990501234308439

/-! ## A025462.P16013881789155179027

`A000027(A025454(n)-A025463(n))-A025452(n)`
-/

namespace A025462.P16013881789155179027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A025454 n - A025463 n).toNat - A025452 n

end

end A025462.P16013881789155179027

/-! ## A025462.P12214510433940462738

`A025454(n)-A025463(n)-A025452(A028310(n))`
-/

namespace A025462.P12214510433940462738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n - A025463 n - A025452 (A028310 n).toNat

end

end A025462.P12214510433940462738

/-! ## A025462.P3884546342032997337

`p?[A320037(n+2)]%(A025463(n+1)+1)`
-/

namespace A025462.P3884546342032997337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320037 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A025463 (n + 1) + 1)

end

end A025462.P3884546342032997337

/-! ## A025462.P5584642934133667360

`A005408(A001399(3*n+1))%A147878(A025463(n+1)+1)`
-/

namespace A025462.P5584642934133667360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005408 (A001399 (3 * n + 1)).toNat) (A147878 (A025463 (n + 1) + 1).toNat)

end

end A025462.P5584642934133667360

/-! ## A025462.P10237882850438912300

`A001650(A265396(n+1)+1)%(A025463(n+1)+1)`
-/

namespace A025462.P10237882850438912300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001650 (A265396 (n + 1) + 1).toNat) (A025463 (n + 1) + 1)

end

end A025462.P10237882850438912300

/-! ## A025462.P2443456979339185639

`A118164(9*A025463(n+1)*A118164(n+2)+1)`
-/

namespace A025462.P2443456979339185639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118164 (9 * (A025463 (n + 1) * A118164 (n + 2)) + 1).toNat

end

end A025462.P2443456979339185639

/-!
# A025463: Number of partitions of n into 10 positive cubes.

The programs for A025463, there is no canonical definition to state claims against.
-/

/-! ## A025463.P14742655193907634574

`A025454(n)-A025453(n)`
-/

namespace A025463.P14742655193907634574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n - A025453 n

end

end A025463.P14742655193907634574

/-! ## A025463.P17974173511553922925

`A025454(n)-(A025462(n)+A025452(n))`
-/

namespace A025463.P17974173511553922925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n - (A025462 n + A025452 n)

end

end A025463.P17974173511553922925

/-! ## A025463.P13854753938729061121

`A025454(A028310(n))+A001489(A025453(n))`
-/

namespace A025463.P13854753938729061121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 (A028310 n).toNat + A001489 (A025453 n).toNat

end

end A025463.P13854753938729061121

/-! ## A025463.P3801765841980542266

`A025454(n)+A001489(A025462(n)+A025452(n))`
-/

namespace A025463.P3801765841980542266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n + A001489 (A025462 n + A025452 n).toNat

end

end A025463.P3801765841980542266

/-! ## A025463.P8072937357366065457

`A025454(n)-(A025451(n)+A025462(n)+A025461(n))`
-/

namespace A025463.P8072937357366065457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n - (A025451 n + (A025462 n + A025461 n))

end

end A025463.P8072937357366065457

/-! ## A025463.P9820868452975696027

`A025454(n)-(A025452(n)-A025462(n)*A057428(n))`
-/

namespace A025463.P9820868452975696027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n - (A025452 n - A025462 n * A057428 n)

end

end A025463.P9820868452975696027

/-!
# A025464: Number of partitions of n into 2 distinct nonnegative cubes.

The programs for A025464, there is no canonical definition to state claims against.
-/

/-! ## A025464.P5011860782207640975

`floor(A173677(n)/2)`
-/

namespace A025464.P5011860782207640975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A173677 n : ℚ) / 2⌋

end

end A025464.P5011860782207640975

/-! ## A025464.P682517086966461812

`A173677(n)-A025446(n)`
-/

namespace A025464.P682517086966461812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173677 n - A025446 n

end

end A025464.P682517086966461812

/-! ## A025464.P6680083579210911218

`A054861(row(A173677(n)²)+1)`
-/

namespace A025464.P6680083579210911218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054861 (SequenceMachineLib.triRow (A173677 n ^ 2).toNat + 1)

end

end A025464.P6680083579210911218

/-! ## A025464.P936428755589163486

`A004526(A173677(n)+2*n)-n`
-/

namespace A025464.P936428755589163486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A173677 n + (2 * n : ℤ)).toNat - (n : ℤ)

end

end A025464.P936428755589163486

/-! ## A025464.P2902587403420044464

`A025446(n)-A010057(A008574(n))`
-/

namespace A025464.P2902587403420044464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025446 n - A010057 (A008574 n).toNat

end

end A025464.P2902587403420044464

/-! ## A025464.P14309273351888591052

`A341996(A173677(n)^(A029837(n+2)+1))`
-/

namespace A025464.P14309273351888591052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341996 (SequenceMachineLib.roundAway ((A173677 n : ℚ) ^ (A029837 (n + 2) + 1 : ℤ))).toNat

end

end A025464.P14309273351888591052

/-! ## A025464.P17962254122816626514

`A284265(A173677(n)^A038548(n+1))`
-/

namespace A025464.P17962254122816626514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284265 (SequenceMachineLib.roundAway ((A173677 n : ℚ) ^ (A038548 (n + 1) : ℤ))).toNat

end

end A025464.P17962254122816626514

/-! ## A025464.P12845953264676937176

`1-A010057(n*A175362(n))`
-/

namespace A025464.P12845953264676937176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010057 ((n : ℤ) * A175362 n).toNat

end

end A025464.P12845953264676937176

/-! ## A025464.P911381360094050248

`A000045(A331845(n))%A040000(n)`
-/

namespace A025464.P911381360094050248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 (A331845 n).toNat) (A040000 n)

end

end A025464.P911381360094050248

/-! ## A025464.P14084611364184389578

`A010051(gcd(n²-n, A173677(n)))`
-/

namespace A025464.P14084611364184389578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (Int.gcd ((n ^ 2 : ℤ) - (n : ℤ)) (A173677 n))

end

end A025464.P14084611364184389578

/-! ## A025464.P11941307969415291141

`A000005((n+1)²)%A173677(n)!`
-/

namespace A025464.P11941307969415291141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000005 ((n + 1) ^ 2)) (Nat.factorial (A173677 n).toNat : ℤ)

end

end A025464.P11941307969415291141

/-! ## A025464.P13320651162671793071

`C(A290054(∑[n+3]), 2)`
-/

namespace A025464.P13320651162671793071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A290054 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat 2

end

end A025464.P13320651162671793071

/-! ## A025464.P1606204397160715379

`A280618(A290054(∑[n+3]))`
-/

namespace A025464.P1606204397160715379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280618 (A290054 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A025464.P1606204397160715379

/-! ## A025464.P17889136323378230724

`A001222(A290054(∑[n+3])!)`
-/

namespace A025464.P17889136323378230724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Nat.factorial (A290054 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat)

end

end A025464.P17889136323378230724

/-! ## A025464.P16681244500008135932

`A025465(A096582(n+1))`
-/

namespace A025464.P16681244500008135932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025465 (A096582 (n + 1)).toNat

end

end A025464.P16681244500008135932

/-! ## A025464.P10136955020142135435

`A101665(A101665(n²)*A331845(n))`
-/

namespace A025464.P10136955020142135435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101665 (A101665 (n ^ 2) * A331845 n).toNat

end

end A025464.P10136955020142135435

/-!
# A025465: Number of partitions of n into 3 distinct nonnegative cubes.

The programs for A025465, there is no canonical definition to state claims against.
-/

/-! ## A025465.P11538013970265408909

`A025468(n)+A025469(n)`
-/

namespace A025465.P11538013970265408909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 n + A025469 n

end

end A025465.P11538013970265408909

/-! ## A025465.P3822839180153614019

`A124764(A051343(n)²)`
-/

namespace A025465.P3822839180153614019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124764 (A051343 n ^ 2).toNat

end

end A025465.P3822839180153614019

/-! ## A025465.P6388882055362814278

`A022846(∑{d}[A051343(n), A072819(#)])%2`
-/

namespace A025465.P6388882055362814278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051343 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022846 (∑ d ∈ Nat.divisors (f1 n).natAbs, A072819 d).toNat) 2

end

end A025465.P6388882055362814278

/-! ## A025465.P13415755978688171119

`A000035(C(A331845(n), 2))`
-/

namespace A025465.P13415755978688171119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (Nat.choose (A331845 n).toNat 2)

end

end A025465.P13415755978688171119

/-! ## A025465.P4955614502317889684

`A008683(A002998(A331845(n)+2))+1`
-/

namespace A025465.P4955614502317889684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A002998 (A331845 n + 2).toNat).toNat + 1

end

end A025465.P4955614502317889684

/-! ## A025465.P10821588182677896332

`A025464(A096582(n+1))`
-/

namespace A025465.P10821588182677896332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025464 (A096582 (n + 1)).toNat

end

end A025465.P10821588182677896332

/-! ## A025465.P15365013733407052786

`∑{e}[A261348(A331845(n)²+3), #]`
-/

namespace A025465.P15365013733407052786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261348 (A331845 n ^ 2 + 3).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A025465.P15365013733407052786

/-! ## A025465.P3996794577242964459

`ceil((∑{e}[A054662(A331845(n)+1), #]-2)/8)`
-/

namespace A025465.P3996794577242964459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054662 (A331845 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ) - 2 : ℚ) / 8⌉

end

end A025465.P3996794577242964459

/-! ## A025465.P979367239933851237

`A001222(ceil(((A331845(n)+1)!-2)/8)+1)`
-/

namespace A025465.P979367239933851237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (⌈((Nat.factorial (A331845 n + 1).toNat : ℤ) - 2 : ℚ) / 8⌉ + 1).toNat

end

end A025465.P979367239933851237

/-! ## A025465.P7737037581067627029

`A032022(A032021(A331845(n))²)`
-/

namespace A025465.P7737037581067627029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032022 (A032021 (A331845 n).toNat ^ 2).toNat

end

end A025465.P7737037581067627029

/-!
# A025466: Number of partitions of n into 4 distinct nonnegative cubes.

The programs for A025466, there is no canonical definition to state claims against.
-/

/-! ## A025466.P9003907809355200507

`A269723(A331845(n)²)`
-/

namespace A025466.P9003907809355200507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269723 (A331845 n ^ 2).toNat

end

end A025466.P9003907809355200507

/-! ## A025466.P13820793652632896933

`A033665(or(9, A331845(n)))`
-/

namespace A025466.P13820793652632896933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033665 (Int.lor 9 (A331845 n)).toNat

end

end A025466.P13820793652632896933

/-! ## A025466.P16773117047537402081

`A086014(lcm(38, A331845(n)))`
-/

namespace A025466.P16773117047537402081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086014 (Int.lcm 38 (A331845 n))

end

end A025466.P16773117047537402081

/-! ## A025466.P6035078058670609011

`A055483(A092110(n+1))%A110592(A331845(n))`
-/

namespace A025466.P6035078058670609011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055483 (A092110 (n + 1)).toNat) (A110592 (A331845 n).toNat)

end

end A025466.P6035078058670609011

/-! ## A025466.P15170030204211601907

`A025427(A331845(n)²)`
-/

namespace A025466.P15170030204211601907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025427 (A331845 n ^ 2).toNat

end

end A025466.P15170030204211601907

/-! ## A025466.P3024980478215820796

`A131852(A331845(n)²)`
-/

namespace A025466.P3024980478215820796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131852 (A331845 n ^ 2).toNat

end

end A025466.P3024980478215820796

/-! ## A025466.P9389522100448560870

`A269528(17*A331845(n))`
-/

namespace A025466.P9389522100448560870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269528 (17 * A331845 n).toNat

end

end A025466.P9389522100448560870

/-! ## A025466.P16385237504759436555

`A011646(or(11, A331845(n)))`
-/

namespace A025466.P16385237504759436555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 (Int.lor 11 (A331845 n)).toNat

end

end A025466.P16385237504759436555

/-! ## A025466.P14259504849635732739

`A002266(A331845(n)²)%2`
-/

namespace A025466.P14259504849635732739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002266 (A331845 n ^ 2).toNat) 2

end

end A025466.P14259504849635732739

/-! ## A025466.P6954454276171430210

`A030190(A331845(n)²+19)`
-/

namespace A025466.P6954454276171430210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030190 (A331845 n ^ 2 + 19).toNat

end

end A025466.P6954454276171430210

/-! ## A025466.P16244962912441452487

`∑{e}[A261348(A331845(n)+1), #]`
-/

namespace A025466.P16244962912441452487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261348 (A331845 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A025466.P16244962912441452487

/-! ## A025466.P12007986291647335043

`(A287996(A331845(n)+1)+1)%3`
-/

namespace A025466.P12007986291647335043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287996 (A331845 n + 1).toNat + 1) 3

end

end A025466.P12007986291647335043

/-!
# A025467: Expansion of 1/((1-2*x)*(1-3*x)*(1-4*x)*(1-8*x)).

The programs for A025467, the canonical program `A025467.P9708826209833724043` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025467 has offset 0).

The definition of A025467 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+98x^2-232x^3+192x^4))` (program `A025467.P9708826209833724043`, by `A025467.P9708826209833724043.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025467.P9708826209833724043

`ogf(1/(1-17x+98x^2-232x^3+192x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025467

/-- `ogf(1/(1-17x+98x^2-232x^3+192x^4))` -/
def P9708826209833724043.Spec : Prop :=
  ∀ n, P9708826209833724043.a n = A025467 n

theorem P9708826209833724043.correct : P9708826209833724043.Spec := by
  intro n
  simp only [A025467]

end A025467

/-! ## A025467.P13163638083689121556

`(8^(n+3)-15*4^(n+3)+24*3^(n+3)-10*2^(n+3))/120`
-/

namespace A025467.P13163638083689121556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 3) : ℤ) - (15 * 4 ^ (n + 3) : ℤ) + (24 * 3 ^ (n + 3) : ℤ) - (10 * 2 ^ (n + 3) : ℤ) : ℚ) / 120

end

end A025467.P13163638083689121556

namespace A025467

/-- `(8^(n+3)-15*4^(n+3)+24*3^(n+3)-10*2^(n+3))/120` -/
def P13163638083689121556.Spec : Prop :=
  ∀ n, P13163638083689121556.a n = (A025467 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13163638083689121556.correct : P13163638083689121556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025467, Nat.add_sub_cancel, A025467.P13163638083689121556.a, A025467.P9708826209833724043.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A025467

/-! ## A025467.P6397078373021477699

`A016849(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A025467.P6397078373021477699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016849 n + 2 * a (n - 1)

end

end A025467.P6397078373021477699

namespace A025467

/-- `A016849(n)+2*a(n-1)` -/
def P6397078373021477699.Spec : Prop :=
  ∀ n, P6397078373021477699.a n = A025467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6397078373021477699.correct : P6397078373021477699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025467] [A025467.P6397078373021477699.a, A025467.P9708826209833724043.a] [A016849, A016849.P812462295059179210.a]

end A025467

/-! ## A025467.P11446630686092174844

`A016277(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A025467.P11446630686092174844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016277 n + 4 * a (n - 1)

end

end A025467.P11446630686092174844

namespace A025467

/-- `A016277(n)+4*a(n-1)` -/
def P11446630686092174844.Spec : Prop :=
  ∀ n, P11446630686092174844.a n = A025467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11446630686092174844.correct : P11446630686092174844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025467] [A025467.P11446630686092174844.a, A025467.P9708826209833724043.a] [A016277, A016277.P16052130479154128871.a]

end A025467

/-! ## A025467.P10816410324641987217

`∑[A027650(n)]+8*a(n-1)` with `a(0)=1`
-/

namespace A025467.P10816410324641987217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8 * a (n - 1)

end

end A025467.P10816410324641987217

namespace A025467

/-- `∑[A027650(n)]+8*a(n-1)` -/
def P10816410324641987217.Spec : Prop :=
  ∀ n, P10816410324641987217.a n = A025467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10816410324641987217.correct : P10816410324641987217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025467] [A025467.P10816410324641987217.f1, A025467.P10816410324641987217.a, A025467.P9708826209833724043.a] [A027650, A027650.P18314882017031302540.a]

end A025467

/-! ## A025467.P2196152833271854510

`2*A016277(n)-A016269(n)`
-/

namespace A025467.P2196152833271854510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016277 n - A016269 n

end

end A025467.P2196152833271854510

namespace A025467

/-- `2*A016277(n)-A016269(n)` -/
def P2196152833271854510.Spec : Prop :=
  ∀ n, P2196152833271854510.a n = A025467 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2196152833271854510.correct : P2196152833271854510.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025467, Nat.add_sub_cancel, A025467.P2196152833271854510.a, A025467.P9708826209833724043.a, A016269, A016269.P629723056826128420.a, A016277, A016277.P16052130479154128871.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 98, -232, 192] [1] [1, -17, 98, -232, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 46, -48] [1, -4] [1, -17, 98, -232, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025467

/-! ## A025467.P2348704019791796682

`3*a(n-1)+∑[A171476(n)]*A000079(n)` with `a(0)=1`
-/

namespace A025467.P2348704019791796682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171476 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A025467.P2348704019791796682

namespace A025467

/-- `3*a(n-1)+∑[A171476(n)]*A000079(n)` -/
def P2348704019791796682.Spec : Prop :=
  ∀ n, P2348704019791796682.a n = A025467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2348704019791796682.correct : P2348704019791796682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025467] [A025467.P2348704019791796682.f1, A025467.P2348704019791796682.a, A025467.P9708826209833724043.a] [A000079, A000079.P10855139691139572931.a, A171476, A171476.P12288369302507439789.a]

end A025467

/-! ## A025467.P9466226651009552593

`3*a(n-1)+A000079(n)*A006095(n+2)` with `a(0)=1`
-/

namespace A025467.P9466226651009552593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + A000079 n * A006095 (n + 2)

end

end A025467.P9466226651009552593

namespace A025467

/-- `3*a(n-1)+A000079(n)*A006095(n+2)` -/
def P9466226651009552593.Spec : Prop :=
  ∀ n, P9466226651009552593.a n = A025467 n

end A025467

/-! ## A025467.P14553752121929292100

`Δ[A006096(n+3)-A021044(n)]`
-/

namespace A025467.P14553752121929292100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006096 (n + 3) - A021044 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025467.P14553752121929292100

namespace A025467

/-- `Δ[A006096(n+3)-A021044(n)]` -/
def P14553752121929292100.Spec : Prop :=
  ∀ n, P14553752121929292100.a n = A025467 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14553752121929292100.correct : P14553752121929292100.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025467, Nat.add_sub_cancel, A025467.P14553752121929292100.f1, A025467.P14553752121929292100.a, A025467.P9708826209833724043.a, A006096, A006096.P6894611748865664046.a, A021044, A021044.P7725288055420087983.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 98, -232, 192] [1, -15, 70, -120, 64] [1, -32, 423, -3012, 12636, -31968, 47552, -37888, 12288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 3 = m by omega, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 3 = m + 5 by omega, show m + 9 - 3 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega, show m + 11 - 3 = m + 8 by omega, show m + 12 - 3 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -14, 59, -94, 48] [1, -18, 112, -288, 256] [1, -32, 423, -3012, 12636, -31968, 47552, -37888, 12288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -15, 70, -120, 64] [1, -17, 98, -232, 192] [1, -32, 423, -3012, 12636, -31968, 47552, -37888, 12288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 59, -94, 48] [1, -18, 112, -288, 256] [1, -32, 423, -3012, 12636, -31968, 47552, -37888, 12288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 70, -120, 64] [1, -17, 98, -232, 192] [1, -32, 423, -3012, 12636, -31968, 47552, -37888, 12288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025467

/-! ## A025467.P1486324403801751889

`A016290(n+1)-A016277(n+1)`
-/

namespace A025467.P1486324403801751889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016290 (n + 1) - A016277 (n + 1)

end

end A025467.P1486324403801751889

namespace A025467

/-- `A016290(n+1)-A016277(n+1)` -/
def P1486324403801751889.Spec : Prop :=
  ∀ n, P1486324403801751889.a n = A025467 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1486324403801751889.correct : P1486324403801751889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025467, Nat.add_sub_cancel, A025467.P1486324403801751889.a, A025467.P9708826209833724043.a, A016277, A016277.P16052130479154128871.a, A016290, A016290.P7348309858514203977.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 98, -232, 192] [1] [1, -17, 98, -232, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 56, -64] [1, -3] [1, -17, 98, -232, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 46, -48] [1, -4] [1, -17, 98, -232, 192] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025467

/-!
# A025468: a(n) is the number of partitions of n into 2 distinct positive cubes.

The programs for A025468, there is no canonical definition to state claims against.
-/

/-! ## A025468.P1142491440684021486

`A025465(n)-A025469(n)`
-/

namespace A025468.P1142491440684021486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025465 n - A025469 n

end

end A025468.P1142491440684021486

/-! ## A025468.P10733061283421857540

`floor(A280618(n)/2)`
-/

namespace A025468.P10733061283421857540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A280618 n : ℚ) / 2⌋

end

end A025468.P10733061283421857540

/-! ## A025468.P8537851603485745700

`floor(A175362(n)/7)`
-/

namespace A025468.P8537851603485745700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A175362 n : ℚ) / 7⌋

end

end A025468.P8537851603485745700

/-! ## A025468.P14812071257718083075

`A219198(A175362(n)+1)`
-/

namespace A025468.P14812071257718083075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219198 ((A175362 n + 1).toNat + 17)

end

end A025468.P14812071257718083075

/-! ## A025468.P2307572047306166279

`A264595(A175362(n)+2)`
-/

namespace A025468.P2307572047306166279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264595 (A175362 n + 2).toNat

end

end A025468.P2307572047306166279

/-! ## A025468.P4868122355705613326

`A288166(A175362(n)+2)`
-/

namespace A025468.P4868122355705613326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288166 (A175362 n + 2).toNat

end

end A025468.P4868122355705613326

/-! ## A025468.P7936802720194467480

`A297330(A175362(n)+4)`
-/

namespace A025468.P7936802720194467480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297330 (A175362 n + 4).toNat

end

end A025468.P7936802720194467480

/-! ## A025468.P15284223596711518635

`A280618(n)-A025455(n)`
-/

namespace A025468.P15284223596711518635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280618 n - A025455 n

end

end A025468.P15284223596711518635

/-! ## A025468.P1296403496398816832

`A025446(n)*A373971(n)`
-/

namespace A025468.P1296403496398816832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025446 n * A373971 n

end

end A025468.P1296403496398816832

/-! ## A025468.P17027377594546967515

`A025455(n)*A373971(n)`
-/

namespace A025468.P17027377594546967515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025455 n * A373971 n

end

end A025468.P17027377594546967515

/-! ## A025468.P13633042438492961166

`min(A025455(n), A025464(n))`
-/

namespace A025468.P13633042438492961166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A025455 n) (A025464 n)

end

end A025468.P13633042438492961166

/-! ## A025468.P13110500292902584904

`min(A025455(n), A025465(n))`
-/

namespace A025468.P13110500292902584904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A025455 n) (A025465 n)

end

end A025468.P13110500292902584904

/-! ## A025468.P235412963790355315

`val(A038243(A175362(n)²), 2)`
-/

namespace A025468.P235412963790355315
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A038243 (A175362 n ^ 2).toNat).toNat 2

end

end A025468.P235412963790355315

/-! ## A025468.P8089638942591382267

`A025464(n*(A010057(n)+1))`
-/

namespace A025468.P8089638942591382267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025464 ((n : ℤ) * (A010057 n + 1)).toNat

end

end A025468.P8089638942591382267

/-! ## A025468.P3173855400822179836

`A025455(A010057(4*n)+n)`
-/

namespace A025468.P3173855400822179836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025455 (A010057 (4 * n) + (n : ℤ)).toNat

end

end A025468.P3173855400822179836

/-! ## A025468.P2354700801569195333

`A071367(n+1)%A280618(n)!`
-/

namespace A025468.P2354700801569195333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071367 (n + 1)) (Nat.factorial (A280618 n).toNat : ℤ)

end

end A025468.P2354700801569195333

/-! ## A025468.P8331458874877631290

`C(A280618(n), A280583(A280619(n+1)))`
-/

namespace A025468.P8331458874877631290
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A280618 n).toNat (A280583 (A280619 (n + 1)).toNat).toNat

end

end A025468.P8331458874877631290

/-! ## A025468.P15872749581716134316

`char[A191367(n+1)]`
-/

namespace A025468.P15872749581716134316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191367 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A025468.P15872749581716134316

/-! ## A025468.P7617872097480111355

`A025464(n-A025464(n²))`
-/

namespace A025468.P7617872097480111355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025464 ((n : ℤ) - A025464 (n ^ 2)).toNat

end

end A025468.P7617872097480111355

/-!
# A025469: Number of partitions of n into 3 distinct positive cubes.

The programs for A025469, there is no canonical definition to state claims against.
-/

/-! ## A025469.P17312825901142418188

`A025465(n)-A025468(n)`
-/

namespace A025469.P17312825901142418188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025465 n - A025468 n

end

end A025469.P17312825901142418188

/-! ## A025469.P4219080958658912209

`A339728(n+1)%A291985(A051344(n))`
-/

namespace A025469.P4219080958658912209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A339728 (n + 1)) (A291985 (A051344 n).toNat)

end

end A025469.P4219080958658912209

/-! ## A025469.P10199005170587345246

`char[A024975(A308641(n+1))]`
-/

namespace A025469.P10199005170587345246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (A308641 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A025469.P10199005170587345246

/-! ## A025469.P3650348246260765726

`A129298(A331845(n)+1)%3`
-/

namespace A025469.P3650348246260765726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129298 (A331845 n + 1).toNat) 3

end

end A025469.P3650348246260765726

/-! ## A025469.P6964389056548165157

`A089809(A167499(A331845(n)))`
-/

namespace A025469.P6964389056548165157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089809 (A167499 (A331845 n).toNat).toNat

end

end A025469.P6964389056548165157

/-! ## A025469.P15599380535499662206

`char[A024975(A058282(3*n))]`
-/

namespace A025469.P15599380535499662206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (A058282 (3 * n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A025469.P15599380535499662206

/-! ## A025469.P5445510818983989769

`and(A025466(n), A310394(A022144(n)))`
-/

namespace A025469.P5445510818983989769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A025466 n) (A310394 (A022144 n).toNat)

end

end A025469.P5445510818983989769

/-! ## A025469.P11847415164034772341

`A025441(A051344(n)!)`
-/

namespace A025469.P11847415164034772341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025441 (Nat.factorial (A051344 n).toNat)

end

end A025469.P11847415164034772341

/-! ## A025469.P9779479408670790341

`A160351(A051344(n)!)`
-/

namespace A025469.P9779479408670790341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160351 (Nat.factorial (A051344 n).toNat)

end

end A025469.P9779479408670790341

/-! ## A025469.P16022333654312789459

`A211159(A051344(n)!)`
-/

namespace A025469.P16022333654312789459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211159 (Nat.factorial (A051344 n).toNat)

end

end A025469.P16022333654312789459

/-! ## A025469.P4715796028317998846

`A025465(3^A051344(n))`
-/

namespace A025469.P4715796028317998846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025465 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A051344 n : ℤ))).toNat

end

end A025469.P4715796028317998846

/-! ## A025469.P15356682057569262442

`val(A005555(A175365(n)), 4)`
-/

namespace A025469.P15356682057569262442
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A005555 (A175365 n).toNat).toNat 4

end

end A025469.P15356682057569262442

/-! ## A025469.P13348768906453623061

`∏{e}[A287996(A331845(n)+1)+1, #+1]%2`
-/

namespace A025469.P13348768906453623061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287996 (A331845 n + 1).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)) % 2

end

end A025469.P13348768906453623061

/-! ## A025469.P17645008437354938898

`A331845(xor(5, A006456(A331845(n))))`
-/

namespace A025469.P17645008437354938898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331845 (Int.xor 5 (A006456 (A331845 n).toNat)).toNat

end

end A025469.P17645008437354938898

/-! ## A025469.P10627332311183741700

`A033665(A331845(n)²)`
-/

namespace A025469.P10627332311183741700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033665 (A331845 n ^ 2).toNat

end

end A025469.P10627332311183741700

/-!
# A025470: Expansion of 1/((1-2*x)*(1-3*x)*(1-4*x)*(1-9*x)).

The programs for A025470, the canonical program `A025470.P3762775551998040454` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025470 has offset 0).

The definition of A025470 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+107x^2-258x^3+216x^4))` (program `A025470.P3762775551998040454`, by `A025470.P3762775551998040454.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A025470.P11896757110784141117

`3^(n+1)-2^(n+1)+13*a(n-1)-36*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A025470.P11896757110784141117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 13 * a (n - 1) - 36 * a (n - 2)

end

end A025470.P11896757110784141117

namespace A025470

/-- `3^(n+1)-2^(n+1)+13*a(n-1)-36*a(n-2)` -/
def P11896757110784141117.Spec : Prop :=
  ∀ n, P11896757110784141117.a n = A025470 n

/-- Found by the tactic `generating_function`. -/
theorem P11896757110784141117.correct : P11896757110784141117.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025470, Nat.add_sub_cancel, A025470.P11896757110784141117.a, A025470.P3762775551998040454.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A025470

/-! ## A025470.P3762775551998040454

`ogf(1/(1-18x+107x^2-258x^3+216x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025470

/-- `ogf(1/(1-18x+107x^2-258x^3+216x^4))` -/
def P3762775551998040454.Spec : Prop :=
  ∀ n, P3762775551998040454.a n = A025470 n

theorem P3762775551998040454.correct : P3762775551998040454.Spec := by
  intro n
  simp only [A025470]

end A025470

/-! ## A025470.P10628219247439643579

`A016269(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A025470.P10628219247439643579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016269 n + 9 * a (n - 1)

end

end A025470.P10628219247439643579

namespace A025470

/-- `A016269(n)+9*a(n-1)` -/
def P10628219247439643579.Spec : Prop :=
  ∀ n, P10628219247439643579.a n = A025470 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10628219247439643579.correct : P10628219247439643579.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025470] [A025470.P10628219247439643579.a, A025470.P3762775551998040454.a] [A016269, A016269.P629723056826128420.a]

end A025470

/-! ## A025470.P17012115351447230686

`a(n-1)+A016909(n)+a(n-1)` with `a(0)=1`
-/

namespace A025470.P17012115351447230686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016909 n + a (n - 1))

end

end A025470.P17012115351447230686

namespace A025470

/-- `a(n-1)+A016909(n)+a(n-1)` -/
def P17012115351447230686.Spec : Prop :=
  ∀ n, P17012115351447230686.a n = A025470 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17012115351447230686.correct : P17012115351447230686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025470] [A025470.P17012115351447230686.a, A025470.P3762775551998040454.a] [A016909, A016909.P4694015933510336226.a]

end A025470

/-! ## A025470.P12451241757646841838

`A021084(n)+A021379(n)-A021048(n)`
-/

namespace A025470.P12451241757646841838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021084 n + (A021379 n - A021048 n)

end

end A025470.P12451241757646841838

namespace A025470

/-- `A021084(n)+A021379(n)-A021048(n)` -/
def P12451241757646841838.Spec : Prop :=
  ∀ n, P12451241757646841838.a n = A025470 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12451241757646841838.correct : P12451241757646841838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025470, Nat.add_sub_cancel, A025470.P12451241757646841838.a, A025470.P3762775551998040454.a, A021048, A021048.P10855668712314099658.a, A021084, A021084.P18326648266188707244.a, A021379, A021379.P12839643759343790784.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -258, 216] [1, -15, 65, -105, 54] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -16, 79, -156, 108] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -17, 93, -207, 162] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 65, -105, 54] [1, -18, 107, -258, 216] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025470

/-! ## A025470.P15464673047462025394

`A025933(n)+A025933(n)-A025961(n)`
-/

namespace A025470.P15464673047462025394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025933 n + (A025933 n - A025961 n)

end

end A025470.P15464673047462025394

namespace A025470

/-- `A025933(n)+A025933(n)-A025961(n)` -/
def P15464673047462025394.Spec : Prop :=
  ∀ n, P15464673047462025394.a n = A025470 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15464673047462025394.correct : P15464673047462025394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025470, Nat.add_sub_cancel, A025470.P15464673047462025394.a, A025470.P3762775551998040454.a, A025933, A025933.P2437984052192019539.a, A025961, A025961.P4097358069495997664.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -258, 216] [1, -19, 121, -309, 270] [1, -37, 570, -4778, 23897, -73245, 134748, -136404, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 137, -382, 360] [1, -17, 93, -207, 162] [1, -37, 570, -4778, 23897, -73245, 134748, -136404, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 121, -309, 270] [1, -18, 107, -258, 216] [1, -37, 570, -4778, 23897, -73245, 134748, -136404, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025470

/-! ## A025470.P5646722474696438262

`Δ[A021084(n)-A021048(n)]`
-/

namespace A025470.P5646722474696438262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021084 n - A021048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025470.P5646722474696438262

namespace A025470

/-- `Δ[A021084(n)-A021048(n)]` -/
def P5646722474696438262.Spec : Prop :=
  ∀ n, P5646722474696438262.a n = A025470 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5646722474696438262.correct : P5646722474696438262.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025470, Nat.add_sub_cancel, A025470.P5646722474696438262.f1, A025470.P5646722474696438262.a, A025470.P3762775551998040454.a, A021048, A021048.P10855668712314099658.a, A021084, A021084.P18326648266188707244.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -258, 216] [1, -15, 65, -105, 54] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 77, -134, 72] [1, -17, 93, -207, 162] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -15, 65, -105, 54] [1, -18, 107, -258, 216] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -17, 93, -207, 162] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 65, -105, 54] [1, -18, 107, -258, 216] [1, -33, 442, -3138, 12985, -32217, 46908, -36612, 11664] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025470

/-! ## A025470.P17906184100463512711

`Δ[A021379(n)-A021084(n)]`
-/

namespace A025470.P17906184100463512711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021379 n - A021084 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A025470.P17906184100463512711

namespace A025470

/-- `Δ[A021379(n)-A021084(n)]` -/
def P17906184100463512711.Spec : Prop :=
  ∀ n, P17906184100463512711.a n = A025470 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17906184100463512711.correct : P17906184100463512711.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025470, Nat.add_sub_cancel, A025470.P17906184100463512711.f1, A025470.P17906184100463512711.a, A025470.P3762775551998040454.a, A021084, A021084.P18326648266188707244.a, A021379, A021379.P12839643759343790784.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -258, 216] [1, -16, 77, -134, 72] [1, -34, 472, -3490, 15067, -38956, 58908, -47520, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 91, -183, 108] [1, -17, 92, -196, 144] [1, -34, 472, -3490, 15067, -38956, 58908, -47520, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -16, 77, -134, 72] [1, -18, 107, -258, 216] [1, -34, 472, -3490, 15067, -38956, 58908, -47520, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 91, -183, 108] [1, -17, 92, -196, 144] [1, -34, 472, -3490, 15067, -38956, 58908, -47520, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 77, -134, 72] [1, -18, 107, -258, 216] [1, -34, 472, -3490, 15067, -38956, 58908, -47520, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025470

/-! ## A025470.P16882181356862435137

`2*A025933(n)-A025961(n)`
-/

namespace A025470.P16882181356862435137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025933 n - A025961 n

end

end A025470.P16882181356862435137

namespace A025470

/-- `2*A025933(n)-A025961(n)` -/
def P16882181356862435137.Spec : Prop :=
  ∀ n, P16882181356862435137.a n = A025470 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16882181356862435137.correct : P16882181356862435137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025470, Nat.add_sub_cancel, A025470.P16882181356862435137.a, A025470.P3762775551998040454.a, A025933, A025933.P2437984052192019539.a, A025961, A025961.P4097358069495997664.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -258, 216] [1, -19, 121, -309, 270] [1, -37, 570, -4778, 23897, -73245, 134748, -136404, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 137, -382, 360] [1, -17, 93, -207, 162] [1, -37, 570, -4778, 23897, -73245, 134748, -136404, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 121, -309, 270] [1, -18, 107, -258, 216] [1, -37, 570, -4778, 23897, -73245, 134748, -136404, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025470

/-! ## A025470.P12527817410304014813

`A016291(n+1)-A016278(n+1)`
-/

namespace A025470.P12527817410304014813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016291 (n + 1) - A016278 (n + 1)

end

end A025470.P12527817410304014813

namespace A025470

/-- `A016291(n+1)-A016278(n+1)` -/
def P12527817410304014813.Spec : Prop :=
  ∀ n, P12527817410304014813.a n = A025470 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12527817410304014813.correct : P12527817410304014813.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A025470, Nat.add_sub_cancel, A025470.P12527817410304014813.a, A025470.P3762775551998040454.a, A016278, A016278.P17667329446787708800.a, A016291, A016291.P9334884809034888499.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 107, -258, 216] [1] [1, -18, 107, -258, 216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 62, -72] [1, -3] [1, -18, 107, -258, 216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 51, -54] [1, -4] [1, -18, 107, -258, 216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A025470

/-!
# A025471: Position of 5^n among the powers of primes (A000961).

The programs for A025471, the canonical program `A025471.P13068643471398560519` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025471 has offset 0).

The definition of A025471 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A065515, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A025471.P13068643471398560519

`A065515(5^n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A025471

/-- `A065515(5^n)` -/
def P13068643471398560519.Spec : Prop :=
  ∀ n, P13068643471398560519.a n = A025471 n

theorem P13068643471398560519.correct : P13068643471398560519.Spec := by
  intro n
  simp only [A025471]

end A025471

/-! ## A025471.P11855195682091267985

`A025528(5^n)+1`
-/

namespace A025471.P11855195682091267985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (5 ^ n) + 1

end

end A025471.P11855195682091267985

namespace A025471

/-- `A025528(5^n)+1` -/
def P11855195682091267985.Spec : Prop :=
  ∀ n, P11855195682091267985.a n = A025471 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11855195682091267985.correct : P11855195682091267985.Spec := by
  sequence_tactic Tactics.offset_window_closers [A025471] [A025471.P11855195682091267985.a, A025471.P13068643471398560519.a] []

end A025471

/-! ## A025471.P15734682509315041470

`lt[5%A007947(A000961(n+1)), 1]+1`
-/

namespace A025471.P15734682509315041470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 5 (A007947 (A000961 (n + 1)).toNat)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A025471.P15734682509315041470

namespace A025471

/-- `lt[5%A007947(A000961(n+1)), 1]+1` -/
def P15734682509315041470.Spec : Prop :=
  ∀ n, (P15734682509315041470.a n : ℤ) = A025471 n

end A025471

/-! ## A025471.P12611766682277125855

`A303912(n)+A025528(A000351(n))`
-/

namespace A025471.P12611766682277125855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303912 n + A025528 (A000351 n).toNat

end

end A025471.P12611766682277125855

namespace A025471

/-- `A303912(n)+A025528(A000351(n))` -/
def P12611766682277125855.Spec : Prop :=
  ∀ n, P12611766682277125855.a n = A025471 n

end A025471

/-!
# A025472: a(n) is the position of 7^n among the powers of primes (A000961).

The programs for A025472, the canonical program `A025472.P17597315845330719835` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025472 has offset 0).

The definition of A025472 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A065515, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A025472.P17597315845330719835

`A065515(7^n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A025472

/-- `A065515(7^n)` -/
def P17597315845330719835.Spec : Prop :=
  ∀ n, P17597315845330719835.a n = A025472 n

theorem P17597315845330719835.correct : P17597315845330719835.Spec := by
  intro n
  simp only [A025472]

end A025472

/-! ## A025472.P6919163601775259076

`A025528(7^n)+1`
-/

namespace A025472.P6919163601775259076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (7 ^ n) + 1

end

end A025472.P6919163601775259076

namespace A025472

/-- `A025528(7^n)+1` -/
def P6919163601775259076.Spec : Prop :=
  ∀ n, P6919163601775259076.a n = A025472 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6919163601775259076.correct : P6919163601775259076.Spec := by
  sequence_tactic Tactics.offset_window_closers [A025472] [A025472.P6919163601775259076.a, A025472.P17597315845330719835.a] []

end A025472

/-!
# A025473: a(1) = 1; for n > 1, a(n) = prime root of n-th prime power (A000961).

The programs for A025473, the canonical program `A025473.P8571811305423406731` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025473 has offset 1).

The definition of A025473 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000961, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A025473.P8571811305423406731

`A006530(A000961(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A025473

/-- `A006530(A000961(n+1))` -/
def P8571811305423406731.Spec : Prop :=
  ∀ n, P8571811305423406731.a n = A025473 (n + 1)

theorem P8571811305423406731.correct : P8571811305423406731.Spec := by
  intro n
  simp only [A025473, Nat.add_sub_cancel]

end A025473

/-! ## A025473.P4686901054334382305

`A020639(A000961(n+1))`
-/

namespace A025473.P4686901054334382305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000961 (n + 1)).toNat

end

end A025473.P4686901054334382305

namespace A025473

/-- `A020639(A000961(n+1))` -/
def P4686901054334382305.Spec : Prop :=
  ∀ n, P4686901054334382305.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P11407022210525791411

`∏{p}[A000961(1+n), #]`
-/

namespace A025473.P11407022210525791411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A025473.P11407022210525791411

namespace A025473

/-- `∏{p}[A000961(1+n), #]` -/
def P11407022210525791411.Spec : Prop :=
  ∀ n, (P11407022210525791411.a n : ℤ) = A025473 (n + 1)

end A025473

/-! ## A025473.P12752994759742689457

`∏{p}[sqrt(A056798(1+n)), #]`
-/

namespace A025473.P12752994759742689457
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056798 (1 + n) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A025473.P12752994759742689457

namespace A025473

/-- `∏{p}[sqrt(A056798(1+n)), #]` -/
def P12752994759742689457.Spec : Prop :=
  ∀ n, (P12752994759742689457.a n : ℤ) = A025473 (n + 1)

end A025473

/-! ## A025473.P16890457444113655521

`A088233(n)+a(n-1)` with `a(0)=1`
-/

namespace A025473.P16890457444113655521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A088233 n + a (n - 1)

end

end A025473.P16890457444113655521

namespace A025473

/-- `A088233(n)+a(n-1)` -/
def P16890457444113655521.Spec : Prop :=
  ∀ n, P16890457444113655521.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P18356008674711858411

`∏{p}[A181062(n+1)+1, #]`
-/

namespace A025473.P18356008674711858411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181062 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A025473.P18356008674711858411

namespace A025473

/-- `∏{p}[A181062(n+1)+1, #]` -/
def P18356008674711858411.Spec : Prop :=
  ∀ n, (P18356008674711858411.a n : ℤ) = A025473 (n + 1)

end A025473

/-! ## A025473.P7859761299885705065

`A192133(n+1)+A025474(n+1)`
-/

namespace A025473.P7859761299885705065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192133 (n + 1) + A025474 (n + 1)

end

end A025473.P7859761299885705065

namespace A025473

/-- `A192133(n+1)+A025474(n+1)` -/
def P7859761299885705065.Spec : Prop :=
  ∀ n, P7859761299885705065.a n = A025473 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7859761299885705065.correct : P7859761299885705065.Spec := by
  intro n
  simp only [A025473, Nat.add_sub_cancel, A025473.P7859761299885705065.a, A025473.P8571811305423406731.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A006530, A006530.P7497384957521200611.a, A025474, A025474.P5402530802230343307.a, A192133, A192133.P10741399618334184473.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, A073491, A073491.P11977570695969770324.f1, A073491.P11977570695969770324.f2, A073491.P11977570695969770324.a, A340363, A340363.P15438000431600784952.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A025473

/-! ## A025473.P15705116709201822488

`∏{p}[record[A008475(n+1)], #]`
-/

namespace A025473.P15705116709201822488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A025473.P15705116709201822488

namespace A025473

/-- `∏{p}[record[A008475(n+1)], #]` -/
def P15705116709201822488.Spec : Prop :=
  ∀ n, (P15705116709201822488.a n : ℤ) = A025473 (n + 1)

end A025473

/-! ## A025473.P6848968372083164212

`A007947(A181062(n+1)+1)`
-/

namespace A025473.P6848968372083164212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A181062 (n + 1) + 1).toNat

end

end A025473.P6848968372083164212

namespace A025473

/-- `A007947(A181062(n+1)+1)` -/
def P6848968372083164212.Spec : Prop :=
  ∀ n, P6848968372083164212.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P507484187285414735

`∏{p}[record[A034699(n+1)], #]`
-/

namespace A025473.P507484187285414735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A025473.P507484187285414735

namespace A025473

/-- `∏{p}[record[A034699(n+1)], #]` -/
def P507484187285414735.Spec : Prop :=
  ∀ n, (P507484187285414735.a n : ℤ) = A025473 (n + 1)

end A025473

/-! ## A025473.P2602091035617858278

`filter[A007947(n+1), A091862(#)]`
-/

namespace A025473.P2602091035617858278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A091862 (f1 j).toNat = 1) n)

end

end A025473.P2602091035617858278

namespace A025473

/-- `filter[A007947(n+1), A091862(#)]` -/
def P2602091035617858278.Spec : Prop :=
  ∀ n, P2602091035617858278.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P13537434443765119456

`filter[A007947(n+1), A174897(#)]`
-/

namespace A025473.P13537434443765119456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A025473.P13537434443765119456

namespace A025473

/-- `filter[A007947(n+1), A174897(#)]` -/
def P13537434443765119456.Spec : Prop :=
  ∀ n, P13537434443765119456.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P9920397491405120989

`filter[A052410(n+1), A174897(#)]`
-/

namespace A025473.P9920397491405120989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A025473.P9920397491405120989

namespace A025473

/-- `filter[A052410(n+1), A174897(#)]` -/
def P9920397491405120989.Spec : Prop :=
  ∀ n, P9920397491405120989.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P6021242912847652046

`filter[A072775(n+1), A091862(#)]`
-/

namespace A025473.P6021242912847652046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072775 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A091862 (f1 j).toNat = 1) n)

end

end A025473.P6021242912847652046

namespace A025473

/-- `filter[A072775(n+1), A091862(#)]` -/
def P6021242912847652046.Spec : Prop :=
  ∀ n, P6021242912847652046.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P9624463284012756237

`filter[A072775(n+1), A174897(#)]`
-/

namespace A025473.P9624463284012756237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072775 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A025473.P9624463284012756237

namespace A025473

/-- `filter[A072775(n+1), A174897(#)]` -/
def P9624463284012756237.Spec : Prop :=
  ∀ n, P9624463284012756237.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P9420635587594805531

`filter[A007947(n+1), A010055(#)]`
-/

namespace A025473.P9420635587594805531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A025473.P9420635587594805531

namespace A025473

/-- `filter[A007947(n+1), A010055(#)]` -/
def P9420635587594805531.Spec : Prop :=
  ∀ n, P9420635587594805531.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P5215535018865612673

`filter[A052410(n+1), A010055(#)]`
-/

namespace A025473.P5215535018865612673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A025473.P5215535018865612673

namespace A025473

/-- `filter[A052410(n+1), A010055(#)]` -/
def P5215535018865612673.Spec : Prop :=
  ∀ n, P5215535018865612673.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P6345022177171604870

`filter[A072775(n+1), A010055(#)]`
-/

namespace A025473.P6345022177171604870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072775 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A025473.P6345022177171604870

namespace A025473

/-- `filter[A072775(n+1), A010055(#)]` -/
def P6345022177171604870.Spec : Prop :=
  ∀ n, P6345022177171604870.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P10852229321693988447

`filter[A007947(n+1), A080339(#)]`
-/

namespace A025473.P10852229321693988447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A025473.P10852229321693988447

namespace A025473

/-- `filter[A007947(n+1), A080339(#)]` -/
def P10852229321693988447.Spec : Prop :=
  ∀ n, P10852229321693988447.a n = A025473 (n + 1)

end A025473

/-! ## A025473.P2965994157126841944

`filter[A088835(n+1), A010055(#)]`
-/

namespace A025473.P2965994157126841944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088835 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A025473.P2965994157126841944

namespace A025473

/-- `filter[A088835(n+1), A010055(#)]` -/
def P2965994157126841944.Spec : Prop :=
  ∀ n, P2965994157126841944.a n = A025473 (n + 1)

end A025473

/-!
# A025474: Exponent of the n-th prime power A000961(n).

The programs for A025474, the canonical program `A025474.P5402530802230343307` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025474 has offset 1).

The definition of A025474 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000961, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A025474.P5402530802230343307

`A001222(A000961(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A025474

/-- `A001222(A000961(n+1))` -/
def P5402530802230343307.Spec : Prop :=
  ∀ n, P5402530802230343307.a n = A025474 (n + 1)

theorem P5402530802230343307.correct : P5402530802230343307.Spec := by
  intro n
  simp only [A025474, Nat.add_sub_cancel]

end A025474

/-! ## A025474.P13797541012192767218

`A100995(A000961(n+1))`
-/

namespace A025474.P13797541012192767218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100995 (A000961 (n + 1)).toNat

end

end A025474.P13797541012192767218

namespace A025474

/-- `A100995(A000961(n+1))` -/
def P13797541012192767218.Spec : Prop :=
  ∀ n, P13797541012192767218.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P3940611399533489809

`A086454(1+n)-1`
-/

namespace A025474.P3940611399533489809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086454 (1 + n) - 1

end

end A025474.P3940611399533489809

namespace A025474

/-- `A086454(1+n)-1` -/
def P3940611399533489809.Spec : Prop :=
  ∀ n, P3940611399533489809.a n = A025474 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3940611399533489809.correct : P3940611399533489809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A025474] [A025474.P3940611399533489809.a, A025474.P5402530802230343307.a] [A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A086454, A086454.P16343334458700546911.a, A000079, A000079.P10855139691139572931.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, A073491, A073491.P11977570695969770324.f1, A073491.P11977570695969770324.f2, A073491.P11977570695969770324.a, A340363, A340363.P15438000431600784952.a]

end A025474

/-! ## A025474.P7569316591945767767

`∑{e}[A000961(1+n), #]`
-/

namespace A025474.P7569316591945767767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A025474.P7569316591945767767

namespace A025474

/-- `∑{e}[A000961(1+n), #]` -/
def P7569316591945767767.Spec : Prop :=
  ∀ n, (P7569316591945767767.a n : ℤ) = A025474 (n + 1)

end A025474

/-! ## A025474.P16933418409308785093

`∑{e}[sqrt(A056798(1+n)), #]`
-/

namespace A025474.P16933418409308785093
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056798 (1 + n) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A025474.P16933418409308785093

namespace A025474

/-- `∑{e}[sqrt(A056798(1+n)), #]` -/
def P16933418409308785093.Spec : Prop :=
  ∀ n, (P16933418409308785093.a n : ℤ) = A025474 (n + 1)

end A025474

/-! ## A025474.P12459220463745120533

`∑{e}[A138929(n+1), #]-1`
-/

namespace A025474.P12459220463745120533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ) - 1

end

end A025474.P12459220463745120533

namespace A025474

/-- `∑{e}[A138929(n+1), #]-1` -/
def P12459220463745120533.Spec : Prop :=
  ∀ n, P12459220463745120533.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P4288747734091126174

`A023443(A086454(n+1))`
-/

namespace A025474.P4288747734091126174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A086454 (n + 1)).toNat

end

end A025474.P4288747734091126174

namespace A025474

/-- `A023443(A086454(n+1))` -/
def P4288747734091126174.Spec : Prop :=
  ∀ n, P4288747734091126174.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P6689400409900615781

`A025473(n+1)-A192133(n+1)`
-/

namespace A025474.P6689400409900615781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025473 (n + 1) - A192133 (n + 1)

end

end A025474.P6689400409900615781

namespace A025474

/-- `A025473(n+1)-A192133(n+1)` -/
def P6689400409900615781.Spec : Prop :=
  ∀ n, P6689400409900615781.a n = A025474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6689400409900615781.correct : P6689400409900615781.Spec := by
  intro n
  simp only [A025474, Nat.add_sub_cancel, A025474.P6689400409900615781.a, A025474.P5402530802230343307.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A025473, A025473.P8571811305423406731.a, A192133, A192133.P10741399618334184473.a, A000079, A000079.P10855139691139572931.a, A006530, A006530.P7497384957521200611.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, A073491, A073491.P11977570695969770324.f1, A073491.P11977570695969770324.f2, A073491.P11977570695969770324.a, A340363, A340363.P15438000431600784952.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A025474

/-! ## A025474.P16775205833603008430

`A085729(n+1)/A025473(n+1)`
-/

namespace A025474.P16775205833603008430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085729 (n + 1) : ℚ) / (A025473 (n + 1) : ℚ)

end

end A025474.P16775205833603008430

namespace A025474

/-- `A085729(n+1)/A025473(n+1)` -/
def P16775205833603008430.Spec : Prop :=
  ∀ n, P16775205833603008430.a n = (A025474 (n + 1) : ℚ)

end A025474

/-! ## A025474.P11088728534467953759

`A025473(n+1)/A000961(n+1)*A192015(n+1)`
-/

namespace A025474.P11088728534467953759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025473 (n + 1) : ℚ) / (A000961 (n + 1) : ℚ) * (A192015 (n + 1) : ℚ)

end

end A025474.P11088728534467953759

namespace A025474

/-- `A025473(n+1)/A000961(n+1)*A192015(n+1)` -/
def P11088728534467953759.Spec : Prop :=
  ∀ n, P11088728534467953759.a n = (A025474 (n + 1) : ℚ)

end A025474

/-! ## A025474.P13248690718869770478

`∑{e}[record[A008475(n+1)], #]`
-/

namespace A025474.P13248690718869770478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A025474.P13248690718869770478

namespace A025474

/-- `∑{e}[record[A008475(n+1)], #]` -/
def P13248690718869770478.Spec : Prop :=
  ∀ n, (P13248690718869770478.a n : ℤ) = A025474 (n + 1)

end A025474

/-! ## A025474.P8341510742181043229

`∑{d}[A000961(n+1), A001221(#)]`
-/

namespace A025474.P8341510742181043229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A001221 d

end

end A025474.P8341510742181043229

namespace A025474

/-- `∑{d}[A000961(n+1), A001221(#)]` -/
def P8341510742181043229.Spec : Prop :=
  ∀ n, P8341510742181043229.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P6873361965441584529

`A000005(sqrt(A056798(n+1)))-1`
-/

namespace A025474.P6873361965441584529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway (Real.sqrt (A056798 (n + 1) : ℝ))).toNat - 1

end

end A025474.P6873361965441584529

namespace A025474

/-- `A000005(sqrt(A056798(n+1)))-1` -/
def P6873361965441584529.Spec : Prop :=
  ∀ n, P6873361965441584529.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P18306894883277876398

`A000005(A181062(n+1)+1)-1`
-/

namespace A025474.P18306894883277876398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A181062 (n + 1) + 1).toNat - 1

end

end A025474.P18306894883277876398

namespace A025474

/-- `A000005(A181062(n+1)+1)-1` -/
def P18306894883277876398.Spec : Prop :=
  ∀ n, P18306894883277876398.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P7818769655491108832

`A051903(A000961(2*n+1-n))`
-/

namespace A025474.P7818769655491108832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A000961 (2 * n + 1 - n)).toNat

end

end A025474.P7818769655491108832

namespace A025474

/-- `A051903(A000961(2*n+1-n))` -/
def P7818769655491108832.Spec : Prop :=
  ∀ n, P7818769655491108832.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P7766472957432432964

`A000005(record[n/a(A001221(n))])-1` with `a(0)=1`
-/

namespace A025474.P7766472957432432964
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (n : ℚ) / f1 (A001221 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat - 1

end

end A025474.P7766472957432432964

namespace A025474

/-- `A000005(record[n/a(A001221(n))])-1` -/
def P7766472957432432964.Spec : Prop :=
  ∀ n, P7766472957432432964.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P13420531080981066395

`A006530(A000961(n+1))-A192133(n+1)`
-/

namespace A025474.P13420531080981066395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000961 (n + 1)).toNat - A192133 (n + 1)

end

end A025474.P13420531080981066395

namespace A025474

/-- `A006530(A000961(n+1))-A192133(n+1)` -/
def P13420531080981066395.Spec : Prop :=
  ∀ n, P13420531080981066395.a n = A025474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13420531080981066395.correct : P13420531080981066395.Spec := by
  intro n
  simp only [A025474, Nat.add_sub_cancel, A025474.P13420531080981066395.a, A025474.P5402530802230343307.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A006530, A006530.P7497384957521200611.a, A192133, A192133.P10741399618334184473.a, A000079, A000079.P10855139691139572931.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A025473, A025473.P8571811305423406731.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, A073491, A073491.P11977570695969770324.f1, A073491.P11977570695969770324.f2, A073491.P11977570695969770324.a, A340363, A340363.P15438000431600784952.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A025474

/-! ## A025474.P3742331347742799872

`A001414(A000961(n+1))/A025473(n+1)`
-/

namespace A025474.P3742331347742799872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001414 (A000961 (n + 1)).toNat : ℚ) / (A025473 (n + 1) : ℚ)

end

end A025474.P3742331347742799872

namespace A025474

/-- `A001414(A000961(n+1))/A025473(n+1)` -/
def P3742331347742799872.Spec : Prop :=
  ∀ n, P3742331347742799872.a n = (A025474 (n + 1) : ℚ)

end A025474

/-! ## A025474.P1280369637218566988

`A046079(A138929(n+1))`
-/

namespace A025474.P1280369637218566988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046079 (A138929 (n + 1)).toNat

end

end A025474.P1280369637218566988

namespace A025474

/-- `A046079(A138929(n+1))` -/
def P1280369637218566988.Spec : Prop :=
  ∀ n, P1280369637218566988.a n = A025474 (n + 1)

end A025474

/-! ## A025474.P15025418322699986397

`A200748(n)%A086454(n+1)`
-/

namespace A025474.P15025418322699986397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A086454 (n + 1))

end

end A025474.P15025418322699986397

namespace A025474

/-- `A200748(n)%A086454(n+1)` -/
def P15025418322699986397.Spec : Prop :=
  ∀ n, P15025418322699986397.a n = A025474 (n + 1)

end A025474

/-!
# A025475: 1 and the prime powers p^m where m >= 2, thus excluding the primes.

The programs for A025475, there is no canonical definition to state claims against.
-/

/-! ## A025475.P11795789206716111422

`A249435(1+n)+1`
-/

namespace A025475.P11795789206716111422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249435 (1 + n) + 1

end

end A025475.P11795789206716111422

/-! ## A025475.P11375945732031436042

`A053707(n)+a(n-1)` with `a(0)=1`
-/

namespace A025475.P11375945732031436042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053707 n + a (n - 1)

end

end A025475.P11375945732031436042

/-! ## A025475.P3464885542474863583

`∪[4^n, A246547(n+1)]`
-/

namespace A025475.P3464885542474863583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025475.P3464885542474863583

/-! ## A025475.P1552573589753155886

`A246547(n)%(5*a(n-1))` with `a(0)=1`
-/

namespace A025475.P1552573589753155886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (A246547 n) (5 * a (n - 1))

end

end A025475.P1552573589753155886

/-! ## A025475.P13445635763930661521

`∪[2^(n+2), A244623(n+1)]`
-/

namespace A025475.P13445635763930661521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244623 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025475.P13445635763930661521

/-! ## A025475.P1599049088411800894

`∑[A053707(round(sqrt(n²+1)))]-2`
-/

namespace A025475.P1599049088411800894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053707 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A025475.P1599049088411800894

/-! ## A025475.P4731600326657569297

`A246547(C(n-1, n²+T(n-1,k+1))+n)` with `a(0)=1`
-/

namespace A025475.P4731600326657569297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A246547 (Nat.choose ((n : ℤ) - 1).toNat ((n ^ 2 : ℤ) + SequenceMachineLib.triUpRight a n).toNat + n)

end

end A025475.P4731600326657569297

/-! ## A025475.P10018949349473520324

`A246547(n)*a(A000038(n))` with `a(0)=1`
-/

namespace A025475.P10018949349473520324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A246547 n * a (A000038 n).toNat

end

end A025475.P10018949349473520324

/-! ## A025475.P12085590618734078926

`A246547(n+1)-A053707(n+1)`
-/

namespace A025475.P12085590618734078926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1) - A053707 (n + 1)

end

end A025475.P12085590618734078926

/-! ## A025475.P3315381639831280574

`∪[A246547(n+1), A280076(n+1)]`
-/

namespace A025475.P3315381639831280574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280076 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025475.P3315381639831280574

/-! ## A025475.P2883102827433118589

`∩[A076292(n+1), A134611(n+1)]`
-/

namespace A025475.P2883102827433118589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076292 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A025475.P2883102827433118589

/-! ## A025475.P16775363842655248711

`record[A076396(n+1)^A076399(n+1)]`
-/

namespace A025475.P16775363842655248711
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076396 (n + 1) : ℚ) ^ (A076399 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025475.P16775363842655248711

/-! ## A025475.P3292085464571668333

`A001597(eq[A025478(n+1), A076396(n+1)]+1)`
-/

namespace A025475.P3292085464571668333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A025475.P3292085464571668333

/-! ## A025475.P13101588571964619318

`record[A258567(n+1)*A306458(n+1)]`
-/

namespace A025475.P13101588571964619318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258567 (n + 1) * A306458 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025475.P13101588571964619318

/-! ## A025475.P1036399385604292823

`record[A065642(A306458(n+1))]`
-/

namespace A025475.P1036399385604292823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065642 (A306458 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025475.P1036399385604292823

/-! ## A025475.P5710222341268477495

`record[A065642(A001597(n+1)/A025478(n+1))]`
-/

namespace A025475.P5710222341268477495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065642 (SequenceMachineLib.roundAway ((A001597 (n + 1) : ℚ) / (A025478 (n + 1) : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025475.P5710222341268477495

/-! ## A025475.P7695501792330876444

`record[A065642(A001597(n+1)/A076403(n+1))]`
-/

namespace A025475.P7695501792330876444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065642 (SequenceMachineLib.roundAway ((A001597 (n + 1) : ℚ) / (A076403 (n + 1) : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025475.P7695501792330876444

/-! ## A025475.P7821796078778782051

`record[A163813(n+1)]`
-/

namespace A025475.P7821796078778782051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025475.P7821796078778782051

/-! ## A025475.P15820587153673665782

`A000961(A024621(n+1))`
-/

namespace A025475.P15820587153673665782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A024621 (n + 1)).toNat

end

end A025475.P15820587153673665782

/-! ## A025475.P682361820820155151

`∩[A000961(n+1), A001597(n+1)]`
-/

namespace A025475.P682361820820155151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A025475.P682361820820155151

/-! ## A025475.P6767673406013587860

`lt[∑{p}[n, #+n], 2*n]`
-/

namespace A025475.P6767673406013587860
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), (p + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A025475.P6767673406013587860

/-!
# A025476: Prime root of n-th nontrivial prime power (A025475, A246547).

The programs for A025476, there is no canonical definition to state claims against.
-/

/-! ## A025476.P11879732451034232695

`A246547(n+1)/A053211(n+1)`
-/

namespace A025476.P11879732451034232695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246547 (n + 1) : ℚ) / (A053211 (n + 1) : ℚ)

end

end A025476.P11879732451034232695

/-! ## A025476.P14833226639744163947

`A053198(n+1)/A053211(n+1)+1`
-/

namespace A025476.P14833226639744163947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053198 (n + 1) : ℚ) / (A053211 (n + 1) : ℚ) + 1

end

end A025476.P14833226639744163947

/-! ## A025476.P6604434559407153993

`A246547(n+1)/(A246547(n+1)-A053198(n+1))`
-/

namespace A025476.P6604434559407153993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246547 (n + 1) : ℚ) / (A246547 (n + 1) - A053198 (n + 1) : ℚ)

end

end A025476.P6604434559407153993

/-! ## A025476.P12354126747337929536

`A025475(n+2)/A053211(n+1)`
-/

namespace A025476.P12354126747337929536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025475 (n + 2) : ℚ) / (A053211 (n + 1) : ℚ)

end

end A025476.P12354126747337929536

/-! ## A025476.P11132030218847784635

`A025475(n+2)/(A025475(n+2)-A053198(n+1))`
-/

namespace A025476.P11132030218847784635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025475 (n + 2) : ℚ) / (A025475 (n + 2) - A053198 (n + 1) : ℚ)

end

end A025476.P11132030218847784635

/-! ## A025476.P137401762400451570

`p?[A025478(n+1)]`
-/

namespace A025476.P137401762400451570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A025476.P137401762400451570

/-! ## A025476.P4815524378942851401

`p?[A076403(n+1)]`
-/

namespace A025476.P4815524378942851401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A025476.P4815524378942851401

/-! ## A025476.P9055887037390680542

`p?[A392986(n+1)]`
-/

namespace A025476.P9055887037390680542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A025476.P9055887037390680542

/-! ## A025476.P397312464113523813

`p?[abs(A157987(n+1))]`
-/

namespace A025476.P397312464113523813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157987 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A025476.P397312464113523813

/-! ## A025476.P4656680692428463170

`filter[A025478(n+1), A001065(#)]`
-/

namespace A025476.P4656680692428463170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001065 (f1 j).toNat = 1) n)

end

end A025476.P4656680692428463170

/-! ## A025476.P13071298145614563896

`filter[A025478(n+1), A001221(#)]`
-/

namespace A025476.P13071298145614563896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001221 (f1 j).toNat = 1) n)

end

end A025476.P13071298145614563896

/-! ## A025476.P4137747795626656076

`filter[A025478(n+1), A010051(#)]`
-/

namespace A025476.P4137747795626656076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A025476.P4137747795626656076

/-! ## A025476.P3114887572135795570

`filter[A076403(n+1), A010051(#)]`
-/

namespace A025476.P3114887572135795570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A025476.P3114887572135795570

/-! ## A025476.P9281085024592160232

`filter[A025478(n+1), A069513(#)]`
-/

namespace A025476.P9281085024592160232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A025476.P9281085024592160232

/-! ## A025476.P1795091408856345200

`filter[A076403(n+1), A069513(#)]`
-/

namespace A025476.P1795091408856345200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A025476.P1795091408856345200

/-! ## A025476.P12760704947856587970

`filter[A076403(n+1), A144101(#)]`
-/

namespace A025476.P12760704947856587970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A144101 (f1 j).toNat = 1) n)

end

end A025476.P12760704947856587970

/-! ## A025476.P10730939993551384111

`filter[A025478(n+1), A302777(#)]`
-/

namespace A025476.P10730939993551384111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A025476.P10730939993551384111

/-! ## A025476.P13860326575499707115

`filter[A076403(n+1), A302777(#)]`
-/

namespace A025476.P13860326575499707115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A025476.P13860326575499707115

/-! ## A025476.P14182263547718644219

`filter[A025478(n+1), A353817(#)]`
-/

namespace A025476.P14182263547718644219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353817 (f1 j).toNat = 1) n)

end

end A025476.P14182263547718644219

/-! ## A025476.P2568226997797846022

`filter[A392986(n+1), A010051(#)]`
-/

namespace A025476.P2568226997797846022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A025476.P2568226997797846022

/-!
# A025477: a(n) = exponent of the n-th nontrivial prime power A025475(n).

The programs for A025477, there is no canonical definition to state claims against.
-/

/-! ## A025477.P5268834348325794253

`A001222(A025475(n+1))`
-/

namespace A025477.P5268834348325794253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A025475 (n + 1)).toNat

end

end A025477.P5268834348325794253

/-! ## A025477.P12335410649351711791

`A051903(A025475(n+1))`
-/

namespace A025477.P12335410649351711791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A025475 (n + 1)).toNat

end

end A025477.P12335410649351711791

/-! ## A025477.P6693591288978021303

`val(A025475(n+1), A025476(round(acot(n)+n)))`
-/

namespace A025477.P6693591288978021303
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A025475 (n + 1)).toNat (A025476 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat).toNat

end

end A025477.P6693591288978021303

/-! ## A025477.P9198713812540204182

`val(A025475(1+n), A025476(A028310(n)))`
-/

namespace A025477.P9198713812540204182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A025475 (1 + n)).toNat (A025476 (A028310 n).toNat).toNat

end

end A025477.P9198713812540204182

/-! ## A025477.P884613049970513261

`val(A249435(n+1)+1, A025476(A028310(n)))`
-/

namespace A025477.P884613049970513261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A249435 (n + 1) + 1).toNat (A025476 (A028310 n).toNat).toNat

end

end A025477.P884613049970513261

/-! ## A025477.P15491959476155851366

`val(A025475(n+1), A025476(A233583(n+1)))`
-/

namespace A025477.P15491959476155851366
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A025475 (n + 1)).toNat (A025476 (A233583 (n + 1)).toNat).toNat

end

end A025477.P15491959476155851366

/-! ## A025477.P2444625074564496818

`∑{e}[A025475(n+1), #]`
-/

namespace A025477.P2444625074564496818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A025477.P2444625074564496818

/-! ## A025477.P10731253086133648105

`∑{e}[A249435(n+1)+1, #]`
-/

namespace A025477.P10731253086133648105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249435 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A025477.P10731253086133648105

/-! ## A025477.P13629147209873629796

`∑{e}[A053707(n)+a(n-1), #]` with `a(0)=1`
-/

namespace A025477.P13629147209873629796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A053707 n + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A025477.P13629147209873629796

/-! ## A025477.P11461367861504492002

`∏{e}[A025475(n+1), #]*A057427(n)`
-/

namespace A025477.P11461367861504492002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ) * A057427 n

end

end A025477.P11461367861504492002

/-! ## A025477.P5720589287106006810

`∑{e}[record[A065642(A306458(n+1))], #]`
-/

namespace A025477.P5720589287106006810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065642 (A306458 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A025477.P5720589287106006810

/-! ## A025477.P6258557772660067156

`A025474(A024621(n+1))`
-/

namespace A025477.P6258557772660067156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025474 (A024621 (n + 1)).toNat

end

end A025477.P6258557772660067156

/-! ## A025477.P3472452127694733249

`∑{d}[A025475(n+1), A001221(#)]`
-/

namespace A025477.P3472452127694733249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A001221 d

end

end A025477.P3472452127694733249

/-! ## A025477.P2519044869619870422

`A000005(record[A163813(n+1)])-1`
-/

namespace A025477.P2519044869619870422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A025477.P2519044869619870422

/-! ## A025477.P7747200388500176909

`A100995(2*A025475(n+1)-A025475(n+1))`
-/

namespace A025477.P7747200388500176909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100995 (2 * A025475 (n + 1) - A025475 (n + 1)).toNat

end

end A025477.P7747200388500176909

/-!
# A025478: Least roots of perfect powers (A001597).

The programs for A025478, there is no canonical definition to state claims against.
-/

/-! ## A025478.P16143772109507652287

`A052410(A001597(n+1))`
-/

namespace A025478.P16143772109507652287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A001597 (n + 1)).toNat

end

end A025478.P16143772109507652287

/-! ## A025478.P14352682843452480582

`abs(A157987(n+1))`
-/

namespace A025478.P14352682843452480582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157987 (n + 1)|

end

end A025478.P14352682843452480582

/-! ## A025478.P11468332110358533225

`gcd(A000038(n), A157987(n+1))`
-/

namespace A025478.P11468332110358533225
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A157987 (n + 1))

end

end A025478.P11468332110358533225

/-! ## A025478.P14739848776279396971

`lcm(A020985(n), A157987(n+1))`
-/

namespace A025478.P14739848776279396971
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A157987 (n + 1))

end

end A025478.P14739848776279396971

/-! ## A025478.P8168168360108499511

`filter[A392986(n+1), A132350(#)]`
-/

namespace A025478.P8168168360108499511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A132350 (f1 j).toNat = 1) n)

end

end A025478.P8168168360108499511

/-! ## A025478.P10550521865346693403

`A076405(n+1)/∑[A076412(n)]`
-/

namespace A025478.P10550521865346693403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076405 (n + 1) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A025478.P10550521865346693403

/-! ## A025478.P3823366249242141918

`root(∑[A076412(n)], A025479(n+1))`
-/

namespace A025478.P3823366249242141918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ) ^ (1 / (A025479 (n + 1) : ℝ))

end

end A025478.P3823366249242141918

/-! ## A025478.P920867997012935788

`A076405(n+1)/A001597(n+1)`
-/

namespace A025478.P920867997012935788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076405 (n + 1) : ℚ) / (A001597 (n + 1) : ℚ)

end

end A025478.P920867997012935788

/-! ## A025478.P2253425383585771275

`root(A001597(n+1), A025479(n+1))`
-/

namespace A025478.P2253425383585771275
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A001597 (n + 1) : ℝ) ^ (1 / (A025479 (n + 1) : ℝ))

end

end A025478.P2253425383585771275

/-! ## A025478.P7891773051164000244

`gcd(A001597(n+1), A395562(n+1))`
-/

namespace A025478.P7891773051164000244
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001597 (n + 1)) (A395562 (n + 1))

end

end A025478.P7891773051164000244

/-! ## A025478.P9184614332816753748

`root(abs(A157985(n+1)), A025479(n+1))`
-/

namespace A025478.P9184614332816753748
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (|A157985 (n + 1)| : ℝ) ^ (1 / (A025479 (n + 1) : ℝ))

end

end A025478.P9184614332816753748

/-! ## A025478.P11682454498818781743

`A001597(n+1)/A157985(n+1)*A157987(n+1)`
-/

namespace A025478.P11682454498818781743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001597 (n + 1) : ℚ) / (A157985 (n + 1) : ℚ) * (A157987 (n + 1) : ℚ)

end

end A025478.P11682454498818781743

/-! ## A025478.P15029521006993845920

`A025479(n+1)/A157986(n+1)*A157987(n+1)`
-/

namespace A025478.P15029521006993845920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025479 (n + 1) : ℚ) / (A157986 (n + 1) : ℚ) * (A157987 (n + 1) : ℚ)

end

end A025478.P15029521006993845920

/-! ## A025478.P7741233492478427697

`A052410(∑[A076412(n)])`
-/

namespace A025478.P7741233492478427697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A025478.P7741233492478427697

/-! ## A025478.P13686541863463376902

`A329814(A001597(2*n+1-n))`
-/

namespace A025478.P13686541863463376902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329814 (A001597 (2 * n + 1 - n)).toNat

end

end A025478.P13686541863463376902

/-!
# A025479: Largest exponents of perfect powers (A001597).

The programs for A025479, there is no canonical definition to state claims against.
-/

/-! ## A025479.P16892240126218947555

`abs(A157986(1+n))`
-/

namespace A025479.P16892240126218947555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157986 (1 + n)|

end

end A025479.P16892240126218947555

/-! ## A025479.P3174311774542500793

`A000194(A157986(1+n)²)`
-/

namespace A025479.P3174311774542500793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A157986 (1 + n) ^ 2).toNat

end

end A025479.P3174311774542500793

/-! ## A025479.P15472233830385134192

`gcd(A000038(n), A157986(n+1))`
-/

namespace A025479.P15472233830385134192
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A157986 (n + 1))

end

end A025479.P15472233830385134192

/-! ## A025479.P2521223188449536827

`A001597(n+1)/A157985(n+1)*A157986(n+1)`
-/

namespace A025479.P2521223188449536827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001597 (n + 1) : ℚ) / (A157985 (n + 1) : ℚ) * (A157986 (n + 1) : ℚ)

end

end A025479.P2521223188449536827

/-! ## A025479.P11815414004049809363

`A025478(n+1)*A157986(n+1)/A157987(n+1)`
-/

namespace A025479.P11815414004049809363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025478 (n + 1) * A157986 (n + 1) : ℚ) / (A157987 (n + 1) : ℚ)

end

end A025479.P11815414004049809363

/-!
# A025480: a(2n) = n, a(2n+1) = a(n).

The programs for A025480, the canonical program `A025480.P15873863116418380882` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025480 has offset 0).

The definition of A025480 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A025480.P8066892918670368720

`A153733(n)/2`
-/

namespace A025480.P8066892918670368720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153733 n : ℚ) / 2

end

end A025480.P8066892918670368720

namespace A025480

/-- `A153733(n)/2` -/
def P8066892918670368720.Spec : Prop :=
  ∀ n, P8066892918670368720.a n = (A025480 n : ℚ)

end A025480

/-! ## A025480.P3054282538812522971

`A003602(n+1)-1`
-/

namespace A025480.P3054282538812522971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (n + 1) - 1

end

end A025480.P3054282538812522971

namespace A025480

/-- `A003602(n+1)-1` -/
def P3054282538812522971.Spec : Prop :=
  ∀ n, P3054282538812522971.a n = A025480 n

end A025480

/-! ## A025480.P2832062675381312651

`(A000265(n+1)-1)/2`
-/

namespace A025480.P2832062675381312651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (n + 1) - 1 : ℚ) / 2

end

end A025480.P2832062675381312651

namespace A025480

/-- `(A000265(n+1)-1)/2` -/
def P2832062675381312651.Spec : Prop :=
  ∀ n, P2832062675381312651.a n = (A025480 n : ℚ)

end A025480

/-! ## A025480.P7155726293771907968

`floor(n/2^A001511(n+1))`
-/

namespace A025480.P7155726293771907968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (2 : ℚ) ^ (A001511 (n + 1) : ℤ)⌋

end

end A025480.P7155726293771907968

namespace A025480

/-- `floor(n/2^A001511(n+1))` -/
def P7155726293771907968.Spec : Prop :=
  ∀ n, P7155726293771907968.a n = A025480 n

end A025480

/-! ## A025480.P15873863116418380882

`((n+1)/A006519(n+1)-1)/2`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A025480

/-- `((n+1)/A006519(n+1)-1)/2` -/
def P15873863116418380882.Spec : Prop :=
  ∀ n, P15873863116418380882.a n = (A025480 n : ℚ)

end A025480

/-! ## A025480.P9075090087366383589

`A049084(A181363(n+1))`
-/

namespace A025480.P9075090087366383589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A181363 (n + 1)).toNat

end

end A025480.P9075090087366383589

namespace A025480

/-- `A049084(A181363(n+1))` -/
def P9075090087366383589.Spec : Prop :=
  ∀ n, P9075090087366383589.a n = A025480 n

end A025480

/-! ## A025480.P16290694507894301215

`floor(n/(xor(n, n+1)+1))`
-/

namespace A025480.P16290694507894301215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋

end

end A025480.P16290694507894301215

namespace A025480

/-- `floor(n/(xor(n, n+1)+1))` -/
def P16290694507894301215.Spec : Prop :=
  ∀ n, P16290694507894301215.a n = A025480 n

end A025480

/-! ## A025480.P809515695780647016

`round(n/(xor(n, n+1)+1))`
-/

namespace A025480.P809515695780647016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ))

end

end A025480.P809515695780647016

namespace A025480

/-- `round(n/(xor(n, n+1)+1))` -/
def P809515695780647016.Spec : Prop :=
  ∀ n, P809515695780647016.a n = A025480 n

end A025480

/-! ## A025480.P12015130265420982798

`-ceil(n/xor(n, -(n+2)))`
-/

namespace A025480.P12015130265420982798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈(n : ℚ) / (Int.xor (n : ℤ) (-(n + 2 : ℤ)) : ℚ)⌉

end

end A025480.P12015130265420982798

namespace A025480

/-- `-ceil(n/xor(n, -(n+2)))` -/
def P12015130265420982798.Spec : Prop :=
  ∀ n, P12015130265420982798.a n = A025480 n

end A025480

/-! ## A025480.P1606776886172124110

`floor(n/2^val(n+1, 2))/2`
-/

namespace A025480.P1606776886172124110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)⌋ : ℚ) / 2

end

end A025480.P1606776886172124110

namespace A025480

/-- `floor(n/2^val(n+1, 2))/2` -/
def P1606776886172124110.Spec : Prop :=
  ∀ n, P1606776886172124110.a n = (A025480 n : ℚ)

end A025480

/-! ## A025480.P3552279458112941495

`gcd(n, ∑[n])%(a(a(n-1))-n)` with `a(0)=0`
-/

namespace A025480.P3552279458112941495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) (a (a (n - 1)).toNat - (n : ℤ))

end

end A025480.P3552279458112941495

namespace A025480

/-- `gcd(n, ∑[n])%(a(a(n-1))-n)` -/
def P3552279458112941495.Spec : Prop :=
  ∀ n, P3552279458112941495.a n = A025480 n

end A025480

/-! ## A025480.P6445447432326551811

`ceil((n+1)/(xor(n, n+1)+1))-1`
-/

namespace A025480.P6445447432326551811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌉ - 1

end

end A025480.P6445447432326551811

namespace A025480

/-- `ceil((n+1)/(xor(n, n+1)+1))-1` -/
def P6445447432326551811.Spec : Prop :=
  ∀ n, P6445447432326551811.a n = A025480 n

end A025480

/-! ## A025480.P17002336800703263610

`((n+1)/2^val(n+1, 2)-1)/2`
-/

namespace A025480.P17002336800703263610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) - 1) / 2

end

end A025480.P17002336800703263610

namespace A025480

/-- `((n+1)/2^val(n+1, 2)-1)/2` -/
def P17002336800703263610.Spec : Prop :=
  ∀ n, P17002336800703263610.a n = (A025480 n : ℚ)

end A025480

/-! ## A025480.P17422427062345422705

`lcm(n+1, and(n, n+1))/(2*(n+1))`
-/

namespace A025480.P17422427062345422705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) (Nat.land n (n + 1)) : ℚ) / (2 * (n + 1) : ℚ)

end

end A025480.P17422427062345422705

namespace A025480

/-- `lcm(n+1, and(n, n+1))/(2*(n+1))` -/
def P17422427062345422705.Spec : Prop :=
  ∀ n, P17422427062345422705.a n = (A025480 n : ℚ)

end A025480

/-! ## A025480.P2114882224292060063

`A110962(2*n)`
-/

namespace A025480.P2114882224292060063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110962 (2 * n)

end

end A025480.P2114882224292060063

namespace A025480

/-- `A110962(2*n)` -/
def P2114882224292060063.Spec : Prop :=
  ∀ n, P2114882224292060063.a n = A025480 n

end A025480

/-! ## A025480.P1959348416160978148

`A103391(n+2)-2`
-/

namespace A025480.P1959348416160978148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (n + 2) - 2

end

end A025480.P1959348416160978148

namespace A025480

/-- `A103391(n+2)-2` -/
def P1959348416160978148.Spec : Prop :=
  ∀ n, P1959348416160978148.a n = A025480 n

end A025480

/-! ## A025480.P12769918081757494528

`A110963(Δ[n²])-1`
-/

namespace A025480.P12769918081757494528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110963 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A025480.P12769918081757494528

namespace A025480

/-- `A110963(Δ[n²])-1` -/
def P12769918081757494528.Spec : Prop :=
  ∀ n, P12769918081757494528.a n = A025480 n

end A025480

/-! ## A025480.P10495075938517229431

`floor(A000265(n+1)/2)`
-/

namespace A025480.P10495075938517229431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000265 (n + 1) : ℚ) / 2⌋

end

end A025480.P10495075938517229431

namespace A025480

/-- `floor(A000265(n+1)/2)` -/
def P10495075938517229431.Spec : Prop :=
  ∀ n, P10495075938517229431.a n = A025480 n

end A025480

/-! ## A025480.P9425441123545843673

`floor(A322250(n+1)/2)`
-/

namespace A025480.P9425441123545843673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A322250 (n + 1) : ℚ) / 2⌋

end

end A025480.P9425441123545843673

namespace A025480

/-- `floor(A322250(n+1)/2)` -/
def P9425441123545843673.Spec : Prop :=
  ∀ n, P9425441123545843673.a n = A025480 n

end A025480

/-! ## A025480.P5064887545975806648

`floor(A166466(n+1)/6)`
-/

namespace A025480.P5064887545975806648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A166466 (n + 1) : ℚ) / 6⌋

end

end A025480.P5064887545975806648

namespace A025480

/-- `floor(A166466(n+1)/6)` -/
def P5064887545975806648.Spec : Prop :=
  ∀ n, P5064887545975806648.a n = A025480 n

end A025480

/-!
# A025482: a(0) = 0; a(n) = a(n/3)/3 if n = a(n/3) = 0 (mod 3); a(n) = a(n-1)+1 otherwise.

The programs for A025482, there is no canonical definition to state claims against.
-/

/-! ## A025482.P7549218480443564492

`A053830(A203565(n+1))*A158388(A033581(n))`
-/

namespace A025482.P7549218480443564492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (A203565 (n + 1)).toNat * A158388 (A033581 n).toNat

end

end A025482.P7549218480443564492

/-! ## A025482.P12500003637701717982

`A053830(A203565(n+1))%A049057(A137899(n+1))`
-/

namespace A025482.P12500003637701717982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053830 (A203565 (n + 1)).toNat) (A049057 (A137899 (n + 1)).toNat)

end

end A025482.P12500003637701717982

/-! ## A025482.P14448208939311379743

`A053830(A203565(n+1))*A158388(A045943(2*n+1))`
-/

namespace A025482.P14448208939311379743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (A203565 (n + 1)).toNat * A158388 (A045943 (2 * n + 1)).toNat

end

end A025482.P14448208939311379743

/-! ## A025482.P9329852036106946851

`A053830(A203565(n+1))%A049057(A000010(n+1))`
-/

namespace A025482.P9329852036106946851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053830 (A203565 (n + 1)).toNat) (A049057 (A000010 (n + 1)).toNat)

end

end A025482.P9329852036106946851

/-! ## A025482.P16658241644427070067

`A137899(A020882(n+1))+A053830(A203565(n+1))`
-/

namespace A025482.P16658241644427070067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137899 (A020882 (n + 1)).toNat + A053830 (A203565 (n + 1)).toNat

end

end A025482.P16658241644427070067

/-!
# A025484: a(0) = 0; a(n) = a(n/5)/5 if n = a(n/5) = 0 (mod 5); a(n) = a(n-1)+1 otherwise.

The programs for A025484, the canonical program `A025484.P7854271850467826119` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025484 has offset 0).

The definition of A025484 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025484.P7854271850467826119

`A234575(A000217(n+25)-n)-1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A025484

/-- `A234575(A000217(n+25)-n)-1` -/
def P7854271850467826119.Spec : Prop :=
  ∀ n, P7854271850467826119.a n = A025484 n

theorem P7854271850467826119.correct : P7854271850467826119.Spec := by
  intro n
  simp only [A025484]

end A025484

/-! ## A025484.P322775675704395345

`A017257(n)%A243903(n+1)`
-/

namespace A025484.P322775675704395345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017257 n) (A243903 (n + 1))

end

end A025484.P322775675704395345

namespace A025484

/-- `A017257(n)%A243903(n+1)` -/
def P322775675704395345.Spec : Prop :=
  ∀ n, P322775675704395345.a n = A025484 n

end A025484

/-! ## A025484.P13103560148850966813

`A068601(n+1)%A243903(n+1)`
-/

namespace A025484.P13103560148850966813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068601 (n + 1)) (A243903 (n + 1))

end

end A025484.P13103560148850966813

namespace A025484

/-- `A068601(n+1)%A243903(n+1)` -/
def P13103560148850966813.Spec : Prop :=
  ∀ n, P13103560148850966813.a n = A025484 n

end A025484

/-! ## A025484.P3682033409574528600

`A135300(n+1)%A243903(n+1)`
-/

namespace A025484.P3682033409574528600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135300 (n + 1)) (A243903 (n + 1))

end

end A025484.P3682033409574528600

namespace A025484

/-- `A135300(n+1)%A243903(n+1)` -/
def P3682033409574528600.Spec : Prop :=
  ∀ n, P3682033409574528600.a n = A025484 n

end A025484

/-!
# A025485: Number of iterations of function f(k) = ceiling(sqrt(k))^2 - k on n required to force n <= 2.

The programs for A025485, the canonical program `A025485.P672486896533301311` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025485 has offset 0).

The definition of A025485 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A025485.P17758918884167978496

`1+a(ceil(sqrt(n))²-n)` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A025485.P17758918884167978496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  1 + a (⌈Real.sqrt (n : ℝ)⌉ ^ 2 - (n : ℤ)).toNat

end

end A025485.P17758918884167978496

namespace A025485

/-- `1+a(ceil(sqrt(n))²-n)` -/
def P17758918884167978496.Spec : Prop :=
  ∀ n, (P17758918884167978496.a n : ℤ) = A025485 n

/-- Found by the tactic `unfold_references`. -/
theorem P17758918884167978496.correct : P17758918884167978496.Spec := by
  intro n
  simp only [A025485, Nat.add_sub_cancel, A025485.P17758918884167978496.a, A025485.P672486896533301311.a, A068527, A068527.P16594543609173014161.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A025485

/-! ## A025485.P672486896533301311

`a(A068527(n))+1` with `a(0)=0, a(1)=0, a(2)=0`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A025485

/-- `a(A068527(n))+1` -/
def P672486896533301311.Spec : Prop :=
  ∀ n, (P672486896533301311.a n : ℤ) = A025485 n

theorem P672486896533301311.correct : P672486896533301311.Spec := by
  intro n
  simp only [A025485]

end A025485

/-! ## A025485.P3178385097773879428

`A048379(a(A068527(n)))` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A025485.P3178385097773879428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  A048379 (a (A068527 n).toNat).toNat

end

end A025485.P3178385097773879428

namespace A025485

/-- `A048379(a(A068527(n)))` -/
def P3178385097773879428.Spec : Prop :=
  ∀ n, P3178385097773879428.a n = A025485 n

end A025485

/-! ## A025485.P9124233308274798643

`A077168(a(A068527(n)))` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A025485.P9124233308274798643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  A077168 (a (A068527 n).toNat).toNat

end

end A025485.P9124233308274798643

namespace A025485

/-- `A077168(a(A068527(n)))` -/
def P9124233308274798643.Spec : Prop :=
  ∀ n, P9124233308274798643.a n = A025485 n

end A025485

/-! ## A025485.P1415654175097028031

`A185974(a(A068527(n)))` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A025485.P1415654175097028031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  A185974 (a (A068527 n).toNat).toNat

end

end A025485.P1415654175097028031

namespace A025485

/-- `A185974(a(A068527(n)))` -/
def P1415654175097028031.Spec : Prop :=
  ∀ n, P1415654175097028031.a n = A025485 n

end A025485

/-! ## A025485.P9513504130061875241

`A020705(a(A068527(n)))-3` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A025485.P9513504130061875241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  A020705 (a (A068527 n).toNat).toNat - 3

end

end A025485.P9513504130061875241

namespace A025485

/-- `A020705(a(A068527(n)))-3` -/
def P9513504130061875241.Spec : Prop :=
  ∀ n, P9513504130061875241.a n = A025485 n

end A025485

/-!
# A025486: Least k with A025485(k) = n.

The programs for A025486, the canonical program `A025486.P1755440782758137965` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025486 has offset 0).

The definition of A025486 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A025486.P1755440782758137965

`a(n-1)²/4+1` with `a(0)=0, a(1)=3, a(2)=5, a(3)=10`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025486

/-- `a(n-1)²/4+1` -/
def P1755440782758137965.Spec : Prop :=
  ∀ n, P1755440782758137965.a n = (A025486 n : ℚ)

end A025486

/-! ## A025486.P17565300193916554293

`ceil(a(n-1)/2)²+1` with `a(0)=0, a(1)=3`
-/

namespace A025486.P17565300193916554293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  ⌈(a (n - 1) : ℚ) / 2⌉ ^ 2 + 1

end

end A025486.P17565300193916554293

namespace A025486

/-- `ceil(a(n-1)/2)²+1` -/
def P17565300193916554293.Spec : Prop :=
  ∀ n, P17565300193916554293.a n = A025486 n

end A025486

/-! ## A025486.P4566293127821519355

`round(a(n-1)/2)²+1` with `a(0)=0, a(1)=3`
-/

namespace A025486.P4566293127821519355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℚ) / 2) ^ 2 + 1

end

end A025486.P4566293127821519355

namespace A025486

/-- `round(a(n-1)/2)²+1` -/
def P4566293127821519355.Spec : Prop :=
  ∀ n, P4566293127821519355.a n = A025486 n

end A025486

/-! ## A025486.P12597685306348907834

`A364170(n+1)+A121373(A069051(n+1))`
-/

namespace A025486.P12597685306348907834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364170 (n + 1) + A121373 (A069051 (n + 1)).toNat

end

end A025486.P12597685306348907834

namespace A025486

/-- `A364170(n+1)+A121373(A069051(n+1))` -/
def P12597685306348907834.Spec : Prop :=
  ∀ n, P12597685306348907834.a n = A025486 n

end A025486

/-!
# A025487: Least integer of each prime signature A124832; also products of primorial numbers A002110.

The programs for A025487, there is no canonical definition to state claims against.
-/

/-! ## A025487.P13737981935401827226

`A108951(A181815(n+1))`
-/

namespace A025487.P13737981935401827226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108951 (A181815 (n + 1)).toNat

end

end A025487.P13737981935401827226

/-! ## A025487.P1462323070250155315

`A329900(A181817(n+1))`
-/

namespace A025487.P1462323070250155315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329900 (A181817 (n + 1)).toNat

end

end A025487.P1462323070250155315

/-! ## A025487.P8310787324733867384

`A178799(n)+a(n-1)` with `a(0)=1`
-/

namespace A025487.P8310787324733867384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A178799 n + a (n - 1)

end

end A025487.P8310787324733867384

/-! ## A025487.P5657813205102330812

`∪[A364710(n+1), A070175(n)]`
-/

namespace A025487.P5657813205102330812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364710 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070175 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P5657813205102330812

/-! ## A025487.P8739944090342250040

`A247451(n+1)*A307107(n+1)`
-/

namespace A025487.P8739944090342250040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247451 (n + 1) * A307107 (n + 1)

end

end A025487.P8739944090342250040

/-! ## A025487.P7560513101334357273

`A181817(n+1)/A181816(n+1)`
-/

namespace A025487.P7560513101334357273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181817 (n + 1) : ℚ) / (A181816 (n + 1) : ℚ)

end

end A025487.P7560513101334357273

/-! ## A025487.P11082873784076903085

`∪[A001013(n+1), A064783(n+1)]`
-/

namespace A025487.P11082873784076903085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064783 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P11082873784076903085

/-! ## A025487.P13294561917947924369

`∪[A099992(n+1), A099993(n+1)]`
-/

namespace A025487.P13294561917947924369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099992 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P13294561917947924369

/-! ## A025487.P17824386762283598812

`∪[A161812(n+1), A181824(n+1)]`
-/

namespace A025487.P17824386762283598812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181824 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P17824386762283598812

/-! ## A025487.P4511605299548162196

`∪[A181823(n+1), A181826(n+1)]`
-/

namespace A025487.P4511605299548162196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181826 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P4511605299548162196

/-! ## A025487.P11653594223356918760

`∪[A181824(n+1), A181826(n+1)]`
-/

namespace A025487.P11653594223356918760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181826 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P11653594223356918760

/-! ## A025487.P12107225452048639615

`∪[A181824(n+1), A181827(n+1)]`
-/

namespace A025487.P12107225452048639615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181824 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181827 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P12107225452048639615

/-! ## A025487.P4015855876654890101

`∪[A002182(n+1), A363280(n+1)]`
-/

namespace A025487.P4015855876654890101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002182 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P4015855876654890101

/-! ## A025487.P4939284327833707988

`∪[A007416(n+1), A363280(n+1)]`
-/

namespace A025487.P4939284327833707988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P4939284327833707988

/-! ## A025487.P10321369924725148449

`∪[A140999(n+1), A363280(n+1)]`
-/

namespace A025487.P10321369924725148449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P10321369924725148449

/-! ## A025487.P7273759370610523070

`∪[A340840(n+1), A363280(n+1)]`
-/

namespace A025487.P7273759370610523070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340840 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A025487.P7273759370610523070

/-! ## A025487.P11165002842499154360

`∑[A178799(n+1)]+1-A178799(n+1)`
-/

namespace A025487.P11165002842499154360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178799 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A178799 (n + 1))

end

end A025487.P11165002842499154360

/-! ## A025487.P15240607402305265573

`A002110(A061394(n+1))*A307107(n+1)`
-/

namespace A025487.P15240607402305265573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A061394 (n + 1)).toNat * A307107 (n + 1)

end

end A025487.P15240607402305265573

/-! ## A025487.P15132327860238609596

`record[A329899(1+n)]`
-/

namespace A025487.P15132327860238609596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329899 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025487.P15132327860238609596

/-! ## A025487.P3839511008826849062

`record[A051466(2+n)]`
-/

namespace A025487.P3839511008826849062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051466 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A025487.P3839511008826849062

/-!
# A025488: Number of distinct prime signatures of the positive integers up to 2^n.

The programs for A025488, the canonical program `A025488.P8823239610225918462` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025488 has offset 0).

The definition of A025488 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A085089, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A025488.P8823239610225918462

`A085089(2^n)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A025488

/-- `A085089(2^n)` -/
def P8823239610225918462.Spec : Prop :=
  ∀ n, P8823239610225918462.a n = A025488 n

theorem P8823239610225918462.correct : P8823239610225918462.Spec := by
  intro n
  simp only [A025488]

end A025488

/-! ## A025488.P2149876730244771479

`∑[A056099(n)]`
-/

namespace A025488.P2149876730244771479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A025488.P2149876730244771479

namespace A025488

/-- `∑[A056099(n)]` -/
def P2149876730244771479.Spec : Prop :=
  ∀ n, P2149876730244771479.a n = A025488 n

end A025488

/-! ## A025488.P4778219323325330051

`A056099(n%n²)+a(n-1)` with `a(0)=1`
-/

namespace A025488.P4778219323325330051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056099 (n % n ^ 2) + a (n - 1)

end

end A025488.P4778219323325330051

namespace A025488

/-- `A056099(n%n²)+a(n-1)` -/
def P4778219323325330051.Spec : Prop :=
  ∀ n, P4778219323325330051.a n = A025488 n

end A025488

/-! ## A025488.P16201031350048414902

`A056099(round(acot(n)+n))+a(n-1)` with `a(0)=1`
-/

namespace A025488.P16201031350048414902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056099 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat + a (n - 1)

end

end A025488.P16201031350048414902

namespace A025488

/-- `A056099(round(acot(n)+n))+a(n-1)` -/
def P16201031350048414902.Spec : Prop :=
  ∀ n, P16201031350048414902.a n = A025488 n

end A025488

/-! ## A025488.P2945807280390510765

`A056099(gcd(n, n*(n+4)))+a(n-1)` with `a(0)=1`
-/

namespace A025488.P2945807280390510765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056099 (Nat.gcd n (n * (n + 4))) + a (n - 1)

end

end A025488.P2945807280390510765

namespace A025488

/-- `A056099(gcd(n, n*(n+4)))+a(n-1)` -/
def P2945807280390510765.Spec : Prop :=
  ∀ n, P2945807280390510765.a n = A025488 n

end A025488

/-! ## A025488.P11817053480839748146

`A056099(A000027(n))+a(n-1)` with `a(0)=1`
-/

namespace A025488.P11817053480839748146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056099 (A000027 n).toNat + a (n - 1)

end

end A025488.P11817053480839748146

namespace A025488

/-- `A056099(A000027(n))+a(n-1)` -/
def P11817053480839748146.Spec : Prop :=
  ∀ n, P11817053480839748146.a n = A025488 n

end A025488

/-! ## A025488.P11961019117776423512

`A056099(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A025488.P11961019117776423512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056099 (A028310 n).toNat + a (n - 1)

end

end A025488.P11961019117776423512

namespace A025488

/-- `A056099(A028310(n))+a(n-1)` -/
def P11961019117776423512.Spec : Prop :=
  ∀ n, P11961019117776423512.a n = A025488 n

end A025488

/-! ## A025488.P9533280162365986263

`A056099(A064680(2*n))+a(n-1)` with `a(0)=1`
-/

namespace A025488.P9533280162365986263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056099 (A064680 (2 * n)).toNat + a (n - 1)

end

end A025488.P9533280162365986263

namespace A025488

/-- `A056099(A064680(2*n))+a(n-1)` -/
def P9533280162365986263.Spec : Prop :=
  ∀ n, P9533280162365986263.a n = A025488 n

end A025488

/-! ## A025488.P7335620166601697307

`A361808(A008578(n+1))`
-/

namespace A025488.P7335620166601697307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361808 (A008578 (n + 1)).toNat

end

end A025488.P7335620166601697307

namespace A025488

/-- `A361808(A008578(n+1))` -/
def P7335620166601697307.Spec : Prop :=
  ∀ n, P7335620166601697307.a n = A025488 n

end A025488

/-!
# A025491: In base 11, a(n) = sum of digits of Lucas(a(n)).

The programs for A025491, there is no canonical definition to state claims against.
-/

/-! ## A025491.P18283816211549538362

`A291769(A242336(3*n+1)-1)`
-/

namespace A025491.P18283816211549538362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291769 (A242336 (3 * n + 1) - 1).toNat

end

end A025491.P18283816211549538362

/-!
# A025492: Fixed point reached by iterating the Kempner function A002034 starting at n.

The programs for A025492, there is no canonical definition to state claims against.
-/

/-! ## A025492.P6043746197959682392

`A002034(A002034(A002034(n+1)))`
-/

namespace A025492.P6043746197959682392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A002034 (A002034 (n + 1)).toNat).toNat

end

end A025492.P6043746197959682392

/-! ## A025492.P766759223283532961

`A322445(A002034(n+1))`
-/

namespace A025492.P766759223283532961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322445 (A002034 (n + 1)).toNat

end

end A025492.P766759223283532961

/-! ## A025492.P16249013340415791876

`A034699((A122416(n+1)-1)%A309343(2*(n+2)))`
-/

namespace A025492.P16249013340415791876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (Int.tmod (A122416 (n + 1) - 1) (A309343 (2 * (n + 2)))).toNat

end

end A025492.P16249013340415791876

/-!
# A025493: Smallest k that converges after exactly n iterations of the Kempner function A002034.

The programs for A025493, there is no canonical definition to state claims against.
-/

/-! ## A025493.P13314561562814026337

`3^floor((a(n-1)-n)/2)` with `a(0)=1, a(1)=6`
-/

namespace A025493.P13314561562814026337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 6] fun n a =>
  (3 : ℚ) ^ (⌊(a (n - 1) - (n : ℚ)) / 2⌋ : ℤ)

end

end A025493.P13314561562814026337

/-!
# A025494: Squares which are the sum of factorials of distinct integers (probably finite).

The programs for A025494, there is no canonical definition to state claims against.
-/

/-! ## A025494.P6243102134206008052

`∩[A059589(n+1), n²]`
-/

namespace A025494.P6243102134206008052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059589 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A025494.P6243102134206008052

/-! ## A025494.P14324982680832355357

`∩[(n+1)², A051761(n+1)]`
-/

namespace A025494.P14324982680832355357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051761 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A025494.P14324982680832355357

/-! ## A025494.P10688782663239682390

`∩[A000290(n), A059589(n+1)]`
-/

namespace A025494.P10688782663239682390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A025494.P10688782663239682390

/-! ## A025494.P17487562532461724210

`∩[A000217(n+1)+A000217(n), A059589(n+1)]`
-/

namespace A025494.P17487562532461724210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + A000217 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A025494.P17487562532461724210

/-! ## A025494.P2044423101607035860

`filter[A051761(n+2), A065043(#)]`
-/

namespace A025494.P2044423101607035860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051761 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A025494.P2044423101607035860

/-!
# A025495: Probable extension of A013704.

The programs for A025495, the canonical program `A025495.P11367814121184435844` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A025495 has offset 0).

The definition of A025495 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A025495.P11367814121184435844

`ogf((1+7x^2+22x^3+7x^4+3x^5-x^6+x^7)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A025495

/-- `ogf((1+7x^2+22x^3+7x^4+3x^5-x^6+x^7)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P11367814121184435844.Spec : Prop :=
  ∀ n, P11367814121184435844.a n = A025495 n

theorem P11367814121184435844.correct : P11367814121184435844.Spec := by
  intro n
  simp only [A025495]

end A025495

/-! ## A025495.P5161124960908625982

`∏{e}[2^n, A013704(#)]`
-/

namespace A025495.P5161124960908625982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A013704 (Nat.factorization (f1 n) p)

end

end A025495.P5161124960908625982

namespace A025495

/-- `∏{e}[2^n, A013704(#)]` -/
def P5161124960908625982.Spec : Prop :=
  ∀ n, P5161124960908625982.a n = A025495 n

end A025495

/-! ## A025495.P14507560987125585384

`A013704(n%(2*a(n-1)))` with `a(0)=1`
-/

namespace A025495.P14507560987125585384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A013704 (Int.tmod (n : ℤ) (2 * a (n - 1))).toNat

end

end A025495.P14507560987125585384

namespace A025495

/-- `A013704(n%(2*a(n-1)))` -/
def P14507560987125585384.Spec : Prop :=
  ∀ n, P14507560987125585384.a n = A025495 n

end A025495

/-! ## A025495.P11814247711645308321

`A013704(A028310(n))-floor(acot(n))`
-/

namespace A025495.P11814247711645308321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013704 (A028310 n).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A025495.P11814247711645308321

namespace A025495

/-- `A013704(A028310(n))-floor(acot(n))` -/
def P11814247711645308321.Spec : Prop :=
  ∀ n, P11814247711645308321.a n = A025495 n

end A025495

/-! ## A025495.P187503469893284410

`A013704(A028310(n))-A000007(n)`
-/

namespace A025495.P187503469893284410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013704 (A028310 n).toNat - A000007 n

end

end A025495.P187503469893284410

namespace A025495

/-- `A013704(A028310(n))-A000007(n)` -/
def P187503469893284410.Spec : Prop :=
  ∀ n, P187503469893284410.a n = A025495 n

end A025495

/-!
# A025496: Number of terms in Zeckendorf representation of 4^n.

The programs for A025496, there is no canonical definition to state claims against.
-/

/-! ## A025496.P9962117917419920853

`A020908(2*n)`
-/

namespace A025496.P9962117917419920853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020908 (2 * n)

end

end A025496.P9962117917419920853

/-!
# A025499: Number of terms in Zeckendorf representation of 7^n.

The programs for A025499, there is no canonical definition to state claims against.
-/

/-! ## A025499.P4037997132029660023

`A324901(2^n)`
-/

namespace A025499.P4037997132029660023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324901 (2 ^ n)

end

end A025499.P4037997132029660023

