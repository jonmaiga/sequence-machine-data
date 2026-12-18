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
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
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
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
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
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A235100: Number of (n+1) X (1+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235100, there is no canonical definition to state claims against.
-/

/-! ## A235100.P1111211522026047827

`A235107(∑[n]+1)`
-/

namespace A235100.P1111211522026047827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235100.P1111211522026047827

/-! ## A235100.P11624247443833035353

`record[A235107(1+n)]`
-/

namespace A235100.P11624247443833035353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235100.P11624247443833035353

/-!
# A235101: Number of (n+1) X (2+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235101, there is no canonical definition to state claims against.
-/

/-! ## A235101.P5083669071827908799

`A235107(∑[n+1]+2)`
-/

namespace A235101.P5083669071827908799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235101.P5083669071827908799

/-! ## A235101.P17322610610093210375

`record[A010054(n)*A235107(n+2)]`
-/

namespace A235101.P17322610610093210375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235107 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235101.P17322610610093210375

/-! ## A235101.P9095882360171740954

`record[A235107(n+2)/A013614(n)]`
-/

namespace A235101.P9095882360171740954
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235107 (n + 2) : ℚ) / (A013614 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235101.P9095882360171740954

/-! ## A235101.P2203950641277764645

`record[gcd(A002262(n), A235107(n+2))]`
-/

namespace A235101.P2203950641277764645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A235107 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235101.P2203950641277764645

/-!
# A235102: Number of (n+1) X (3+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235102, there is no canonical definition to state claims against.
-/

/-! ## A235102.P15710132957257043710

`A235107(∑[n+2]+4)`
-/

namespace A235102.P15710132957257043710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235102.P15710132957257043710

/-!
# A235103: Number of (n+1) X (4+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235103, there is no canonical definition to state claims against.
-/

/-! ## A235103.P18375584372818006587

`A235107(∑[n+3]+7)`
-/

namespace A235103.P18375584372818006587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A235103.P18375584372818006587

/-!
# A235104: Number of (n+1) X (5+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235104, there is no canonical definition to state claims against.
-/

/-! ## A235104.P1995116241035275977

`A235107(A374005(n+1))`
-/

namespace A235104.P1995116241035275977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (A374005 (n + 1)).toNat

end

end A235104.P1995116241035275977

/-!
# A235105: Number of (n+1) X (6+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235105, there is no canonical definition to state claims against.
-/

/-! ## A235105.P8760651169384819450

`A235107(A374007(n+1))`
-/

namespace A235105.P8760651169384819450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (A374007 (n + 1)).toNat

end

end A235105.P8760651169384819450

/-!
# A235106: Number of (n+1) X (7+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235106, there is no canonical definition to state claims against.
-/

/-! ## A235106.P6435731364850889365

`A235107(A374008(n+1))`
-/

namespace A235106.P6435731364850889365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235107 (A374008 (n + 1)).toNat

end

end A235106.P6435731364850889365

/-!
# A235108: Semiprimes with digits in strictly decreasing order.

The programs for A235108, there is no canonical definition to state claims against.
-/

/-! ## A235108.P12317925028058494325

`∩[A009995(n+1), A108635(n+1)]`
-/

namespace A235108.P12317925028058494325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108635 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P12317925028058494325

/-! ## A235108.P1648708012410996934

`∩[A108635(n+1), A212372(n+1)]`
-/

namespace A235108.P1648708012410996934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108635 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P1648708012410996934

/-! ## A235108.P14486999749289716839

`∩[A108635(n+1), A308393(n+1)]`
-/

namespace A235108.P14486999749289716839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108635 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P14486999749289716839

/-! ## A235108.P4968531032262890392

`∩[A009995(n+1), A320969(n+1)]`
-/

namespace A235108.P4968531032262890392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P4968531032262890392

/-! ## A235108.P12730375693990785218

`∩[A009996(n+1), A320969(n+1)]`
-/

namespace A235108.P12730375693990785218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009996 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P12730375693990785218

/-! ## A235108.P231543211935798902

`∩[A108635(n+1), A320969(n+1)]`
-/

namespace A235108.P231543211935798902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108635 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P231543211935798902

/-! ## A235108.P4918325345871499547

`∩[A212372(n+1), A320969(n+1)]`
-/

namespace A235108.P4918325345871499547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212372 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P4918325345871499547

/-! ## A235108.P4566706047305746813

`∩[A001358(n+1), A009995(n+1)]`
-/

namespace A235108.P4566706047305746813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P4566706047305746813

/-! ## A235108.P11509702449160833250

`∩[A001358(n+1), A212372(n+1)]`
-/

namespace A235108.P11509702449160833250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212372 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235108.P11509702449160833250

/-! ## A235108.P462518773982281363

`filter[A212372(n+1), A064911(#)]`
-/

namespace A235108.P462518773982281363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212372 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A235108.P462518773982281363

/-!
# A235109: Averages q of twin prime pairs, such that q concatenated to q is also the average of a twin prime pair.

The programs for A235109, there is no canonical definition to state claims against.
-/

/-! ## A235109.P5475877058569061143

`A309934(1+n)+1`
-/

namespace A235109.P5475877058569061143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309934 (1 + n) + 1

end

end A235109.P5475877058569061143

/-! ## A235109.P3497027752391673032

`2*ceil(A309934(-xor(n, -1))/2)`
-/

namespace A235109.P3497027752391673032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(A309934 (-Int.xor (n : ℤ) (-1)).toNat : ℚ) / 2⌉

end

end A235109.P3497027752391673032

/-! ## A235109.P7408035294208025360

`2*ceil(A309934(A008619(2*n))/2)`
-/

namespace A235109.P7408035294208025360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(A309934 (A008619 (2 * n)).toNat : ℚ) / 2⌉

end

end A235109.P7408035294208025360

/-! ## A235109.P2842999512264634615

`2*ceil(A309934(A008611(3*n))/2)`
-/

namespace A235109.P2842999512264634615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(A309934 (A008611 (3 * n)).toNat : ℚ) / 2⌉

end

end A235109.P2842999512264634615

/-! ## A235109.P11716713122232513172

`A000124(n)-(∑[n]-A309934(-xor(n, -1)))`
-/

namespace A235109.P11716713122232513172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A309934 (-Int.xor (n : ℤ) (-1)).toNat)

end

end A235109.P11716713122232513172

/-! ## A235109.P2908131374483190199

`∑{d}[A309934(-xor(n, -1)), #]`
-/

namespace A235109.P2908131374483190199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309934 (-Int.xor (n : ℤ) (-1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A235109.P2908131374483190199

/-! ## A235109.P8878054028800674843

`∑{d}[A309934(A008611(3*n)), #]`
-/

namespace A235109.P8878054028800674843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309934 (A008611 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A235109.P8878054028800674843

/-! ## A235109.P5688823139578801922

`∑{d}[A309934(A008619(A005843(n))), #]`
-/

namespace A235109.P5688823139578801922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309934 (A008619 (A005843 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A235109.P5688823139578801922

/-! ## A235109.P2400119378167336904

`A000203(A309934(n+1))`
-/

namespace A235109.P2400119378167336904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A309934 (n + 1)).toNat

end

end A235109.P2400119378167336904

/-!
# A235110: Primes whose base-10 representation also represents a prime in base 13.

The programs for A235110, there is no canonical definition to state claims against.
-/

/-! ## A235110.P7299362627692614730

`p?[eq[1, A018783(A094823(n))]]`
-/

namespace A235110.P7299362627692614730
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 (A094823 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A235110.P7299362627692614730

/-! ## A235110.P3487775326305579348

`eq[A003415(A094823(n)), A231820(n+1)]`
-/

namespace A235110.P3487775326305579348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A094823 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231820 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235110.P3487775326305579348

/-! ## A235110.P9969133574032833949

`eq[A018783(n), A231820(A094823(n)+1)]`
-/

namespace A235110.P9969133574032833949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231820 (A094823 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235110.P9969133574032833949

/-! ## A235110.P10299594398330967285

`eq[2, A003415(n)+A003415(A094823(n))]`
-/

namespace A235110.P10299594398330967285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n + A003415 (A094823 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235110.P10299594398330967285

/-! ## A235110.P12418767457667803777

`p?[A118761(record[A230560(n+1)])]`
-/

namespace A235110.P12418767457667803777
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230560 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118761 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235110.P12418767457667803777

/-!
# A235112: a(n) = the largest of the M-indices of the trees with n vertices.

The programs for A235112, there is no canonical definition to state claims against.
-/

/-! ## A235112.P5903438490501021543

`A235111(∑[A000055(n+1)])`
-/

namespace A235112.P5903438490501021543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000055 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235111 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A235112.P5903438490501021543

/-! ## A235112.P12201716696365331576

`A102826(A065441(n))`
-/

namespace A235112.P12201716696365331576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102826 (A065441 n).toNat

end

end A235112.P12201716696365331576

/-! ## A235112.P18053075498812119142

`A061392(A176962(n+1))`
-/

namespace A235112.P18053075498812119142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061392 (A176962 (n + 1)).toNat

end

end A235112.P18053075498812119142

/-! ## A235112.P13651565783699212760

`A180121(A367691(n+1))`
-/

namespace A235112.P13651565783699212760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180121 (A367691 (n + 1)).toNat

end

end A235112.P13651565783699212760

/-!
# A235113: Irregular triangle read by rows: T(n,k) = number of independent vertex subsets of size k of the graph g_n obtained by attaching two pendant edges to each vertex of the complete graph K_n (0 <= k <= 2n).

The programs for A235113, there is no canonical definition to state claims against.
-/

/-! ## A235113.P11392584558317482828

`A273862(A235114(n)+1)`
-/

namespace A235113.P11392584558317482828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273862 (A235114 n + 1).toNat

end

end A235113.P11392584558317482828

/-! ## A235113.P16723994428633246217

`A274933(A235114(n)+1)`
-/

namespace A235113.P16723994428633246217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274933 (A235114 n + 1).toNat

end

end A235113.P16723994428633246217

/-!
# A235114: Irregular triangle read by rows: T(n,k) = number of independent vertex subsets of size k of the graph g_n obtained by attaching two pendant edges to each vertex of the star graph S_n (having n vertices).

The programs for A235114, there is no canonical definition to state claims against.
-/

/-! ## A235114.P15682193861393673884

`A235116(n)+A185284(A004273(n))`
-/

namespace A235114.P15682193861393673884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235116 n + A185284 (A004273 n).toNat

end

end A235114.P15682193861393673884

/-! ## A235114.P16486005985100563527

`A235116(n)+A185284(A025473(n+1))`
-/

namespace A235114.P16486005985100563527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235116 n + A185284 (A025473 (n + 1)).toNat

end

end A235114.P16486005985100563527

/-! ## A235114.P1454679893186925960

`A235116(n)+A185644(A083773(n+1))`
-/

namespace A235114.P1454679893186925960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235116 n + A185644 (A083773 (n + 1)).toNat

end

end A235114.P1454679893186925960

/-! ## A235114.P8858201660725998638

`A235116(n)+A185284(A186328(n+1))`
-/

namespace A235114.P8858201660725998638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235116 n + A185284 (A186328 (n + 1)).toNat

end

end A235114.P8858201660725998638

/-! ## A235114.P7094414673784328905

`A235116(n)+A185284(A186330(n+1))`
-/

namespace A235114.P7094414673784328905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235116 n + A185284 (A186330 (n + 1)).toNat

end

end A235114.P7094414673784328905

/-!
# A235115: Number of independent vertex subsets of the graph obtained by attaching two pendant edges to each vertex of the star graph S_n (having n vertices; see A235114).

The programs for A235115, the canonical program `A235115.P1326291988123840568` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235115 has offset 1).

The definition of A235115 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A235115.P1326291988123840568

`ogf((5-21x)/(1-9x+20x^2))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235115

/-- `ogf((5-21x)/(1-9x+20x^2))` -/
def P1326291988123840568.Spec : Prop :=
  ∀ n, P1326291988123840568.a n = A235115 (n + 1)

theorem P1326291988123840568.correct : P1326291988123840568.Spec := by
  intro n
  simp only [A235115, Nat.add_sub_cancel]

end A235115

/-! ## A235115.P2127806080699669811

`4*5^n+2^(2*(n+1)-2)`
-/

namespace A235115.P2127806080699669811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * 5 ^ n : ℚ) + (2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 2 : ℤ)

end

end A235115.P2127806080699669811

namespace A235115

/-- `4*5^n+2^(2*(n+1)-2)` -/
def P2127806080699669811.Spec : Prop :=
  ∀ n, P2127806080699669811.a n = (A235115 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2127806080699669811.correct : P2127806080699669811.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235115, Nat.add_sub_cancel, A235115.P2127806080699669811.a, A235115.P1326291988123840568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A235115

/-! ## A235115.P2165627585627120885

`9*a(n-1)-20*a(n-2)` with `a(0)=5, a(1)=24`
-/

namespace A235115.P2165627585627120885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 24] fun n a =>
  9 * a (n - 1) - 20 * a (n - 2)

end

end A235115.P2165627585627120885

namespace A235115

/-- `9*a(n-1)-20*a(n-2)` -/
def P2165627585627120885.Spec : Prop :=
  ∀ n, P2165627585627120885.a n = A235115 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2165627585627120885.correct : P2165627585627120885.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235115, Nat.add_sub_cancel, A235115.P2165627585627120885.a, A235115.P1326291988123840568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A235115

/-! ## A235115.P16562912899193229060

`∑{#}[1, 4*(5-#)^(n-#)]`
-/

namespace A235115.P16562912899193229060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 4 * (5 - (k : ℤ) : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A235115.P16562912899193229060

namespace A235115

/-- `∑{#}[1, 4*(5-#)^(n-#)]` -/
def P16562912899193229060.Spec : Prop :=
  ∀ n, P16562912899193229060.a n = (A235115 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16562912899193229060.correct : P16562912899193229060.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235115, Nat.add_sub_cancel, A235115.P16562912899193229060.f1, A235115.P16562912899193229060.a, A235115.P1326291988123840568.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A235115

/-! ## A235115.P10856799592660173607

`4*(a(n-1)+5^(n-1))` with `a(0)=5`
-/

namespace A235115.P10856799592660173607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  4 * (a (n - 1) + (5 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A235115.P10856799592660173607

namespace A235115

/-- `4*(a(n-1)+5^(n-1))` -/
def P10856799592660173607.Spec : Prop :=
  ∀ n, P10856799592660173607.a n = (A235115 (n + 1) : ℚ)

end A235115

/-! ## A235115.P10131710325216951657

`5*a(n-1)-4^(n-1)` with `a(0)=5`
-/

namespace A235115.P10131710325216951657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  5 * a (n - 1) - (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A235115.P10131710325216951657

namespace A235115

/-- `5*a(n-1)-4^(n-1)` -/
def P10131710325216951657.Spec : Prop :=
  ∀ n, P10131710325216951657.a n = (A235115 (n + 1) : ℚ)

end A235115

/-! ## A235115.P9142633749750430703

`Δ[A002450(n)+5^n]`
-/

namespace A235115.P9142633749750430703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002450 n + (5 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P9142633749750430703

namespace A235115

/-- `Δ[A002450(n)+5^n]` -/
def P9142633749750430703.Spec : Prop :=
  ∀ n, P9142633749750430703.a n = A235115 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9142633749750430703.correct : P9142633749750430703.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235115, Nat.add_sub_cancel, A235115.P9142633749750430703.f1, A235115.P9142633749750430703.a, A235115.P1326291988123840568.a, A002450, A002450.P11965591501849022414.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [5, -21] [1, -9, 20] [1, -5, 4] [1, -14, 69, -136, 80] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A235115

/-! ## A235115.P9592862823561050043

`Δ[5^n+A001045(2*n)]`
-/

namespace A235115.P9592862823561050043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) + A001045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P9592862823561050043

namespace A235115

/-- `Δ[5^n+A001045(2*n)]` -/
def P9592862823561050043.Spec : Prop :=
  ∀ n, P9592862823561050043.a n = A235115 (n + 1)

end A235115

/-! ## A235115.P14768447313537671416

`Δ[A024049(n)+A002450(n)]`
-/

namespace A235115.P14768447313537671416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024049 n + A002450 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P14768447313537671416

namespace A235115

/-- `Δ[A024049(n)+A002450(n)]` -/
def P14768447313537671416.Spec : Prop :=
  ∀ n, P14768447313537671416.a n = A235115 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14768447313537671416.correct : P14768447313537671416.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235115, Nat.add_sub_cancel, A235115.P14768447313537671416.f1, A235115.P14768447313537671416.a, A235115.P1326291988123840568.a, A002450, A002450.P11965591501849022414.a, A024049, A024049.P18010332611898517157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [5, -21] [1, -9, 20] [1, -5, 4] [1, -14, 69, -136, 80] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A235115

/-! ## A235115.P2932652569969846357

`Δ[A034474(n)+A002450(n)]`
-/

namespace A235115.P2932652569969846357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034474 n + A002450 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P2932652569969846357

namespace A235115

/-- `Δ[A034474(n)+A002450(n)]` -/
def P2932652569969846357.Spec : Prop :=
  ∀ n, P2932652569969846357.a n = A235115 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2932652569969846357.correct : P2932652569969846357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A235115] [A235115.P2932652569969846357.f1, A235115.P2932652569969846357.a, A235115.P1326291988123840568.a] [A002450, A002450.P11965591501849022414.a, A034474, A034474.P1568972853745923564.a]

end A235115

/-! ## A235115.P1357689880974763626

`Δ[A047849(n)+A000351(n)]`
-/

namespace A235115.P1357689880974763626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047849 n + A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P1357689880974763626

namespace A235115

/-- `Δ[A047849(n)+A000351(n)]` -/
def P1357689880974763626.Spec : Prop :=
  ∀ n, P1357689880974763626.a n = A235115 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1357689880974763626.correct : P1357689880974763626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A235115] [A235115.P1357689880974763626.f1, A235115.P1357689880974763626.a, A235115.P1326291988123840568.a] [A000351, A000351.P3157381177678935815.a, A047849, A047849.P12708568966129117375.a]

end A235115

/-! ## A235115.P14441796684663138364

`Δ[A001045(2*n)+A000351(n)]`
-/

namespace A235115.P14441796684663138364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (2 * n) + A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P14441796684663138364

namespace A235115

/-- `Δ[A001045(2*n)+A000351(n)]` -/
def P14441796684663138364.Spec : Prop :=
  ∀ n, P14441796684663138364.a n = A235115 (n + 1)

end A235115

/-! ## A235115.P6072862693990960530

`Δ[A047849(n)+2*A034478(n)]`
-/

namespace A235115.P6072862693990960530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047849 n + 2 * A034478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P6072862693990960530

namespace A235115

/-- `Δ[A047849(n)+2*A034478(n)]` -/
def P6072862693990960530.Spec : Prop :=
  ∀ n, P6072862693990960530.a n = A235115 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6072862693990960530.correct : P6072862693990960530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A235115] [A235115.P6072862693990960530.f1, A235115.P6072862693990960530.a, A235115.P1326291988123840568.a] [A034478, A034478.P14299507060647208907.a, A047849, A047849.P12708568966129117375.a]

end A235115

/-! ## A235115.P17219536152267970430

`Δ[A047849(n)+2*A137410(n)]`
-/

namespace A235115.P17219536152267970430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047849 n + 2 * A137410 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P17219536152267970430

namespace A235115

/-- `Δ[A047849(n)+2*A137410(n)]` -/
def P17219536152267970430.Spec : Prop :=
  ∀ n, P17219536152267970430.a n = A235115 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17219536152267970430.correct : P17219536152267970430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A235115] [A235115.P17219536152267970430.f1, A235115.P17219536152267970430.a, A235115.P1326291988123840568.a] [A047849, A047849.P12708568966129117375.a, A137410, A137410.P13624639356729944103.a]

end A235115

/-! ## A235115.P4548377113333624103

`Δ[A056487(2*n)-A084247(2*n)]`
-/

namespace A235115.P4548377113333624103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056487 (2 * n) - A084247 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P4548377113333624103

namespace A235115

/-- `Δ[A056487(2*n)-A084247(2*n)]` -/
def P4548377113333624103.Spec : Prop :=
  ∀ n, P4548377113333624103.a n = A235115 (n + 1)

end A235115

/-! ## A235115.P15060145096062383693

`Δ[A047849(n)+Δ[A003463(n)]]`
-/

namespace A235115.P15060145096062383693
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047849 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235115.P15060145096062383693

namespace A235115

/-- `Δ[A047849(n)+Δ[A003463(n)]]` -/
def P15060145096062383693.Spec : Prop :=
  ∀ n, P15060145096062383693.a n = A235115 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15060145096062383693.correct : P15060145096062383693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A235115] [A235115.P15060145096062383693.f2, A235115.P15060145096062383693.f1, A235115.P15060145096062383693.a, A235115.P1326291988123840568.a] [A003463, A003463.P9179413395597355560.a, A047849, A047849.P12708568966129117375.a]

end A235115

/-!
# A235116: Irregular triangle read by rows: T(n,k) = number of independent vertex subsets of size k of the graph g_n obtained by attaching two pendant edges to each vertex of the path graph P_n (having n vertices).

The programs for A235116, there is no canonical definition to state claims against.
-/

/-! ## A235116.P9415935150665284480

`A235114(n)-A185284(A004273(n))`
-/

namespace A235116.P9415935150665284480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235114 n - A185284 (A004273 n).toNat

end

end A235116.P9415935150665284480

/-! ## A235116.P5736484259450710459

`A235114(n)-A185284(A025473(n+1))`
-/

namespace A235116.P5736484259450710459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235114 n - A185284 (A025473 (n + 1)).toNat

end

end A235116.P5736484259450710459

/-! ## A235116.P18012568699074003154

`A235114(n)-A185644(A083773(n+1))`
-/

namespace A235116.P18012568699074003154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235114 n - A185644 (A083773 (n + 1)).toNat

end

end A235116.P18012568699074003154

/-! ## A235116.P4066963422145728222

`A235114(n)-A185284(A186328(n+1))`
-/

namespace A235116.P4066963422145728222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235114 n - A185284 (A186328 (n + 1)).toNat

end

end A235116.P4066963422145728222

/-! ## A235116.P15106558221548649544

`A235114(n)-A185284(A186330(n+1))`
-/

namespace A235116.P15106558221548649544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235114 n - A185284 (A186330 (n + 1)).toNat

end

end A235116.P15106558221548649544

/-!
# A235118: Number of independent vertex subsets of the graph obtained by attaching two pendant edges to each vertex of the ladder graph L_n (L_n is the 2 X n grid graph; see A235117).

The programs for A235118, the canonical program `A235118.P628050404446920226` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235118 has offset 0).

The definition of A235118 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A235118.P14285716813147273932

`ogf((1+4x)/(1-20x-64x^2))`
-/

namespace A235118.P14285716813147273932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -20, -64] n

end

end A235118.P14285716813147273932

namespace A235118

/-- `ogf((1+4x)/(1-20x-64x^2))` -/
def P14285716813147273932.Spec : Prop :=
  ∀ n, P14285716813147273932.a n = A235118 n

/-- Found by the tactic `generating_function`. -/
theorem P14285716813147273932.correct : P14285716813147273932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235118, Nat.add_sub_cancel, A235118.P14285716813147273932.a, A235118.P628050404446920226.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A235118

/-! ## A235118.P628050404446920226

`20*a(n-1)+64*a(n-2)` with `a(0)=1, a(1)=24`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235118

/-- `20*a(n-1)+64*a(n-2)` -/
def P628050404446920226.Spec : Prop :=
  ∀ n, (P628050404446920226.a n : ℤ) = A235118 n

theorem P628050404446920226.correct : P628050404446920226.Spec := by
  intro n
  simp only [A235118]

end A235118

/-! ## A235118.P14981950772559525630

`4^n*A126501(n)`
-/

namespace A235118.P14981950772559525630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A126501 n

end

end A235118.P14981950772559525630

namespace A235118

/-- `4^n*A126501(n)` -/
def P14981950772559525630.Spec : Prop :=
  ∀ n, P14981950772559525630.a n = A235118 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14981950772559525630.correct : P14981950772559525630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A235118] [A235118.P14981950772559525630.a, A235118.P628050404446920226.a] [A126501, A126501.P13747091634572302499.a]

end A235118

/-! ## A235118.P13009619360954309744

`A126501(n)*A277773(2*n)`
-/

namespace A235118.P13009619360954309744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126501 n * A277773 (2 * n)

end

end A235118.P13009619360954309744

namespace A235118

/-- `A126501(n)*A277773(2*n)` -/
def P13009619360954309744.Spec : Prop :=
  ∀ n, P13009619360954309744.a n = A235118 n

end A235118

/-! ## A235118.P7930831510829633010

`A126501(n)*A131577(n+1)²`
-/

namespace A235118.P7930831510829633010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126501 n * A131577 (n + 1) ^ 2

end

end A235118.P7930831510829633010

namespace A235118

/-- `A126501(n)*A131577(n+1)²` -/
def P7930831510829633010.Spec : Prop :=
  ∀ n, P7930831510829633010.a n = A235118 n

end A235118

/-! ## A235118.P16324169478669036734

`A126501(n)*A131577(2*n+1)`
-/

namespace A235118.P16324169478669036734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126501 n * A131577 (2 * n + 1)

end

end A235118.P16324169478669036734

namespace A235118

/-- `A126501(n)*A131577(2*n+1)` -/
def P16324169478669036734.Spec : Prop :=
  ∀ n, P16324169478669036734.a n = A235118 n

end A235118

/-!
# A235120: a(n) = b((n+1)/2)^2 if n is odd and a(n) = b(n/2)*b(n/2+1) if n is even, where b = A057452.

The programs for A235120, there is no canonical definition to state claims against.
-/

/-! ## A235120.P17783060687070154724

`A235112(n+7)`
-/

namespace A235120.P17783060687070154724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235112 (n + 7)

end

end A235120.P17783060687070154724

/-!
# A235123: The rounded atom-bond connectivity (ABC) of the rooted tree with Matula-Goebel number n (n >= 2).

The programs for A235123, there is no canonical definition to state claims against.
-/

/-! ## A235123.P12258522468462639391

`floor(log(A271227(n+1)%A141214(n)))`
-/

namespace A235123.P12258522468462639391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (Int.tmod (A271227 (n + 1)) (A141214 n) : ℝ)⌋

end

end A235123.P12258522468462639391

/-! ## A235123.P8674761961710854382

`A004218(A102363(n)*A337880(n+1))`
-/

namespace A235123.P8674761961710854382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004218 (A102363 n * A337880 (n + 1)).toNat

end

end A235123.P8674761961710854382

/-!
# A235124: The rounded harmonic index of the rooted tree with Matula number n (n>=2).

The programs for A235124, there is no canonical definition to state claims against.
-/

/-! ## A235124.P4821987068856813074

`A235125(n+2)-A080224(A254761(n+1))`
-/

namespace A235124.P4821987068856813074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235125 (n + 2) - A080224 (A254761 (n + 1)).toNat

end

end A235124.P4821987068856813074

/-! ## A235124.P15600665363371380129

`A038605(A193404(n+2)+1)-A080224(A254761(n+1))`
-/

namespace A235124.P15600665363371380129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038605 (A193404 (n + 2) + 1).toNat - A080224 (A254761 (n + 1)).toNat

end

end A235124.P15600665363371380129

/-! ## A235124.P16551132515695891557

`A043565(A197188(n+2))`
-/

namespace A235124.P16551132515695891557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043565 (A197188 (n + 2)).toNat

end

end A235124.P16551132515695891557

/-!
# A235125: The rounded sum-connectivity index of the rooted tree with Matula number n (n >= 2).

The programs for A235125, there is no canonical definition to state claims against.
-/

/-! ## A235125.P17240189877376745282

`A038605(A193404(2+n)+1)`
-/

namespace A235125.P17240189877376745282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038605 (A193404 (2 + n) + 1).toNat

end

end A235125.P17240189877376745282

/-! ## A235125.P5808044180405924830

`A235124(C(A014963(n+1), 47)+n+2)`
-/

namespace A235125.P5808044180405924830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235124 (Nat.choose (A014963 (n + 1)).toNat 47 + n + 2)

end

end A235125.P5808044180405924830

/-! ## A235125.P2360458161241038041

`or(A025456(A034443(n+1)), A235124(n+2))`
-/

namespace A235125.P2360458161241038041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025456 (A034443 (n + 1)).toNat) (A235124 (n + 2))

end

end A235125.P2360458161241038041

/-! ## A235125.P7253146739175618050

`A235124(n+2)+A080224(A254761(n+1))`
-/

namespace A235125.P7253146739175618050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235124 (n + 2) + A080224 (A254761 (n + 1)).toNat

end

end A235125.P7253146739175618050

/-! ## A235125.P11787071332116044920

`A235124(or(n+2, A034443(n+1)))`
-/

namespace A235125.P11787071332116044920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235124 (Int.lor (n + 2 : ℤ) (A034443 (n + 1))).toNat

end

end A235125.P11787071332116044920

/-!
# A235126: Primes whose base-10 representation also represents a prime in base 17.

The programs for A235126, there is no canonical definition to state claims against.
-/

/-! ## A235126.P2769704739516826566

`A156756(eq[A109720(n), A304717(n+1)])`
-/

namespace A235126.P2769704739516826566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109720 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156756 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A235126.P2769704739516826566

/-! ## A235126.P2783355051465207490

`p?[A118761(p?[round(8*n/7)]+1)]`
-/

namespace A235126.P2783355051465207490
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118761 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235126.P2783355051465207490

/-! ## A235126.P3290857498238601094

`p?[A140281(A000040(n+1))]`
-/

namespace A235126.P3290857498238601094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140281 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235126.P3290857498238601094

/-! ## A235126.P9211096791484322167

`∩[A106639(n+1), A111228(n)]`
-/

namespace A235126.P9211096791484322167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111228 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235126.P9211096791484322167

/-! ## A235126.P6403842587290004761

`∩[A106639(n+1), A140281(n)]`
-/

namespace A235126.P6403842587290004761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140281 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235126.P6403842587290004761

/-!
# A235127: Greatest k such that 4^k divides n.

The programs for A235127, the canonical program `A235127.P8905150617845479155` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235127 has offset 1).

The definition of A235127 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A235127.P17729758249687883647

`val(n+1, 4)`
-/

namespace A235127.P17729758249687883647
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 4

end

end A235127.P17729758249687883647

namespace A235127

/-- `val(n+1, 4)` -/
def P17729758249687883647.Spec : Prop :=
  ∀ n, (P17729758249687883647.a n : ℤ) = A235127 (n + 1)

end A235127

/-! ## A235127.P8905150617845479155

`A004526(A007814(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A235127

/-- `A004526(A007814(n+1))` -/
def P8905150617845479155.Spec : Prop :=
  ∀ n, P8905150617845479155.a n = A235127 (n + 1)

theorem P8905150617845479155.correct : P8905150617845479155.Spec := by
  intro n
  simp only [A235127, Nat.add_sub_cancel]

end A235127

/-! ## A235127.P10902450337262806020

`dr(val(abs(xor(n, -1)), 4))`
-/

namespace A235127.P10902450337262806020
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.valuation |Int.xor (n : ℤ) (-1)|.toNat 4 : ℤ)

end

end A235127.P10902450337262806020

namespace A235127

/-- `dr(val(abs(xor(n, -1)), 4))` -/
def P10902450337262806020.Spec : Prop :=
  ∀ n, (P10902450337262806020.a n : ℤ) = A235127 (n + 1)

end A235127

/-! ## A235127.P864398930266870897

`floor(log2(sqrt(xor(n, 1+n))))`
-/

namespace A235127.P864398930266870897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (Real.sqrt (Nat.xor n (1 + n) : ℝ))⌋

end

end A235127.P864398930266870897

namespace A235127

/-- `floor(log2(sqrt(xor(n, 1+n))))` -/
def P864398930266870897.Spec : Prop :=
  ∀ n, P864398930266870897.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P16645119866965357445

`floor(log2(xor(n+1, n))/2)`
-/

namespace A235127.P16645119866965357445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (Nat.xor (n + 1) n : ℝ) / 2⌋

end

end A235127.P16645119866965357445

namespace A235127

/-- `floor(log2(xor(n+1, n))/2)` -/
def P16645119866965357445.Spec : Prop :=
  ∀ n, P16645119866965357445.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P4982292771800532912

`val(∑[4*or(3, n)], 4)-1`
-/

namespace A235127.P4982292771800532912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.lor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 4 : ℤ) - 1

end

end A235127.P4982292771800532912

namespace A235127

/-- `val(∑[4*or(3, n)], 4)-1` -/
def P4982292771800532912.Spec : Prop :=
  ∀ n, P4982292771800532912.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P17191534657939622776

`dr(val(1-(n-2*n), 4))`
-/

namespace A235127.P17191534657939622776
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.valuation (1 - ((n : ℤ) - (2 * n : ℤ))).toNat 4 : ℤ)

end

end A235127.P17191534657939622776

namespace A235127

/-- `dr(val(1-(n-2*n), 4))` -/
def P17191534657939622776.Spec : Prop :=
  ∀ n, (P17191534657939622776.a n : ℤ) = A235127 (n + 1)

end A235127

/-! ## A235127.P10195524826226338258

`and(n, val(Δ[n²²]-n, 4))`
-/

namespace A235127.P10195524826226338258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (SequenceMachineLib.valuation ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat 4)

end

end A235127.P10195524826226338258

namespace A235127

/-- `and(n, val(Δ[n²²]-n, 4))` -/
def P10195524826226338258.Spec : Prop :=
  ∀ n, (P10195524826226338258.a n : ℤ) = A235127 (n + 1)

end A235127

/-! ## A235127.P17035202656584973405

`Δ[a(floor(n/4))+n]-1` with `a(0)=0`
-/

namespace A235127.P17035202656584973405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 4⌋.toNat + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A235127.P17035202656584973405

namespace A235127

/-- `Δ[a(floor(n/4))+n]-1` -/
def P17035202656584973405.Spec : Prop :=
  ∀ n, P17035202656584973405.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P6335389248588239810

`floor(log2(or(n, n+1)-n)/2)`
-/

namespace A235127.P6335389248588239810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((Nat.lor n (n + 1) : ℤ) - (n : ℤ) : ℝ) / 2⌋

end

end A235127.P6335389248588239810

namespace A235127

/-- `floor(log2(or(n, n+1)-n)/2)` -/
def P6335389248588239810.Spec : Prop :=
  ∀ n, P6335389248588239810.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P12547983797245008437

`floor(val(2*n-(n-1), 2)/2)`
-/

namespace A235127.P12547983797245008437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.valuation ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat 2 : ℚ) / 2⌋

end

end A235127.P12547983797245008437

namespace A235127

/-- `floor(val(2*n-(n-1), 2)/2)` -/
def P12547983797245008437.Spec : Prop :=
  ∀ n, P12547983797245008437.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P17794904839926631011

`floor(log2(and(n+1, -(n+1)))/2)`
-/

namespace A235127.P17794904839926631011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℝ) / 2⌋

end

end A235127.P17794904839926631011

namespace A235127

/-- `floor(log2(and(n+1, -(n+1)))/2)` -/
def P17794904839926631011.Spec : Prop :=
  ∀ n, P17794904839926631011.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P10598028420239120632

`∑{p}[n-1, val(2*n-(n-1), #²)]`
-/

namespace A235127.P10598028420239120632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, SequenceMachineLib.valuation ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat (p ^ 2)

end

end A235127.P10598028420239120632

namespace A235127

/-- `∑{p}[n-1, val(2*n-(n-1), #²)]` -/
def P10598028420239120632.Spec : Prop :=
  ∀ n, (P10598028420239120632.a n : ℤ) = A235127 (n + 1)

end A235127

/-! ## A235127.P15665551383067705366

`Δ[A054893(n)]`
-/

namespace A235127.P15665551383067705366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235127.P15665551383067705366

namespace A235127

/-- `Δ[A054893(n)]` -/
def P15665551383067705366.Spec : Prop :=
  ∀ n, P15665551383067705366.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P12578795778115069989

`A115362(n)-1`
-/

namespace A235127.P12578795778115069989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115362 n - 1

end

end A235127.P12578795778115069989

namespace A235127

/-- `A115362(n)-1` -/
def P12578795778115069989.Spec : Prop :=
  ∀ n, P12578795778115069989.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P8762927727359684532

`Δ[A087069(n)]-1`
-/

namespace A235127.P8762927727359684532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087069 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A235127.P8762927727359684532

namespace A235127

/-- `Δ[A087069(n)]-1` -/
def P8762927727359684532.Spec : Prop :=
  ∀ n, P8762927727359684532.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P9086437142145223076

`log2(sqrt(A234957(n+1)))`
-/

namespace A235127.P9086437142145223076
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Real.sqrt (A234957 (n + 1) : ℝ))

end

end A235127.P9086437142145223076

namespace A235127

/-- `log2(sqrt(A234957(n+1)))` -/
def P9086437142145223076.Spec : Prop :=
  ∀ n, P9086437142145223076.a n = (A235127 (n + 1) : ℝ)

end A235127

/-! ## A235127.P1027522024376063332

`ceil(ratio[A277872(n)])-1`
-/

namespace A235127.P1027522024376063332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉ - 1

end

end A235127.P1027522024376063332

namespace A235127

/-- `ceil(ratio[A277872(n)])-1` -/
def P1027522024376063332.Spec : Prop :=
  ∀ n, P1027522024376063332.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P5895894793242120226

`A244415(2*(n+1))-1`
-/

namespace A235127.P5895894793242120226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244415 (2 * (n + 1)) - 1

end

end A235127.P5895894793242120226

namespace A235127

/-- `A244415(2*(n+1))-1` -/
def P5895894793242120226.Spec : Prop :=
  ∀ n, P5895894793242120226.a n = A235127 (n + 1)

end A235127

/-! ## A235127.P275283839189726721

`A007814(A000188(n+1))`
-/

namespace A235127.P275283839189726721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A000188 (n + 1)).toNat

end

end A235127.P275283839189726721

namespace A235127

/-- `A007814(A000188(n+1))` -/
def P275283839189726721.Spec : Prop :=
  ∀ n, P275283839189726721.a n = A235127 (n + 1)

end A235127

/-!
# A235128: Expansion of e.g.f. 1/(1 - sin(7*x))^(1/7).

The programs for A235128, there is no canonical definition to state claims against.
-/

/-! ## A235128.P7315993014330311434

`A059893(8*(2*a(n-1)-a(n-2)))` with `a(0)=1, a(1)=1`
-/

namespace A235128.P7315993014330311434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A059893 (8 * (2 * a (n - 1) - a (n - 2))).toNat

end

end A235128.P7315993014330311434

/-!
# A235129: E.g.f. satisfies: A'(x) = 1 + A(x)*exp(A(x)).

The programs for A235129, there is no canonical definition to state claims against.
-/

/-! ## A235129.P15695834639149214153

`round(root(A099685(n), 5))`
-/

namespace A235129.P15695834639149214153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A099685 n : ℝ) ^ (1 / (5 : ℝ)))

end

end A235129.P15695834639149214153

/-! ## A235129.P14068512621450246994

`A025454(7*(4^n-1))`
-/

namespace A235129.P14068512621450246994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 (7 * ((4 ^ n : ℤ) - 1)).toNat

end

end A235129.P14068512621450246994

/-!
# A235131: E.g.f. 1/(1 - tan(2*x))^(1/2).

The programs for A235131, there is no canonical definition to state claims against.
-/

/-! ## A235131.P9073058826689218765

`A004614(∑[A280006(n+1)]+1)`
-/

namespace A235131.P9073058826689218765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280006 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004614 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A235131.P9073058826689218765

/-! ## A235131.P10636226141192952438

`A289207(A007767(n))+A132228(n)`
-/

namespace A235131.P10636226141192952438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A007767 n).toNat + A132228 n

end

end A235131.P10636226141192952438

/-!
# A235133: Numbers whose (decimal) digits are a permutation of 1...n for some n, such that for all k in {1,...,n} the first k digits form a number divisible by k, when considered as representation in base n+1.

The programs for A235133, there is no canonical definition to state claims against.
-/

/-! ## A235133.P16916051211043485227

`A269751(A078408(n))`
-/

namespace A235133.P16916051211043485227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269751 (A078408 n).toNat

end

end A235133.P16916051211043485227

/-!
# A235134: Expansion of e.g.f. 1/(1 - sinh(2*x))^(1/2).

The programs for A235134, there is no canonical definition to state claims against.
-/

/-! ## A235134.P3890328755157678951

`∑{#}[n, A001147(#)*2^(n-#)*A136630(C(n+1, 2)+#)]`
-/

namespace A235134.P3890328755157678951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A001147 k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A136630 (Nat.choose (n + 1) 2 + k) : ℚ)

end

end A235134.P3890328755157678951

/-! ## A235134.P7289734817880237229

`or(1, A235049(A244594(n)))`
-/

namespace A235134.P7289734817880237229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A235049 (A244594 n).toNat)

end

end A235134.P7289734817880237229

/-!
# A235135: Expansion of e.g.f. 1/(1 - sinh(3*x))^(1/3).

The programs for A235135, there is no canonical definition to state claims against.
-/

/-! ## A235135.P1417183161783270708

`∑{#}[n, A007559(#)*3^(n-#)*A136630(C(n+1, 2)+#)]`
-/

namespace A235135.P1417183161783270708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A007559 k : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A136630 (Nat.choose (n + 1) 2 + k) : ℚ)

end

end A235135.P1417183161783270708

/-!
# A235136: a(n) = (2*n - 1) * a(n-2) for n>1, a(0) = a(1) = 1.

The programs for A235136, the canonical program `A235136.P16117518247705163600` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235136 has offset 0).

The definition of A235136 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-1)*a(n-2)` (program `A235136.P16117518247705163600`, by `A235136.P16117518247705163600.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A235136.P16117518247705163600

`(2*n-1)*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235136

/-- `(2*n-1)*a(n-2)` -/
def P16117518247705163600.Spec : Prop :=
  ∀ n, P16117518247705163600.a n = A235136 n

theorem P16117518247705163600.correct : P16117518247705163600.Spec := by
  intro n
  simp only [A235136]

end A235136

/-! ## A235136.P17073252153279264278

`∏[(n-1+n)/a(n-1)]` with `a(0)=1`
-/

namespace A235136.P17073252153279264278
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1 + (n : ℤ) : ℚ) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A235136.P17073252153279264278

namespace A235136

/-- `∏[(n-1+n)/a(n-1)]` -/
def P17073252153279264278.Spec : Prop :=
  ∀ n, P17073252153279264278.a n = (A235136 n : ℚ)

end A235136

/-! ## A235136.P14622225310375064221

`filter[A007662(n), #%2]`
-/

namespace A235136.P14622225310375064221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A235136.P14622225310375064221

namespace A235136

/-- `filter[A007662(n), #%2]` -/
def P14622225310375064221.Spec : Prop :=
  ∀ n, P14622225310375064221.a n = A235136 n

end A235136

/-! ## A235136.P6395628965373806931

`A007662(comp[2*(n+1)])`
-/

namespace A235136.P6395628965373806931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007662 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A235136.P6395628965373806931

namespace A235136

/-- `A007662(comp[2*(n+1)])` -/
def P6395628965373806931.Spec : Prop :=
  ∀ n, P6395628965373806931.a n = A235136 n

end A235136

/-! ## A235136.P10785678783741216048

`A196265(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A235136.P10785678783741216048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A196265 (n + 1) - a (n - 1)

end

end A235136.P10785678783741216048

namespace A235136

/-- `A196265(n+1)-a(n-1)` -/
def P10785678783741216048.Spec : Prop :=
  ∀ n, P10785678783741216048.a n = A235136 n

end A235136

/-! ## A235136.P11823346370957866763

`A196265(n+2)-A007662(2*n+1)`
-/

namespace A235136.P11823346370957866763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196265 (n + 2) - A007662 (2 * n + 1)

end

end A235136.P11823346370957866763

namespace A235136

/-- `A196265(n+2)-A007662(2*n+1)` -/
def P11823346370957866763.Spec : Prop :=
  ∀ n, P11823346370957866763.a n = A235136 n

end A235136

/-! ## A235136.P9148280198992260613

`A249100(C(n, 2))`
-/

namespace A235136.P9148280198992260613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249100 (Nat.choose n 2)

end

end A235136.P9148280198992260613

namespace A235136

/-- `A249100(C(n, 2))` -/
def P9148280198992260613.Spec : Prop :=
  ∀ n, P9148280198992260613.a n = A235136 n

end A235136

/-! ## A235136.P6328224272978090179

`A214916(2*n)/A007662(2*n)`
-/

namespace A235136.P6328224272978090179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A214916 (2 * n) : ℚ) / (A007662 (2 * n) : ℚ)

end

end A235136.P6328224272978090179

namespace A235136

/-- `A214916(2*n)/A007662(2*n)` -/
def P6328224272978090179.Spec : Prop :=
  ∀ n, P6328224272978090179.a n = (A235136 n : ℚ)

end A235136

/-! ## A235136.P10280461242043287114

`A001147(n+1)/A007662(2*n+1)`
-/

namespace A235136.P10280461242043287114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001147 (n + 1) : ℚ) / (A007662 (2 * n + 1) : ℚ)

end

end A235136.P10280461242043287114

namespace A235136

/-- `A001147(n+1)/A007662(2*n+1)` -/
def P10280461242043287114.Spec : Prop :=
  ∀ n, P10280461242043287114.a n = (A235136 n : ℚ)

end A235136

/-! ## A235136.P9039057872721853453

`A006882(2*n+1)/A007662(2*n+1)`
-/

namespace A235136.P9039057872721853453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006882 (2 * n + 1) : ℚ) / (A007662 (2 * n + 1) : ℚ)

end

end A235136.P9039057872721853453

namespace A235136

/-- `A006882(2*n+1)/A007662(2*n+1)` -/
def P9039057872721853453.Spec : Prop :=
  ∀ n, P9039057872721853453.a n = (A235136 n : ℚ)

end A235136

/-!
# A235137: a(n) = Sum_{k = 1..n} k^phi(n), where phi(n) = A000010(n).

The programs for A235137, the canonical program `A235137.P3028228955987908445` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235137 has offset 1).

The definition of A235137 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A235137.anchor (n : ℕ) : (A235137 (n + 1) : ℚ) = ∑ k ∈ Finset.range (n + 1), (k + 1 : ℚ) ^ (A000010 (n + 1) : ℤ)` in `Proof.A235.A235137`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A235137.P3028228955987908445

`∑{#}[n, (#+1)^A000010(n+1)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A235137

/-- `∑{#}[n, (#+1)^A000010(n+1)]` -/
def P3028228955987908445.Spec : Prop :=
  ∀ n, P3028228955987908445.a n = (A235137 (n + 1) : ℚ)

end A235137

/-!
# A235138: a(n) = Sum_{k=1..n} k^phi(n) (mod n) where phi(n) = A000010(n).

The programs for A235138, the canonical program `A235138.P7702375994188213758` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235138 has offset 1).

The definition of A235138 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235138.P7702375994188213758

`∑{p}[n+1, (n+1)*n/#]%(n+1)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235138

/-- `∑{p}[n+1, (n+1)*n/#]%(n+1)` -/
def P7702375994188213758.Spec : Prop :=
  ∀ n, P7702375994188213758.a n = A235138 (n + 1)

theorem P7702375994188213758.correct : P7702375994188213758.Spec := by
  intro n
  simp only [A235138, Nat.add_sub_cancel]

end A235138

/-! ## A235138.P17765851932114043889

`A065968(1+n)%(n+1)`
-/

namespace A235138.P17765851932114043889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065968 (1 + n)) (n + 1 : ℤ)

end

end A235138.P17765851932114043889

namespace A235138

/-- `A065968(1+n)%(n+1)` -/
def P17765851932114043889.Spec : Prop :=
  ∀ n, P17765851932114043889.a n = A235138 (n + 1)

end A235138

/-! ## A235138.P631776480224267596

`(A065967(n+1)*n)%(n+1)`
-/

namespace A235138.P631776480224267596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065967 (n + 1) * (n : ℤ)) (n + 1 : ℤ)

end

end A235138.P631776480224267596

namespace A235138

/-- `(A065967(n+1)*n)%(n+1)` -/
def P631776480224267596.Spec : Prop :=
  ∀ n, P631776480224267596.a n = A235138 (n + 1)

end A235138

/-! ## A235138.P7764982174613635118

`(A069359(n+1)*n)%(n+1)`
-/

namespace A235138.P7764982174613635118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069359 (n + 1) * (n : ℤ)) (n + 1 : ℤ)

end

end A235138.P7764982174613635118

namespace A235138

/-- `(A069359(n+1)*n)%(n+1)` -/
def P7764982174613635118.Spec : Prop :=
  ∀ n, P7764982174613635118.a n = A235138 (n + 1)

end A235138

/-! ## A235138.P10255657121785129314

`∑{d}[n+1, n*A117494(#)]%(n+1)`
-/

namespace A235138.P10255657121785129314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ d ∈ Nat.divisors (f1 n), (n : ℤ) * A117494 d) (n + 1 : ℤ)

end

end A235138.P10255657121785129314

namespace A235138

/-- `∑{d}[n+1, n*A117494(#)]%(n+1)` -/
def P10255657121785129314.Spec : Prop :=
  ∀ n, P10255657121785129314.a n = A235138 (n + 1)

end A235138

/-! ## A235138.P5046905804213119946

`(n*∑[A052467(n+1)])%(n+1)`
-/

namespace A235138.P5046905804213119946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052467 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)) (n + 1 : ℤ)

end

end A235138.P5046905804213119946

namespace A235138

/-- `(n*∑[A052467(n+1)])%(n+1)` -/
def P5046905804213119946.Spec : Prop :=
  ∀ n, P5046905804213119946.a n = A235138 (n + 1)

end A235138

/-! ## A235138.P3630278723176441821

`(A069359((n+1)²)-A069359(n+1))%(n+1)`
-/

namespace A235138.P3630278723176441821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069359 ((n + 1) ^ 2) - A069359 (n + 1)) (n + 1 : ℤ)

end

end A235138.P3630278723176441821

namespace A235138

/-- `(A069359((n+1)²)-A069359(n+1))%(n+1)` -/
def P3630278723176441821.Spec : Prop :=
  ∀ n, P3630278723176441821.a n = A235138 (n + 1)

end A235138

/-! ## A235138.P9950753213671599166

`A235137(n+1)%(n+1)`
-/

namespace A235138.P9950753213671599166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A235137 (n + 1)) (n + 1 : ℤ)

end

end A235138.P9950753213671599166

namespace A235138

/-- `A235137(n+1)%(n+1)` -/
def P9950753213671599166.Spec : Prop :=
  ∀ n, P9950753213671599166.a n = A235138 (n + 1)

end A235138

/-!
# A235139: Twin primes p, p+2 such that p+1 is a primary pseudoperfect number.

The programs for A235139, there is no canonical definition to state claims against.
-/

/-! ## A235139.P6376601434924491585

`A216824(or(1, n))+Δ[or(1, n)]`
-/

namespace A235139.P6376601434924491585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216824 (Nat.lor 1 n) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A235139.P6376601434924491585

/-!
# A235141: First differences of A234300.

The programs for A235141, there is no canonical definition to state claims against.
-/

/-! ## A235141.P4888313415176320406

`A234300(n+1)-A234300(n)`
-/

namespace A235141.P4888313415176320406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234300 (n + 1) - A234300 n

end

end A235141.P4888313415176320406

/-! ## A235141.P11905113149937103710

`Δ[A234300(n)]`
-/

namespace A235141.P11905113149937103710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234300 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235141.P11905113149937103710

/-! ## A235141.P15567464606058697107

`A234300(n+1)+A001478(A234300(n)+1)+1`
-/

namespace A235141.P15567464606058697107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234300 (n + 1) + (A001478 (A234300 n + 1).toNat + 1)

end

end A235141.P15567464606058697107

/-! ## A235141.P7583516766903343023

`Δ[A334195(n+1)+A001221(A003418(n))]`
-/

namespace A235141.P7583516766903343023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334195 (n + 1) + A001221 (A003418 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235141.P7583516766903343023

/-!
# A235142: Numbers k such that A235141(k) = -1.

The programs for A235142, there is no canonical definition to state claims against.
-/

/-! ## A235142.P7736652814230725927

`A235386(n+2)-1`
-/

namespace A235142.P7736652814230725927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235386 (n + 2) - 1

end

end A235142.P7736652814230725927

/-! ## A235142.P2844047366485525651

`∑[abs(Δ[A235386(n+1)])]`
-/

namespace A235142.P2844047366485525651
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235386 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235142.P2844047366485525651

/-! ## A235142.P12555722249856921800

`eq[1, A235141(n+2)]+1`
-/

namespace A235142.P12555722249856921800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235141 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A235142.P12555722249856921800

/-! ## A235142.P3612948964341564893

`A004442(A235386(n+2))`
-/

namespace A235142.P3612948964341564893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A235386 (n + 2)).toNat

end

end A235142.P3612948964341564893

/-! ## A235142.P11749613242761529248

`eq[1, A235141(A114112(n+2))]`
-/

namespace A235142.P11749613242761529248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235141 (A114112 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235142.P11749613242761529248

/-!
# A235143: Positions of -2 in A235141, the first differences of A234300.

The programs for A235143, the canonical program `A235143.P16098229146506641936` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235143 has offset 1).

The definition of A235143 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1533 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235143.P8315481464452217043

`eq[-2, A235141(n+1)]+1`
-/

namespace A235143.P8315481464452217043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235141 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A235143.P8315481464452217043

namespace A235143

/-- `eq[-2, A235141(n+1)]+1` -/
def P8315481464452217043.Spec : Prop :=
  ∀ n, (P8315481464452217043.a n : ℤ) = A235143 (n + 1)

end A235143

/-! ## A235143.P10118608439011548458

`eq[2, -A235141(or(n, A000038(n)))]`
-/

namespace A235143.P10118608439011548458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A235141 (Int.lor (n : ℤ) (A000038 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235143.P10118608439011548458

namespace A235143

/-- `eq[2, -A235141(or(n, A000038(n)))]` -/
def P10118608439011548458.Spec : Prop :=
  ∀ n, (P10118608439011548458.a n : ℤ) = A235143 (n + 1)

end A235143

/-! ## A235143.P16098229146506641936

`2*eq[2, A063725(A001481(n+1))]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A235143

/-- `2*eq[2, A063725(A001481(n+1))]` -/
def P16098229146506641936.Spec : Prop :=
  ∀ n, (P16098229146506641936.a n : ℤ) = A235143 (n + 1)

theorem P16098229146506641936.correct : P16098229146506641936.Spec := by
  intro n
  simp only [A235143, Nat.add_sub_cancel]

end A235143

/-!
# A235144: Primes whose base-10 representation also represents a prime in base 19.

The programs for A235144, there is no canonical definition to state claims against.
-/

/-! ## A235144.P3388631983933098606

`A156756(lt[A038022(n), n²])`
-/

namespace A235144.P3388631983933098606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038022 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156756 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A235144.P3388631983933098606

/-! ## A235144.P6960478781758123427

`p?[∑[A177040(A026148(n+1))]]`
-/

namespace A235144.P6960478781758123427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177040 (A026148 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235144.P6960478781758123427

/-!
# A235145: a(n) = Number of steps to reach a fixed point or 2-cycle, when iterating A235027 starting from value n.

The programs for A235145, there is no canonical definition to state claims against.
-/

/-! ## A235145.P11176189913548903005

`val(A132289(n), 8)`
-/

namespace A235145.P11176189913548903005
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A132289 n).toNat 8

end

end A235145.P11176189913548903005

/-! ## A235145.P17483541331673834263

`A025468(A084465(n))`
-/

namespace A235145.P17483541331673834263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025468 (A084465 n).toNat

end

end A235145.P17483541331673834263

/-! ## A235145.P4216301963681787124

`A318880(A219601(n))`
-/

namespace A235145.P4216301963681787124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318880 (A219601 n).toNat

end

end A235145.P4216301963681787124

/-! ## A235145.P5599170122302252214

`A010052(n*A000040(n+1)+(n+1)*A000040(n+2))`
-/

namespace A235145.P5599170122302252214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 ((n : ℤ) * A000040 (n + 1) + (n + 1 : ℤ) * A000040 (n + 2)).toNat

end

end A235145.P5599170122302252214

/-!
# A235147: Primes p such that (p reversed)+3 is also a prime.

The programs for A235147, there is no canonical definition to state claims against.
-/

/-! ## A235147.P9027993210611061860

`A004086(p?[A004087(n+1)+3]-3)`
-/

namespace A235147.P9027993210611061860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004087 (n + 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 3).toNat

end

end A235147.P9027993210611061860

/-! ## A235147.P13599323514393593189

`p?[A000040(n+1)*A002033(A004087(n+1)+2)]`
-/

namespace A235147.P13599323514393593189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A002033 (A004087 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235147.P13599323514393593189

/-!
# A235148: Primes p such that (p reversed) + 5 is also a prime.

The programs for A235148, there is no canonical definition to state claims against.
-/

/-! ## A235148.P16445337107289199181

`p?[eq[1, A001222(A004086(n)+5)]]`
-/

namespace A235148.P16445337107289199181
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A004086 n + 5).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A235148.P16445337107289199181

/-! ## A235148.P10372571024031760038

`p?[eq[2, A062830(A004086(n)+5)]]`
-/

namespace A235148.P10372571024031760038
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 (A004086 n + 5).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A235148.P10372571024031760038

/-! ## A235148.P558894796829588654

`p?[A000040(n+1)*A002033(A004087(n+1)+4)]`
-/

namespace A235148.P558894796829588654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A002033 (A004087 (n + 1) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235148.P558894796829588654

/-! ## A235148.P7414367912695532618

`p?[n*A243473(A004086(n)+5)]`
-/

namespace A235148.P7414367912695532618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A243473 (A004086 n + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235148.P7414367912695532618

/-! ## A235148.P13685012058828406124

`p?[n*A318507(A004086(n)+5)]`
-/

namespace A235148.P13685012058828406124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A318507 (A004086 n + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235148.P13685012058828406124

/-!
# A235149: Primes p such that (p reversed) + 7 is also a prime.

The programs for A235149, there is no canonical definition to state claims against.
-/

/-! ## A235149.P16920778802673106166

`A004086(p?[A004087(n+1)+7]-7)`
-/

namespace A235149.P16920778802673106166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004087 (n + 1) + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 7).toNat

end

end A235149.P16920778802673106166

/-!
# A235150: Primes p such that (p reversed) + 9 is also a prime.

The programs for A235150, there is no canonical definition to state claims against.
-/

/-! ## A235150.P3852914283672506195

`A355430(lt[A034386(n), A292384(n+1)])`
-/

namespace A235150.P3852914283672506195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292384 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355430 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A235150.P3852914283672506195

/-!
# A235151: Numbers whose sum of digits is 12.

The programs for A235151, the canonical program `A235151.P14554492218157200321` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235151 has offset 1).

The definition of A235151 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1265 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235151.P18382289527769915165

`∩[A356061(n+1), A017197(n)]`
-/

namespace A235151.P18382289527769915165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017197 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235151.P18382289527769915165

namespace A235151

/-- `∩[A356061(n+1), A017197(n)]` -/
def P18382289527769915165.Spec : Prop :=
  ∀ n, (P18382289527769915165.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P14554492218157200321

`∩[A268620(n+1), A017197(n)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A235151

/-- `∩[A268620(n+1), A017197(n)]` -/
def P14554492218157200321.Spec : Prop :=
  ∀ n, (P14554492218157200321.a n : ℤ) = A235151 (n + 1)

theorem P14554492218157200321.correct : P14554492218157200321.Spec := by
  intro n
  simp only [A235151, Nat.add_sub_cancel]

end A235151

/-! ## A235151.P5744445964192799439

`∩[A268620(n+1), A017185(n)+1]`
-/

namespace A235151.P5744445964192799439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017185 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235151.P5744445964192799439

namespace A235151

/-- `∩[A268620(n+1), A017185(n)+1]` -/
def P5744445964192799439.Spec : Prop :=
  ∀ n, (P5744445964192799439.a n : ℤ) = A235151 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5744445964192799439.correct : P5744445964192799439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A235151] [A235151.P5744445964192799439.f1, A235151.P5744445964192799439.f2, A235151.P5744445964192799439.a, A235151.P14554492218157200321.f1, A235151.P14554492218157200321.f2, A235151.P14554492218157200321.a] [A017185, A017185.P12174419037402659888.a, A017197, A017197.P8201470797211874866.a, A268620, A268620.P7863683315715092206.f1, A268620.P7863683315715092206.f2, A268620.P7863683315715092206.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a]

end A235151

/-! ## A235151.P7816893862654080412

`∩[A268620(n+1), A017209(n)-1]`
-/

namespace A235151.P7816893862654080412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017209 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235151.P7816893862654080412

namespace A235151

/-- `∩[A268620(n+1), A017209(n)-1]` -/
def P7816893862654080412.Spec : Prop :=
  ∀ n, (P7816893862654080412.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P6073735416373803449

`∩[A156638(2*n+1)-1, A268620(n+2)]`
-/

namespace A235151.P6073735416373803449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156638 (2 * n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268620 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235151.P6073735416373803449

namespace A235151

/-- `∩[A156638(2*n+1)-1, A268620(n+2)]` -/
def P6073735416373803449.Spec : Prop :=
  ∀ n, (P6073735416373803449.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P5620985586941998612

`∩[A268620(n+1), A344208(n+1)]`
-/

namespace A235151.P5620985586941998612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235151.P5620985586941998612

namespace A235151

/-- `∩[A268620(n+1), A344208(n+1)]` -/
def P5620985586941998612.Spec : Prop :=
  ∀ n, (P5620985586941998612.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P13337228925568824220

`A270264(A320704(n+1)+1)`
-/

namespace A235151.P13337228925568824220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270264 (A320704 (n + 1) + 1).toNat

end

end A235151.P13337228925568824220

namespace A235151

/-- `A270264(A320704(n+1)+1)` -/
def P13337228925568824220.Spec : Prop :=
  ∀ n, P13337228925568824220.a n = A235151 (n + 1)

end A235151

/-! ## A235151.P10901091431407957006

`A228915(a(n-1))` with `a(0)=39`
-/

namespace A235151.P10901091431407957006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [39] fun n a =>
  A228915 (a (n - 1)).toNat

end

end A235151.P10901091431407957006

namespace A235151

/-- `A228915(a(n-1))` -/
def P10901091431407957006.Spec : Prop :=
  ∀ n, P10901091431407957006.a n = A235151 (n + 1)

end A235151

/-! ## A235151.P17820859891191003149

`eq[12, A007953(n)]`
-/

namespace A235151.P17820859891191003149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235151.P17820859891191003149

namespace A235151

/-- `eq[12, A007953(n)]` -/
def P17820859891191003149.Spec : Prop :=
  ∀ n, (P17820859891191003149.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P17600357580321649834

`eq[n+12, A062028(n)]`
-/

namespace A235151.P17600357580321649834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235151.P17600357580321649834

namespace A235151

/-- `eq[n+12, A062028(n)]` -/
def P17600357580321649834.Spec : Prop :=
  ∀ n, (P17600357580321649834.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P2373363133006304495

`eq[4, A169803(A169805(n))]`
-/

namespace A235151.P2373363133006304495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169803 (A169805 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235151.P2373363133006304495

namespace A235151

/-- `eq[4, A169803(A169805(n))]` -/
def P2373363133006304495.Spec : Prop :=
  ∀ n, (P2373363133006304495.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P17006980966462139548

`eq[A053837(n), A099837(n)]`
-/

namespace A235151.P17006980966462139548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053837 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099837 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235151.P17006980966462139548

namespace A235151

/-- `eq[A053837(n), A099837(n)]` -/
def P17006980966462139548.Spec : Prop :=
  ∀ n, (P17006980966462139548.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P7953470714429271343

`eq[A040132(n), A169805(n)]`
-/

namespace A235151.P7953470714429271343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040132 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235151.P7953470714429271343

namespace A235151

/-- `eq[A040132(n), A169805(n)]` -/
def P7953470714429271343.Spec : Prop :=
  ∀ n, (P7953470714429271343.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P4100715451113035948

`eq[A053837(n)², A175833(n)]`
-/

namespace A235151.P4100715451113035948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053837 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175833 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235151.P4100715451113035948

namespace A235151

/-- `eq[A053837(n)², A175833(n)]` -/
def P4100715451113035948.Spec : Prop :=
  ∀ n, (P4100715451113035948.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P9080680969995904696

`eq[2, A017900(A169805(n)/2)]`
-/

namespace A235151.P9080680969995904696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017900 (SequenceMachineLib.roundAway ((A169805 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235151.P9080680969995904696

namespace A235151

/-- `eq[2, A017900(A169805(n)/2)]` -/
def P9080680969995904696.Spec : Prop :=
  ∀ n, (P9080680969995904696.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P13407738934699843543

`eq[7, A249121(A169805(n)/2)]`
-/

namespace A235151.P13407738934699843543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249121 (SequenceMachineLib.roundAway ((A169805 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235151.P13407738934699843543

namespace A235151

/-- `eq[7, A249121(A169805(n)/2)]` -/
def P13407738934699843543.Spec : Prop :=
  ∀ n, (P13407738934699843543.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P13704163617145924875

`eq[10, A064524(A169805(n)/2)]`
-/

namespace A235151.P13704163617145924875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064524 (SequenceMachineLib.roundAway ((A169805 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235151.P13704163617145924875

namespace A235151

/-- `eq[10, A064524(A169805(n)/2)]` -/
def P13704163617145924875.Spec : Prop :=
  ∀ n, (P13704163617145924875.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P5511972320246484265

`eq[10, A265359(A169805(n)/2)]`
-/

namespace A235151.P5511972320246484265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265359 (SequenceMachineLib.roundAway ((A169805 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A235151.P5511972320246484265

namespace A235151

/-- `eq[10, A265359(A169805(n)/2)]` -/
def P5511972320246484265.Spec : Prop :=
  ∀ n, (P5511972320246484265.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P9720421921034649180

`eq[A062330(n+1), A118881(n)]`
-/

namespace A235151.P9720421921034649180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235151.P9720421921034649180

namespace A235151

/-- `eq[A062330(n+1), A118881(n)]` -/
def P9720421921034649180.Spec : Prop :=
  ∀ n, (P9720421921034649180.a n : ℤ) = A235151 (n + 1)

end A235151

/-! ## A235151.P6459850094116759878

`eq[A101104(n+1), A169805(n)]`
-/

namespace A235151.P6459850094116759878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101104 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A235151.P6459850094116759878

namespace A235151

/-- `eq[A101104(n+1), A169805(n)]` -/
def P6459850094116759878.Spec : Prop :=
  ∀ n, (P6459850094116759878.a n : ℤ) = A235151 (n + 1)

end A235151

/-!
# A235152: Let x(1)x(2)...x(q) the decimal expansion of the numbers k having exactly q distinct prime divisors p(1) < p(2) < ... < p(q). Sequence lists the numbers k such that p(1)/x(1) + p(2)/x(2) + ... + p(q)/x(q) is an integer.

The programs for A235152, there is no canonical definition to state claims against.
-/

/-! ## A235152.P3749602137521709176

`or(floor((n/2)²), A075800(A069469(n+1)))`
-/

namespace A235152.P3749602137521709176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊((n : ℚ) / 2) ^ 2⌋ (A075800 (A069469 (n + 1)).toNat)

end

end A235152.P3749602137521709176

/-! ## A235152.P900077349158704796

`or(A075800(A069469(n+1)), A102363(n+1))`
-/

namespace A235152.P900077349158704796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A075800 (A069469 (n + 1)).toNat) (A102363 (n + 1))

end

end A235152.P900077349158704796

/-! ## A235152.P1770353741066912469

`or(A075800(A069469(n+1)), A127161(n+1))`
-/

namespace A235152.P1770353741066912469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A075800 (A069469 (n + 1)).toNat) (A127161 (n + 1))

end

end A235152.P1770353741066912469

/-!
# A235153: Let x(1)x(2)...x(q) the decimal expansion of the numbers k having exactly q distinct prime divisors p(1) < p(2) < ... < p(q). Sequence lists the numbers k such that p(1)/x(q) + p(2)/x(q-1)+ ... + p(q)/x(1) is an integer.

The programs for A235153, there is no canonical definition to state claims against.
-/

/-! ## A235153.P12754861514345023780

`A002877(n+1)+A002858(A102363(n))`
-/

namespace A235153.P12754861514345023780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002877 (n + 1) + A002858 (A102363 n).toNat

end

end A235153.P12754861514345023780

/-! ## A235153.P860943799510174208

`A002864(A171644(n)+3)+∑[A072405(n)]`
-/

namespace A235153.P860943799510174208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002864 (A171644 n + 3).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A235153.P860943799510174208

/-!
# A235154: Primes which have one or more occurrences of exactly two different digits.

The programs for A235154, there is no canonical definition to state claims against.
-/

/-! ## A235154.P13998532982881822811

`A030291(6+n)`
-/

namespace A235154.P13998532982881822811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030291 (6 + n)

end

end A235154.P13998532982881822811

/-! ## A235154.P12679075765027346799

`p?[A031955(n+1)]`
-/

namespace A235154.P12679075765027346799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235154.P12679075765027346799

/-! ## A235154.P16739484009426964320

`∩[A000040(n+1), A031955(n+1)]`
-/

namespace A235154.P16739484009426964320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P16739484009426964320

/-! ## A235154.P13705503137947556544

`∩[A004139(n+1), A031955(n+1)]`
-/

namespace A235154.P13705503137947556544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P13705503137947556544

/-! ## A235154.P9132564075384876906

`∩[A006005(n+1), A031955(n+1)]`
-/

namespace A235154.P9132564075384876906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P9132564075384876906

/-! ## A235154.P10529767483167611393

`∩[A008578(n+1), A031955(n+1)]`
-/

namespace A235154.P10529767483167611393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P10529767483167611393

/-! ## A235154.P7491012754194765639

`∩[A031955(n+1), A045319(n+1)]`
-/

namespace A235154.P7491012754194765639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P7491012754194765639

/-! ## A235154.P1607552706923524167

`∩[A031955(n+1), A045344(n+1)]`
-/

namespace A235154.P1607552706923524167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P1607552706923524167

/-! ## A235154.P1920791406401302404

`∩[A031955(n+1), A046022(n+1)]`
-/

namespace A235154.P1920791406401302404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P1920791406401302404

/-! ## A235154.P6349119777875499912

`∩[A031955(n+1), A051948(n+1)]`
-/

namespace A235154.P6349119777875499912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P6349119777875499912

/-! ## A235154.P3033728419671208980

`∩[A031955(n+1), A065091(n+1)]`
-/

namespace A235154.P3033728419671208980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P3033728419671208980

/-! ## A235154.P12584602121972757387

`∩[A031955(n+1), A067126(n+1)]`
-/

namespace A235154.P12584602121972757387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P12584602121972757387

/-! ## A235154.P16210128181636426592

`∩[A031955(n+1), A116974(n+1)]`
-/

namespace A235154.P16210128181636426592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P16210128181636426592

/-! ## A235154.P16567363443910380500

`∩[A031955(n+1), A140475(n+1)]`
-/

namespace A235154.P16567363443910380500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P16567363443910380500

/-! ## A235154.P15664167043775312802

`∩[A031955(n+1), A161346(n+1)]`
-/

namespace A235154.P15664167043775312802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P15664167043775312802

/-! ## A235154.P7975950323050357342

`∩[A031955(n+1), A193339(n+1)]`
-/

namespace A235154.P7975950323050357342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P7975950323050357342

/-! ## A235154.P6409963830508085349

`filter[A031955(n+1), A010051(#)]`
-/

namespace A235154.P6409963830508085349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031955 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A235154.P6409963830508085349

/-! ## A235154.P11611371551594104973

`p?[A132077(n+1)]`
-/

namespace A235154.P11611371551594104973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132077 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A235154.P11611371551594104973

/-! ## A235154.P15442293797197769431

`filter[A132077(n+1), A010051(#)]`
-/

namespace A235154.P15442293797197769431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132077 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A235154.P15442293797197769431

/-! ## A235154.P3665381746392783088

`∩[A000040(n+1), A132077(n+1)]`
-/

namespace A235154.P3665381746392783088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235154.P3665381746392783088

/-!
# A235155: Primes which have one or more occurrences of exactly three different digits.

The programs for A235155, the canonical program `A235155.P6452780995676242645` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235155 has offset 1).

The definition of A235155 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1197 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235155.P6452780995676242645

`p?[A031962(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A235155

/-- `p?[A031962(n+1)]` -/
def P6452780995676242645.Spec : Prop :=
  ∀ n, P6452780995676242645.a n = A235155 (n + 1)

theorem P6452780995676242645.correct : P6452780995676242645.Spec := by
  intro n
  simp only [A235155, Nat.add_sub_cancel]

end A235155

/-! ## A235155.P11329423662101566235

`record[A006530(A031962(2+n))]`
-/

namespace A235155.P11329423662101566235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A031962 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235155.P11329423662101566235

namespace A235155

/-- `record[A006530(A031962(2+n))]` -/
def P11329423662101566235.Spec : Prop :=
  ∀ n, P11329423662101566235.a n = A235155 (n + 1)

end A235155

/-! ## A235155.P3218065739701155158

`filter[A031962(n+1), A010051(#)]`
-/

namespace A235155.P3218065739701155158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A235155.P3218065739701155158

namespace A235155

/-- `filter[A031962(n+1), A010051(#)]` -/
def P3218065739701155158.Spec : Prop :=
  ∀ n, P3218065739701155158.a n = A235155 (n + 1)

end A235155

/-! ## A235155.P1723343404618263018

`∩[A000040(n+1), A031962(n+1)]`
-/

namespace A235155.P1723343404618263018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P1723343404618263018

namespace A235155

/-- `∩[A000040(n+1), A031962(n+1)]` -/
def P1723343404618263018.Spec : Prop :=
  ∀ n, (P1723343404618263018.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P5377592862210615005

`∩[A004139(n+1), A031962(n+1)]`
-/

namespace A235155.P5377592862210615005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P5377592862210615005

namespace A235155

/-- `∩[A004139(n+1), A031962(n+1)]` -/
def P5377592862210615005.Spec : Prop :=
  ∀ n, (P5377592862210615005.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P9581630593767613072

`∩[A006005(n+1), A031962(n+1)]`
-/

namespace A235155.P9581630593767613072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P9581630593767613072

namespace A235155

/-- `∩[A006005(n+1), A031962(n+1)]` -/
def P9581630593767613072.Spec : Prop :=
  ∀ n, (P9581630593767613072.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P11170575993367876363

`∩[A008578(n+1), A031962(n+1)]`
-/

namespace A235155.P11170575993367876363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P11170575993367876363

namespace A235155

/-- `∩[A008578(n+1), A031962(n+1)]` -/
def P11170575993367876363.Spec : Prop :=
  ∀ n, (P11170575993367876363.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P3339755238463177655

`∩[A031962(n+1), A033946(n+1)]`
-/

namespace A235155.P3339755238463177655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P3339755238463177655

namespace A235155

/-- `∩[A031962(n+1), A033946(n+1)]` -/
def P3339755238463177655.Spec : Prop :=
  ∀ n, (P3339755238463177655.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P3999576859443450800

`∩[A031962(n+1), A045319(n+1)]`
-/

namespace A235155.P3999576859443450800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P3999576859443450800

namespace A235155

/-- `∩[A031962(n+1), A045319(n+1)]` -/
def P3999576859443450800.Spec : Prop :=
  ∀ n, (P3999576859443450800.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P16200057835942490006

`∩[A031962(n+1), A045344(n+1)]`
-/

namespace A235155.P16200057835942490006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P16200057835942490006

namespace A235155

/-- `∩[A031962(n+1), A045344(n+1)]` -/
def P16200057835942490006.Spec : Prop :=
  ∀ n, (P16200057835942490006.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P18099040677355373281

`∩[A031962(n+1), A046022(n+1)]`
-/

namespace A235155.P18099040677355373281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P18099040677355373281

namespace A235155

/-- `∩[A031962(n+1), A046022(n+1)]` -/
def P18099040677355373281.Spec : Prop :=
  ∀ n, (P18099040677355373281.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P4237031336715184838

`∩[A031962(n+1), A051948(n+1)]`
-/

namespace A235155.P4237031336715184838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P4237031336715184838

namespace A235155

/-- `∩[A031962(n+1), A051948(n+1)]` -/
def P4237031336715184838.Spec : Prop :=
  ∀ n, (P4237031336715184838.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P3759940541702782544

`∩[A031962(n+1), A065091(n+1)]`
-/

namespace A235155.P3759940541702782544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P3759940541702782544

namespace A235155

/-- `∩[A031962(n+1), A065091(n+1)]` -/
def P3759940541702782544.Spec : Prop :=
  ∀ n, (P3759940541702782544.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P281336450073611748

`∩[A031962(n+1), A065396(n+1)]`
-/

namespace A235155.P281336450073611748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P281336450073611748

namespace A235155

/-- `∩[A031962(n+1), A065396(n+1)]` -/
def P281336450073611748.Spec : Prop :=
  ∀ n, (P281336450073611748.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P10226129394475964159

`∩[A031962(n+1), A066050(n+1)]`
-/

namespace A235155.P10226129394475964159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P10226129394475964159

namespace A235155

/-- `∩[A031962(n+1), A066050(n+1)]` -/
def P10226129394475964159.Spec : Prop :=
  ∀ n, (P10226129394475964159.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P15785852094508164790

`∩[A031962(n+1), A067126(n+1)]`
-/

namespace A235155.P15785852094508164790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P15785852094508164790

namespace A235155

/-- `∩[A031962(n+1), A067126(n+1)]` -/
def P15785852094508164790.Spec : Prop :=
  ∀ n, (P15785852094508164790.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P975374257282145242

`∩[A031962(n+1), A083249(n+1)]`
-/

namespace A235155.P975374257282145242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P975374257282145242

namespace A235155

/-- `∩[A031962(n+1), A083249(n+1)]` -/
def P975374257282145242.Spec : Prop :=
  ∀ n, (P975374257282145242.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P15472640679771324771

`∩[A031962(n+1), A161346(n+1)]`
-/

namespace A235155.P15472640679771324771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P15472640679771324771

namespace A235155

/-- `∩[A031962(n+1), A161346(n+1)]` -/
def P15472640679771324771.Spec : Prop :=
  ∀ n, (P15472640679771324771.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P2927943595556006108

`∩[A161428(n+1), A031962(n+1)]`
-/

namespace A235155.P2927943595556006108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235155.P2927943595556006108

namespace A235155

/-- `∩[A161428(n+1), A031962(n+1)]` -/
def P2927943595556006108.Spec : Prop :=
  ∀ n, (P2927943595556006108.a n : ℤ) = A235155 (n + 1)

end A235155

/-! ## A235155.P10562308997636341000

`filter[A031962(n+1), A080339(#)]`
-/

namespace A235155.P10562308997636341000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031962 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A235155.P10562308997636341000

namespace A235155

/-- `filter[A031962(n+1), A080339(#)]` -/
def P10562308997636341000.Spec : Prop :=
  ∀ n, P10562308997636341000.a n = A235155 (n + 1)

end A235155

/-!
# A235156: Primes which have one or more occurrences of exactly four different digits.

The programs for A235156, the canonical program `A235156.P8724139521173649226` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235156 has offset 1).

The definition of A235156 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1071 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A235156.P8724139521173649226

`p?[A031969(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A235156

/-- `p?[A031969(n+1)]` -/
def P8724139521173649226.Spec : Prop :=
  ∀ n, P8724139521173649226.a n = A235156 (n + 1)

theorem P8724139521173649226.correct : P8724139521173649226.Spec := by
  intro n
  simp only [A235156, Nat.add_sub_cancel]

end A235156

/-! ## A235156.P11702351309328262264

`filter[A031969(1+n), A010051(#)]`
-/

namespace A235156.P11702351309328262264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A235156.P11702351309328262264

namespace A235156

/-- `filter[A031969(1+n), A010051(#)]` -/
def P11702351309328262264.Spec : Prop :=
  ∀ n, P11702351309328262264.a n = A235156 (n + 1)

end A235156

/-! ## A235156.P4546119408539323354

`filter[A031969(n+1), A323152(#)]`
-/

namespace A235156.P4546119408539323354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A235156.P4546119408539323354

namespace A235156

/-- `filter[A031969(n+1), A323152(#)]` -/
def P4546119408539323354.Spec : Prop :=
  ∀ n, P4546119408539323354.a n = A235156 (n + 1)

end A235156

/-! ## A235156.P8573786822894615307

`filter[A031969(n+1), A323153(#)]`
-/

namespace A235156.P8573786822894615307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A235156.P8573786822894615307

namespace A235156

/-- `filter[A031969(n+1), A323153(#)]` -/
def P8573786822894615307.Spec : Prop :=
  ∀ n, P8573786822894615307.a n = A235156 (n + 1)

end A235156

/-! ## A235156.P11627855335914605810

`∩[A000040(n+1), A031969(n+1)]`
-/

namespace A235156.P11627855335914605810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P11627855335914605810

namespace A235156

/-- `∩[A000040(n+1), A031969(n+1)]` -/
def P11627855335914605810.Spec : Prop :=
  ∀ n, (P11627855335914605810.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P16270198809310332492

`∩[A004139(n+1), A031969(n+1)]`
-/

namespace A235156.P16270198809310332492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P16270198809310332492

namespace A235156

/-- `∩[A004139(n+1), A031969(n+1)]` -/
def P16270198809310332492.Spec : Prop :=
  ∀ n, (P16270198809310332492.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P13514109492119485774

`∩[A006005(n+1), A031969(n+1)]`
-/

namespace A235156.P13514109492119485774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P13514109492119485774

namespace A235156

/-- `∩[A006005(n+1), A031969(n+1)]` -/
def P13514109492119485774.Spec : Prop :=
  ∀ n, (P13514109492119485774.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P1502926028078396689

`∩[A008578(n+1), A031969(n+1)]`
-/

namespace A235156.P1502926028078396689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P1502926028078396689

namespace A235156

/-- `∩[A008578(n+1), A031969(n+1)]` -/
def P1502926028078396689.Spec : Prop :=
  ∀ n, (P1502926028078396689.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P13635915010905666229

`∩[A031969(n+1), A033946(n+1)]`
-/

namespace A235156.P13635915010905666229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P13635915010905666229

namespace A235156

/-- `∩[A031969(n+1), A033946(n+1)]` -/
def P13635915010905666229.Spec : Prop :=
  ∀ n, (P13635915010905666229.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P5271759380521284580

`∩[A045319(n+1), A031969(n+1)]`
-/

namespace A235156.P5271759380521284580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P5271759380521284580

namespace A235156

/-- `∩[A045319(n+1), A031969(n+1)]` -/
def P5271759380521284580.Spec : Prop :=
  ∀ n, (P5271759380521284580.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P11565386852934775922

`∩[A031969(n+1), A046022(n+1)]`
-/

namespace A235156.P11565386852934775922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P11565386852934775922

namespace A235156

/-- `∩[A031969(n+1), A046022(n+1)]` -/
def P11565386852934775922.Spec : Prop :=
  ∀ n, (P11565386852934775922.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P6687770715274889907

`∩[A031969(n+1), A053140(n+1)]`
-/

namespace A235156.P6687770715274889907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P6687770715274889907

namespace A235156

/-- `∩[A031969(n+1), A053140(n+1)]` -/
def P6687770715274889907.Spec : Prop :=
  ∀ n, (P6687770715274889907.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P4806245927152066271

`∩[A031969(n+1), A053813(n+1)]`
-/

namespace A235156.P4806245927152066271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P4806245927152066271

namespace A235156

/-- `∩[A031969(n+1), A053813(n+1)]` -/
def P4806245927152066271.Spec : Prop :=
  ∀ n, (P4806245927152066271.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P13885029376721697047

`∩[A031969(n+1), A065091(n+1)]`
-/

namespace A235156.P13885029376721697047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P13885029376721697047

namespace A235156

/-- `∩[A031969(n+1), A065091(n+1)]` -/
def P13885029376721697047.Spec : Prop :=
  ∀ n, (P13885029376721697047.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P3914166216425296900

`∩[A031969(n+1), A067126(n+1)]`
-/

namespace A235156.P3914166216425296900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P3914166216425296900

namespace A235156

/-- `∩[A031969(n+1), A067126(n+1)]` -/
def P3914166216425296900.Spec : Prop :=
  ∀ n, (P3914166216425296900.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P6993249369733589019

`∩[A031969(n+1), A162903(n+1)]`
-/

namespace A235156.P6993249369733589019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P6993249369733589019

namespace A235156

/-- `∩[A031969(n+1), A162903(n+1)]` -/
def P6993249369733589019.Spec : Prop :=
  ∀ n, (P6993249369733589019.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P5762898772993311468

`∩[A031969(n+1), A307750(n+1)]`
-/

namespace A235156.P5762898772993311468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P5762898772993311468

namespace A235156

/-- `∩[A031969(n+1), A307750(n+1)]` -/
def P5762898772993311468.Spec : Prop :=
  ∀ n, (P5762898772993311468.a n : ℤ) = A235156 (n + 1)

end A235156

/-! ## A235156.P15497388622190830656

`∩[A031969(n+1), A387426(n+1)]`
-/

namespace A235156.P15497388622190830656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A235156.P15497388622190830656

namespace A235156

/-- `∩[A031969(n+1), A387426(n+1)]` -/
def P15497388622190830656.Spec : Prop :=
  ∀ n, (P15497388622190830656.a n : ℤ) = A235156 (n + 1)

end A235156

/-!
# A235160: Primes which have one or more occurrences of exactly eight different digits.

The programs for A235160, there is no canonical definition to state claims against.
-/

/-! ## A235160.P1449605365994084407

`A074665(n+1)+char[A222154(n+1)]`
-/

namespace A235160.P1449605365994084407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222154 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074665 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235160.P1449605365994084407

/-! ## A235160.P14232670880114940824

`A074665(n+1)+char[A345771(n+1)]`
-/

namespace A235160.P14232670880114940824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345771 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074665 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235160.P14232670880114940824

/-! ## A235160.P14538151512935215580

`A074665(n+1)+char[A089981(n+2)]`
-/

namespace A235160.P14538151512935215580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089981 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074665 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235160.P14538151512935215580

/-! ## A235160.P6454606934743923204

`A074665(n+1)+char[A078849(3*(n+1))]`
-/

namespace A235160.P6454606934743923204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078849 (3 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074665 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235160.P6454606934743923204

/-! ## A235160.P5175330005503988299

`or(A074665(n+1), A132393(A279329(n)))`
-/

namespace A235160.P5175330005503988299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A074665 (n + 1)) (A132393 (A279329 n).toNat)

end

end A235160.P5175330005503988299

/-! ## A235160.P16918449032122224793

`A074665(n+1)+A045701(A050361(n+1))`
-/

namespace A235160.P16918449032122224793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074665 (n + 1) + A045701 (A050361 (n + 1)).toNat

end

end A235160.P16918449032122224793

/-! ## A235160.P2801511643840043476

`A074665(n+1)+A048142(A050361(2*(n+1)))`
-/

namespace A235160.P2801511643840043476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074665 (n + 1) + A048142 (A050361 (2 * (n + 1))).toNat

end

end A235160.P2801511643840043476

/-!
# A235161: Primes which have one or more occurrences of exactly nine different digits.

The programs for A235161, there is no canonical definition to state claims against.
-/

/-! ## A235161.P15835131499219913614

`A073643(n+1)+char[A061335(n+1)]`
-/

namespace A235161.P15835131499219913614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061335 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073643 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235161.P15835131499219913614

/-! ## A235161.P17956333606153322925

`A073643(n+1)+char[A022521(n+4)]`
-/

namespace A235161.P17956333606153322925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022521 (n + 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073643 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235161.P17956333606153322925

/-! ## A235161.P5563328629166083851

`A073643(n+1)+char[A107891(n+4)]`
-/

namespace A235161.P5563328629166083851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107891 (n + 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073643 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235161.P5563328629166083851

/-! ## A235161.P9591546702563969568

`A073643(n+1)+char[A319598(n+5)]`
-/

namespace A235161.P9591546702563969568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319598 (n + 5)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073643 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235161.P9591546702563969568

/-! ## A235161.P3999433309204624626

`A073643(n+1)+char[A258807(2*n+5)]`
-/

namespace A235161.P3999433309204624626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258807 (2 * n + 5)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073643 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A235161.P3999433309204624626

/-! ## A235161.P16826715506499186550

`A073643(n+1)%A003824(n+1)`
-/

namespace A235161.P16826715506499186550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073643 (n + 1)) (A003824 (n + 1))

end

end A235161.P16826715506499186550

/-! ## A235161.P14974377571004172792

`A073643(n+1)%A258364(n)`
-/

namespace A235161.P14974377571004172792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073643 (n + 1)) (A258364 (n + 45))

end

end A235161.P14974377571004172792

/-! ## A235161.P12250524322334076994

`A073643(n+1)%A221286(n)`
-/

namespace A235161.P12250524322334076994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073643 (n + 1)) (A221286 n)

end

end A235161.P12250524322334076994

/-!
# A235162: Decimal expansion of (sqrt(33) + 1) / 2.

The programs for A235162, there is no canonical definition to state claims against.
-/

/-! ## A235162.P512844368126590928

`A236290(or(n, char[A097479(n)]))`
-/

namespace A235162.P512844368126590928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097479 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236290 (Nat.lor n (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1)

end

end A235162.P512844368126590928

/-!
# A235163: Number of positive integers with n digits in which adjacent digits differ by at most 1.

The programs for A235163, the canonical program `A235163.P16443142547567051739` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A235163 has offset 1).

The definition of A235163 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A235163.P16443142547567051739

`ogf((9-28x+9x^2+18x^3-3x^4)/(1-6x+10x^2-x^3-6x^4+x^5))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A235163

/-- `ogf((9-28x+9x^2+18x^3-3x^4)/(1-6x+10x^2-x^3-6x^4+x^5))` -/
def P16443142547567051739.Spec : Prop :=
  ∀ n, P16443142547567051739.a n = A235163 (n + 1)

theorem P16443142547567051739.correct : P16443142547567051739.Spec := by
  intro n
  simp only [A235163, Nat.add_sub_cancel]

end A235163

/-! ## A235163.P10200882071295622173

`∑{#}[n, C(n, #)*A090994(#+1)]`
-/

namespace A235163.P10200882071295622173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A090994 (k + 1)

end

end A235163.P10200882071295622173

namespace A235163

/-- `∑{#}[n, C(n, #)*A090994(#+1)]` -/
def P10200882071295622173.Spec : Prop :=
  ∀ n, P10200882071295622173.a n = A235163 (n + 1)

end A235163

/-! ## A235163.P640120070691960392

`Δ[A126364(n+1)/2]`
-/

namespace A235163.P640120070691960392
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126364 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235163.P640120070691960392

namespace A235163

/-- `Δ[A126364(n+1)/2]` -/
def P640120070691960392.Spec : Prop :=
  ∀ n, P640120070691960392.a n = (A235163 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P640120070691960392.correct : P640120070691960392.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235163, Nat.add_sub_cancel, A235163.P640120070691960392.f1, A235163.P640120070691960392.a, A235163.P16443142547567051739.a, A126364, A126364.P18009390980985765315.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, -28, 9, 18, -3] [1, -6, 10, -1, -6, 1] [1] [1, -6, 10, -1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [10, -32, 12, 20, -4] [1, -6, 10, -1, -6, 1] [1] [1, -6, 10, -1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [10, -32, 12, 20, -4] [1, -6, 10, -1, -6, 1] [1] [1, -6, 10, -1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A235163

/-! ## A235163.P16411715479978627576

`(A126364(n+2)-A126364(n+1))/2`
-/

namespace A235163.P16411715479978627576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126364 (n + 2) - A126364 (n + 1) : ℚ) / 2

end

end A235163.P16411715479978627576

namespace A235163

/-- `(A126364(n+2)-A126364(n+1))/2` -/
def P16411715479978627576.Spec : Prop :=
  ∀ n, P16411715479978627576.a n = (A235163 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16411715479978627576.correct : P16411715479978627576.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A235163, Nat.add_sub_cancel, A235163.P16411715479978627576.a, A235163.P16443142547567051739.a, A126364, A126364.P18009390980985765315.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, -28, 9, 18, -3] [1, -6, 10, -1, -6, 1] [1] [1, -6, 10, -1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [10, -32, 12, 20, -4] [1, -6, 10, -1, -6, 1] [1] [1, -6, 10, -1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [10, -32, 12, 20, -4] [1, -6, 10, -1, -6, 1] [1] [1, -6, 10, -1, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A235163

/-! ## A235163.P13494056215847522788

`Δ[A188866(C(n+9, 2)+9)/2]`
-/

namespace A235163.P13494056215847522788
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188866 (Nat.choose (n + 9) 2 + 9) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235163.P13494056215847522788

namespace A235163

/-- `Δ[A188866(C(n+9, 2)+9)/2]` -/
def P13494056215847522788.Spec : Prop :=
  ∀ n, P13494056215847522788.a n = (A235163 (n + 1) : ℚ)

end A235163

/-! ## A235163.P8281736506017762306

`Δ[A188866(A000217(n+8)+9)/2]`
-/

namespace A235163.P8281736506017762306
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188866 (A000217 (n + 8) + 9).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235163.P8281736506017762306

namespace A235163

/-- `Δ[A188866(A000217(n+8)+9)/2]` -/
def P8281736506017762306.Spec : Prop :=
  ∀ n, P8281736506017762306.a n = (A235163 (n + 1) : ℚ)

end A235163

/-! ## A235163.P17245106606306563787

`Δ[A188866(eq[10, A131818(n+1)])/2]`
-/

namespace A235163.P17245106606306563787
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188866 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A235163.P17245106606306563787

namespace A235163

/-- `Δ[A188866(eq[10, A131818(n+1)])/2]` -/
def P17245106606306563787.Spec : Prop :=
  ∀ n, P17245106606306563787.a n = (A235163 (n + 1) : ℚ)

end A235163

/-!
# A235164: Numbers whose digits, when the number is written in base n+1, are a permutation of 1...n, and such that for all k in {1,...,n} the first k digits (still in base n+1) form a number divisible by k.

The programs for A235164, there is no canonical definition to state claims against.
-/

/-! ## A235164.P14495589472284683279

`A000265(A111456(n+1))/A046702(n+1)`
-/

namespace A235164.P14495589472284683279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (A111456 (n + 1)).toNat : ℚ) / (A046702 (n + 1) : ℚ)

end

end A235164.P14495589472284683279

/-!
# A235166: E.g.f. satisfies: A'(x) = A(x)^2/A(-x)^2, with A(0)=1.

The programs for A235166, there is no canonical definition to state claims against.
-/

/-! ## A235166.P1429638785930879550

`A266193(lcm(4, ∏[1-2*n]))`
-/

namespace A235166.P1429638785930879550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266193 (Int.lcm 4 (∏ j ∈ Finset.range (n + 1), f1 j))

end

end A235166.P1429638785930879550

/-! ## A235166.P7336432407220226900

`A344292(A087953(n))`
-/

namespace A235166.P7336432407220226900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344292 (A087953 n).toNat

end

end A235166.P7336432407220226900

/-!
# A235168: Triangle read by rows: row n gives digits of n in primorial base.

The programs for A235168, there is no canonical definition to state claims against.
-/

/-! ## A235168.P14077539634403604194

`A108731(n)+3*C(n, 64)^(n+3)`
-/

namespace A235168.P14077539634403604194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108731 n + (3 * Nat.choose n 64 ^ (n + 3) : ℤ)

end

end A235168.P14077539634403604194

/-! ## A235168.P224576981570147640

`A108731(n)+3*A392286(C(n, 64))`
-/

namespace A235168.P224576981570147640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108731 n + 3 * A392286 (Nat.choose n 64)

end

end A235168.P224576981570147640

/-! ## A235168.P11371148883588975126

`log2(A013730(C(n, 64)²))*A108731(n)`
-/

namespace A235168.P11371148883588975126
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A013730 (Nat.choose n 64 ^ 2) : ℝ) * (A108731 n : ℝ)

end

end A235168.P11371148883588975126

/-! ## A235168.P2643559588923044499

`A108731(n)+A046807(3^C(n, 64)²)`
-/

namespace A235168.P2643559588923044499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108731 n + A046807 (3 ^ Nat.choose n 64 ^ 2)

end

end A235168.P2643559588923044499

/-! ## A235168.P14252404108049534950

`A007417(3^C(n, 64)²)*A108731(n)`
-/

namespace A235168.P14252404108049534950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007417 (3 ^ Nat.choose n 64 ^ 2) * A108731 n

end

end A235168.P14252404108049534950

/-! ## A235168.P3763570069115575174

`A325704(A013730(C(n, 64)²)^A108731(n))`
-/

namespace A235168.P3763570069115575174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325704 (SequenceMachineLib.roundAway ((A013730 (Nat.choose n 64 ^ 2) : ℚ) ^ (A108731 n : ℤ))).toNat

end

end A235168.P3763570069115575174

/-!
# A235169: Number of (n+1) X (1+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235169, there is no canonical definition to state claims against.
-/

/-! ## A235169.P5425210879450043596

`A235175(∑[n]+1)`
-/

namespace A235169.P5425210879450043596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235175 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235169.P5425210879450043596

/-! ## A235169.P3254643255673572882

`record[A235175(1+n)]`
-/

namespace A235169.P3254643255673572882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235175 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235169.P3254643255673572882

/-! ## A235169.P2349856106862141189

`record[lcm(4, A235175(A005378(n)))]`
-/

namespace A235169.P2349856106862141189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A235175 (A005378 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235169.P2349856106862141189

/-!
# A235170: Number of (n+1) X (2+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235170, there is no canonical definition to state claims against.
-/

/-! ## A235170.P10066017299913670639

`A235175(∑[n+1]+2)`
-/

namespace A235170.P10066017299913670639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235175 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235170.P10066017299913670639

/-! ## A235170.P8278499722916934779

`record[A010054(n)*A235175(n+2)]`
-/

namespace A235170.P8278499722916934779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235175 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235170.P8278499722916934779

/-! ## A235170.P11762518591437319959

`record[A235175(n+3)/A038279(n)]`
-/

namespace A235170.P11762518591437319959
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235175 (n + 3) : ℚ) / (A038279 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235170.P11762518591437319959

/-! ## A235170.P14047553465162634632

`record[gcd(A002262(n), A235175(n+2))]`
-/

namespace A235170.P14047553465162634632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A235175 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235170.P14047553465162634632

/-!
# A235171: Number of (n+1) X (3+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235171, there is no canonical definition to state claims against.
-/

/-! ## A235171.P12681766992729472593

`A235175(∑[n+2]+4)`
-/

namespace A235171.P12681766992729472593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235175 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235171.P12681766992729472593

/-! ## A235171.P18133266104994264280

`record[A235175(n+4)/A038279(n)]`
-/

namespace A235171.P18133266104994264280
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235175 (n + 4) : ℚ) / (A038279 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235171.P18133266104994264280

/-! ## A235171.P11935360110386305280

`record[A235175(n+4)/A282629(n+1)]`
-/

namespace A235171.P11935360110386305280
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235175 (n + 4) : ℚ) / (A282629 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235171.P11935360110386305280

/-!
# A235172: Number of (n+1) X (4+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235172, there is no canonical definition to state claims against.
-/

/-! ## A235172.P13712026800110661256

`A235175(∑[n+3]+7)`
-/

namespace A235172.P13712026800110661256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235175 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A235172.P13712026800110661256

/-!
# A235173: Number of (n+1) X (5+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235173, there is no canonical definition to state claims against.
-/

/-! ## A235173.P13964254325375899250

`A235175(A374005(n+1))`
-/

namespace A235173.P13964254325375899250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235175 (A374005 (n + 1)).toNat

end

end A235173.P13964254325375899250

/-!
# A235174: Number of (n+1) X (6+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 4, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235174, there is no canonical definition to state claims against.
-/

/-! ## A235174.P12781588302706483325

`A235175(A374007(n+1))`
-/

namespace A235174.P12781588302706483325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235175 (A374007 (n + 1)).toNat

end

end A235174.P12781588302706483325

/-!
# A235176: Numbers k such that the sum of the first k refactorable numbers (A033950) is also a refactorable number.

The programs for A235176, there is no canonical definition to state claims against.
-/

/-! ## A235176.P12337121076635167731

`A208251(A235177(n+1))`
-/

namespace A235176.P12337121076635167731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208251 (A235177 (n + 1)).toNat

end

end A235176.P12337121076635167731

/-!
# A235177: a(n) is a refactorable number and the sum of all refactorable numbers <= a(n) is also a refactorable number.

The programs for A235177, there is no canonical definition to state claims against.
-/

/-! ## A235177.P12293229333577806525

`A033950(A235176(1+n))`
-/

namespace A235177.P12293229333577806525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033950 (A235176 (1 + n)).toNat

end

end A235177.P12293229333577806525

/-!
# A235178: Number of (n+1) X (n+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235178, there is no canonical definition to state claims against.
-/

/-! ## A235178.P10151358708322921393

`A235186(∑[4*n]+1)`
-/

namespace A235178.P10151358708322921393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235178.P10151358708322921393

/-! ## A235178.P14347510340352719053

`record[gcd(abs(round(sqrt(2*(n+1)))²-(2*n+1)), A235186(n+1))]`
-/

namespace A235178.P14347510340352719053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd |SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ)| (A235186 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235178.P14347510340352719053

/-! ## A235178.P9586273422428190506

`record[A003982(n)*A235186(n+1)]`
-/

namespace A235178.P9586273422428190506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A235186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235178.P9586273422428190506

/-! ## A235178.P18171394191868880727

`record[lcm(A000122(2*n+1), A235186(n+1))]`
-/

namespace A235178.P18171394191868880727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000122 (2 * n + 1)) (A235186 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235178.P18171394191868880727

/-!
# A235179: Number of (n+1) X (1+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235179, there is no canonical definition to state claims against.
-/

/-! ## A235179.P4789830957593012

`A235186(∑[n]+1)`
-/

namespace A235179.P4789830957593012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235179.P4789830957593012

/-! ## A235179.P18263569592148897219

`record[A235186(n+1)]`
-/

namespace A235179.P18263569592148897219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235179.P18263569592148897219

/-! ## A235179.P1170392791390926820

`record[lcm(4, A235186(A028310(n)))]`
-/

namespace A235179.P1170392791390926820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A235186 (A028310 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235179.P1170392791390926820

/-!
# A235180: Number of (n+1) X (2+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235180, there is no canonical definition to state claims against.
-/

/-! ## A235180.P15207158767352218241

`A235186(∑[1+n]+2)`
-/

namespace A235180.P15207158767352218241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235180.P15207158767352218241

/-! ## A235180.P17162120008485509362

`record[A010054(n)*A235186(n+2)]`
-/

namespace A235180.P17162120008485509362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235186 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235180.P17162120008485509362

/-! ## A235180.P14835170664537776243

`record[A235186(n+3)/A209165(n+1)]`
-/

namespace A235180.P14835170664537776243
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235186 (n + 3) : ℚ) / (A209165 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235180.P14835170664537776243

/-!
# A235181: Number of (n+1) X (3+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235181, there is no canonical definition to state claims against.
-/

/-! ## A235181.P14332391445183239317

`A235186(∑[n+2]+4)`
-/

namespace A235181.P14332391445183239317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235181.P14332391445183239317

/-! ## A235181.P14669021969697298402

`record[A235186(n+4)/A116414(n)]`
-/

namespace A235181.P14669021969697298402
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235186 (n + 4) : ℚ) / (A116414 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235181.P14669021969697298402

/-! ## A235181.P5063968198527735650

`record[root(A235186(n+4), A059379(n+1))]`
-/

namespace A235181.P5063968198527735650
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A235186 (n + 4) : ℝ) ^ (1 / (A059379 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235181.P5063968198527735650

/-!
# A235182: Number of (n+1) X (4+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235182, there is no canonical definition to state claims against.
-/

/-! ## A235182.P1524605575877614432

`A235186(∑[n+3]+7)`
-/

namespace A235182.P1524605575877614432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A235182.P1524605575877614432

/-!
# A235183: Number of (n+1) X (5+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235183, there is no canonical definition to state claims against.
-/

/-! ## A235183.P7927030465957329778

`A235186(A167499(n+3))`
-/

namespace A235183.P7927030465957329778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (A167499 (n + 3)).toNat

end

end A235183.P7927030465957329778

/-! ## A235183.P1348867769683368050

`A235186(A374005(n+1))`
-/

namespace A235183.P1348867769683368050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (A374005 (n + 1)).toNat

end

end A235183.P1348867769683368050

/-!
# A235184: Number of (n+1) X (6+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235184, there is no canonical definition to state claims against.
-/

/-! ## A235184.P7220530168177059391

`A235186(A166136(n+4))`
-/

namespace A235184.P7220530168177059391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (A166136 (n + 4)).toNat

end

end A235184.P7220530168177059391

/-! ## A235184.P14500754516101046892

`A235186(A374007(n+1))`
-/

namespace A235184.P14500754516101046892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (A374007 (n + 1)).toNat

end

end A235184.P14500754516101046892

/-!
# A235185: Number of (n+1) X (7+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235185, there is no canonical definition to state claims against.
-/

/-! ## A235185.P3595520731214938913

`A235186(A302537(n)+27)`
-/

namespace A235185.P3595520731214938913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (A302537 n + 27).toNat

end

end A235185.P3595520731214938913

/-! ## A235185.P11806997865007026539

`A235186(A374008(n+1))`
-/

namespace A235185.P11806997865007026539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235186 (A374008 (n + 1)).toNat

end

end A235185.P11806997865007026539

/-!
# A235187: Number of ordered ways to write 2*n = p + q with p, q and prime(p) + q - 1 all prime.

The programs for A235187, there is no canonical definition to state claims against.
-/

/-! ## A235187.P161563305961289908

`A001221((A229549(n+1)+A060576(n))²)`
-/

namespace A235187.P161563305961289908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 ((A229549 (n + 1) + A060576 n) ^ 2).toNat

end

end A235187.P161563305961289908

/-! ## A235187.P14826132465342045068

`A001221(A232162(n)+A126305(n))`
-/

namespace A235187.P14826132465342045068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A232162 n + A126305 n).toNat

end

end A235187.P14826132465342045068

/-! ## A235187.P17468136128668038466

`A341524(A032305(n+1))+A164056(n)`
-/

namespace A235187.P17468136128668038466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341524 (A032305 (n + 1)).toNat + A164056 n

end

end A235187.P17468136128668038466

/-! ## A235187.P6436522541897258890

`A240086(xor(A240085(n), A240134(n+1)))`
-/

namespace A235187.P6436522541897258890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240086 (Int.xor (A240085 n) (A240134 (n + 1))).toNat

end

end A235187.P6436522541897258890

/-! ## A235187.P15938594771223488375

`A328195(A042367(n))`
-/

namespace A235187.P15938594771223488375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328195 (A042367 n).toNat

end

end A235187.P15938594771223488375

/-!
# A235188: Integers n of the form square root ((4k + 3j) (4j + 3k)), 0 < j < k.

The programs for A235188, there is no canonical definition to state claims against.
-/

/-! ## A235188.P9310313335938378165

`14*lt[A100368(A112060(n+1)+1)/2, n]`
-/

namespace A235188.P9310313335938378165
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100368 (A112060 (n + 1) + 1).toNat : ℚ) / 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A235188.P9310313335938378165

/-!
# A235189: Number of ways to write n = (1 + (n mod 2))*p + q with p < n/2 such that p, q and prime(p) - p + 1 are all prime.

The programs for A235189, there is no canonical definition to state claims against.
-/

/-! ## A235189.P15978051005148476867

`∑{e}[A156552(7+a(n-2)), #]` with `a(0)=-1, a(1)=0, a(2)=1, a(3)=0, a(4)=-1, a(5)=-1, a(6)=3`
-/

namespace A235189.P15978051005148476867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 1, 0, -1, -1, 3] fun n f1 =>
  A156552 (7 + f1 (n - 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A235189.P15978051005148476867

/-! ## A235189.P4298258164042178160

`A175834(A165652(n))`
-/

namespace A235189.P4298258164042178160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175834 (A165652 n).toNat

end

end A235189.P4298258164042178160

/-! ## A235189.P5947612305836271974

`A226207(A066339(2*(n+1))^A032741(n))`
-/

namespace A235189.P5947612305836271974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226207 (SequenceMachineLib.roundAway ((A066339 (2 * (n + 1)) : ℚ) ^ (A032741 n : ℤ))).toNat

end

end A235189.P5947612305836271974

/-! ## A235189.P13831956387437626005

`A000120(A336823(2*(n+2)))%A005132(A195504(n+1))`
-/

namespace A235189.P13831956387437626005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 (A336823 (2 * (n + 2))).toNat) (A005132 (A195504 (n + 1)).toNat)

end

end A235189.P13831956387437626005

/-! ## A235189.P9218674285452395311

`A187752(A143438(n))`
-/

namespace A235189.P9218674285452395311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187752 (A143438 n).toNat

end

end A235189.P9218674285452395311

/-!
# A235190: Number of (n+1) X (n+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235190, there is no canonical definition to state claims against.
-/

/-! ## A235190.P1383640506546476986

`A235198(∑[4*n]+1)`
-/

namespace A235190.P1383640506546476986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235190.P1383640506546476986

/-! ## A235190.P12656582701667707209

`record[A003982(n)*A235198(n+1)]`
-/

namespace A235190.P12656582701667707209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A235198 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235190.P12656582701667707209

/-! ## A235190.P15502674750606093850

`record[gcd(A003987(n), A235198(n+1))]`
-/

namespace A235190.P15502674750606093850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A235198 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235190.P15502674750606093850

/-!
# A235191: Number of (n+1) X (1+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235191, there is no canonical definition to state claims against.
-/

/-! ## A235191.P10418182292789488021

`A235198(∑[n]+1)`
-/

namespace A235191.P10418182292789488021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A235191.P10418182292789488021

/-! ## A235191.P6693294673792478135

`record[A235198(1+n)]`
-/

namespace A235191.P6693294673792478135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235191.P6693294673792478135

/-!
# A235192: Number of (n+1) X (2+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235192, there is no canonical definition to state claims against.
-/

/-! ## A235192.P13153746399765085425

`A235198(∑[1+n]+2)`
-/

namespace A235192.P13153746399765085425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A235192.P13153746399765085425

/-! ## A235192.P11609964004917431052

`record[A010054(n)*A235198(n+2)]`
-/

namespace A235192.P11609964004917431052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A235198 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A235192.P11609964004917431052

/-!
# A235193: Number of (n+1) X (3+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235193, there is no canonical definition to state claims against.
-/

/-! ## A235193.P9595950766404995753

`A235198(∑[n+2]+4)`
-/

namespace A235193.P9595950766404995753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A235193.P9595950766404995753

/-!
# A235194: Number of (n+1) X (4+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235194, there is no canonical definition to state claims against.
-/

/-! ## A235194.P1367075190101316342

`A235198(∑[n+3]+7)`
-/

namespace A235194.P1367075190101316342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A235194.P1367075190101316342

/-!
# A235195: Number of (n+1) X (5+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235195, there is no canonical definition to state claims against.
-/

/-! ## A235195.P9174682590275603984

`A235198(C(n+5, 2)+5)`
-/

namespace A235195.P9174682590275603984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (Nat.choose (n + 5) 2 + 5)

end

end A235195.P9174682590275603984

/-!
# A235196: Number of (n+1) X (6+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235196, there is no canonical definition to state claims against.
-/

/-! ## A235196.P9863446371769721405

`A235198(C(n+6, 2)+6)`
-/

namespace A235196.P9863446371769721405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (Nat.choose (n + 6) 2 + 6)

end

end A235196.P9863446371769721405

/-!
# A235197: Number of (n+1) X (7+1) 0..6 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 5, with no adjacent elements equal (constant-stress tilted 1 X 1 tilings).

The programs for A235197, there is no canonical definition to state claims against.
-/

/-! ## A235197.P2062320030371988151

`A235198(A302537(n)+27)`
-/

namespace A235197.P2062320030371988151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (A302537 n + 27).toNat

end

end A235197.P2062320030371988151

/-! ## A235197.P13324650654499993848

`A235198(A374008(n+1))`
-/

namespace A235197.P13324650654499993848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235198 (A374008 (n + 1)).toNat

end

end A235197.P13324650654499993848

/-!
# A235199: Self-inverse and multiplicative permutation of integers: For n < 4, a(n)=n, a(5)=7 and a(7)=5, a(p_i) = p_{a(i)} for primes with index i > 4, and a(u * v) = a(u) * a(v) for u, v > 0.

The programs for A235199, there is no canonical definition to state claims against.
-/

/-! ## A235199.P12254349438704258493

`A234840(A235048(n)+1)-1`
-/

namespace A235199.P12254349438704258493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234840 (A235048 n + 1).toNat - 1

end

end A235199.P12254349438704258493

/-! ## A235199.P7880934796861121847

`A234840(A234744(n))`
-/

namespace A235199.P7880934796861121847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234840 (A234744 n).toNat

end

end A235199.P7880934796861121847

/-! ## A235199.P15973215599454429658

`A234743(A234840(n))`
-/

namespace A235199.P15973215599454429658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234743 (A234840 n).toNat

end

end A235199.P15973215599454429658

/-! ## A235199.P15643471613649459696

`A235047(A234840(n+1)-1)`
-/

namespace A235199.P15643471613649459696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235047 (A234840 (n + 1) - 1).toNat

end

end A235199.P15643471613649459696

